"""Check closed request and automatic handoff inventories (review/PLAN.md §1)."""

import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path("LeanGtk")
X11 = "Backend/X11/"


def source(module):
    return (ROOT / (module + ".lean")).read_text(encoding="utf-8")


def declaration(text, name):
    # These modules put declarations at column zero and indent continuations.
    # Fail on a missing or ambiguous name instead of selecting a stale copy.
    pattern = rf"^(?:private )?(?:def|abbrev|structure|inductive) {re.escape(name)}(?=\s|:).*"
    hits = list(re.finditer(pattern, text, re.MULTILINE))
    if len(hits) != 1:
        raise SystemExit(f"Expected one declaration of {name}, found {len(hits)}")
    tail = text[hits[0].start():]
    return re.split(r"\n(?=\S)", tail, maxsplit=1)[0].strip()


# These labels are review categories, not additional policy grants. Include
# transport work even when it can be required without application authority.
WORK = {
    "display input": "read ahead",
    "input method": "filter inputPump waitInput",
    "shared memory": "fill attach",
    "display output": "settingsWrite write cursorWrite stage",
    "frame scheduling": "pace",
    "clipboard submission or completion": "clipboard",
    "selection protocol including peer traffic": "selectionWrite",
    "drag and drop including repair": "dropDrive dropWrite",
    "application budgets": "launch runtime",
    "termination": "shutdown",
    "no work": "idle",
}


def probe(extra):
    # Keep the real classifier and private work declarations. Put each copy in
    # its own namespace, with a distinct injected constructor for each control.
    cases = declaration(source("App/Commands"), "Request")
    classifier = declaration(source("App/Capabilities"), "request")
    classifier = classifier.replace("Commands.Request", "Request")
    multi = source(X11 + "Multi")
    work = declaration(multi, "Work").split("deriving", 1)[0].rstrip()
    action = declaration(multi, "Action")
    branches = "\n".join(
        "  | " + " | ".join("." + name for name in names.split()) + f' => "{label}"'
        for label, names in WORK.items()
    )

    def inject(name):
        return f"\n  | unreviewed{name}" if extra else ""

    return f"""import LeanGtk.App.Capabilities
import LeanGtk.Backend.X11.Host
namespace LeanGtk.Capability.Coverage
variable {{μ ε : Type}}
{cases}{inject("Operation")}

{classifier}
end LeanGtk.Capability.Coverage

namespace LeanGtk.X11.Multi.Coverage
open WindowRoster (Owner)
{work}{inject("Work")}

private def reviewWork : Work → String
{branches}

{action}{inject("Action")}

private def reviewAction : Action → String
  | .remove _ => "window removal"
  | .create _ => "window creation"
  | .metadata _ => "metadata and drop registration"
  | .upload _ _ => "frame transfer"
end LeanGtk.X11.Multi.Coverage

namespace LeanGtk.Driver.Loop.Coverage
open DBus
{declaration(source(X11 + "Loop"), "Work")}{inject("Service")}

def reviewService {{σ μ ε : Type}} : Work σ μ ε → String
  | .read _ => "service input"
  | .write _ _ => "service write and first byte check"
  | .step _ => "service pump"
  | .idle => "idle"
end LeanGtk.Driver.Loop.Coverage

namespace LeanGtk.Backend.Jobs.Coverage
{declaration(source("Backend/Jobs"), "Work")}{inject("Job")}

def reviewJob {{κ μ ε ρ τ α : Type}} : Work κ μ ε ρ τ α → String
  | .ready _ => "complete"
  | .effect _ _ => "application effect"
  | .launch _ _ | .cancel _ _ | .probe _ _ => "task"
  | .arrived _ => "late reply"
end LeanGtk.Backend.Jobs.Coverage
"""


def check_probes():
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "Coverage.lean"
        for extra in (False, True):
            path.write_text(probe(extra), encoding="utf-8")
            check = subprocess.run(["lake", "env", "lean", str(path)], text=True,
                                   stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if not extra:
                if check.returncode:
                    raise SystemExit("Unmodified inventories failed\n" + check.stdout)
                continue
            missing = re.findall(r"Missing cases[^\n]*\n[^\n]*unreviewed(\w+)", check.stdout)
            if check.returncode != 1 or sorted(missing) != sorted(
                    ["Operation", "Work", "Action", "Service", "Job"]):
                raise SystemExit("Expected one missing case per inventory\n" + check.stdout)


# Each digest covers only the named declarations, plus automatic call sites
# discovered below. Review changes against docs/safety.md before updating.
REVIEWED = (
    ("App/CapabilityPolicy", "command Policy.check",
     "c816eacc2ca81e67776bb42ffd008e8a540e8eaee7e335fa6ea7988587643e0e"),
    ("App/Capabilities", "privileged request receipt slot host windows",
     "079dbecf21e226feba4e27923bcdd22dee39209bce68e2fa57ae900aed729291"),
    ("App/Route", "cutTarget? refusedCut",
     "4a17d855e51eb55e62027546fd69d2e362cd9f706060782423f77475ca208c6b"),
    ("App/Windows", "issue checkedAsk checkedFlush release pasteDenied "
     "Session.completePaste Session.completeClipboard deniedCut? cutInput stage",
     "abba448f8c2beed4ce3767b9bc255027c8d968f54460f25565f08b190581a881"),
    (X11 + "Multi", "Output State.work State.commit State.stage State.output iteration "
     "State.acceptsDrops State.dropDrive State.submit beginSelection State.clipboard finishSelection "
     "startRestricted State.permitClaim completeBatch ClaimFrame",
     "c30954f92e776715a2d231ad1ebbf75b2de4c62dad05636dad890a1c58c069d7"),
    (X11 + "Windows", "State.submitSelection State.pollSelection State.setXdnd State.pollXdnd "
     "State.driveXdnd",
     "0b0a10311b8cc303b972c1e7403f4d86ffeb1d57ae5cfb7133ddbed20500b840"),
    (X11 + "SelectionWire", "Command submit plan State.poll State.claim? setsOwner",
     "a14f453c74194665e8410b74bb974ddcc1a85db5e6cfcb53423303acf72ad22f"),
    (X11 + "XdndWire", "configure advertise plan State.maintenance State.drive State.poll",
     "bbde8faabc863dcab778e8818f79a3682aeae16f0fe181afdd69609e0b53ecd2"),
    (X11 + "Loop", "State.sent State.work State.permit State.serviceStep State.next",
     "88831e6ab60eb9d9d979c6b97672273f6d970b3108a7002b56e9ce5eef700d97"),
    (X11 + "Host", "Ops Channel carry commands Stable Serviced Exchanged exchange readDisplay replies "
     "ServiceReply ReportedReply plain serviceCall serviceTurn serviceIO serviceDecision serviceResult "
     "peerClosed closePeer Batch Transfer Batch.write Batch.advance "
     "Batch.Returned Batch.Reached Turn Turn.first certified "
     "turn run supported checkRestricted connectRestricted",
     "65b2210096c6014485a106b31d036e52793e1ca50e2511ccdf1faaa429a2256f"),
    ("Backend/Jobs", "Command Ops perform",
     "01c194774c3e236859286ead5d969368a7aaf4bcfbd28540670f9b47be3c7979"),
    ("Backend/Posix", "WriteReport",
     "6898c835bb9c71bfd1781f0c15aeba5a3d7e3c0c2241e15e2bda5347d82b6b93"),
    ("Driver/Posix", "WritePlan writePlan Socket.withFd Socket.writeChecked report Socket.writeReported",
     "0c130dad9bb6cc759421e31f05fde15f122257b996676054eb220edffab76574"),
    ("Driver/Run", "operations runRestricted",
     "5b226b978de99cf745f2a3944fc88b376d384d3d779b0c44a89899b531163232"),
)

# Also catch a new helper calling one of these operations in a previously
# unlisted definition. Proof-only predicates describe many of the same calls.
SINKS = {
    X11 + "Multi": r"\.(?:submitSelection|pollSelection|pollXdnd|setXdnd|driveXdnd|fileDrop|"
                   r"pollSettings|attach|startPacing|poll|prepare|openWindow|closeWindow)\b",
    X11 + "Host": r"\b(?:ops\.(?:write|checkedWrite|checkedReport|reserve|display|peer|entropy|startupFonts|"
                  r"credentials)|Jobs\.perform)\b",
}

# Preserve quoted strings. The reviewed declarations use ordinary Lean
# comments and strings. This source check is deliberately not a Lean parser.
TOKENS = re.compile(r'"(?:\\.|[^"\\])*"|--[^\n]*|/-.*?-/|\w+|[^\s]', re.DOTALL)


def tokens(text):
    return [t for t in TOKENS.findall(text) if not t.startswith(("--", "/-"))]


def review(module, names, text):
    sites = set(names.split())
    if module in SINKS:
        for name in re.findall(r"^(?:private )?def ([\w.?'!]+)\s", text, re.MULTILINE):
            code = [t for t in tokens(declaration(text, name)) if not t.startswith('"')]
            body = " ".join(code).replace(" . ", ".")
            if ": Prop : =" not in body and re.search(SINKS[module], body):
                sites.add(name)
    bodies = [(name, tokens(declaration(text, name))) for name in sorted(sites)]
    return hashlib.sha256(json.dumps(bodies, separators=(",", ":")).encode()).hexdigest(), sorted(sites)


def check_scoped_window():
    text = source("App/Windows")
    bodies = re.findall(r"^namespace Restricted\.Scoped$([\s\S]*?)^end Restricted\.Scoped$", text, re.M)
    if len(bodies) != 1:
        raise SystemExit("Expected one scoped clipboard namespace")
    body = bodies[0]
    names = ("commands Config Session Session.reserved Session.context start withoutReads "
             "suppress route stageInput installed forget cancel Session.blocked available "
             "promote resume step TransferId identity matchesSlot Session.bank Session.replaceBank "
             "Session.current Session.drop Session.retire Session.atTime Session.window Selection "
             "Session.prepare Session.matched Session.handoff Session.position")
    digest, sites = review("App/Windows", names, body)
    if digest != "a0c3286cba094ba2486e851a6df9f9049d14a0d1fd19889f80f5b5e6783480d6":
        raise SystemExit(f"Scoped clipboard review required (docs/safety.md): {sites}\n  observed {digest}")
    for test in ("cap != .clipboardRead", "s.authority.readSlot", "if s.blocked then",
                 "bytes = Utf8.encode text", "o == c.target.window", "identity c = id",
                 "s.current ≠ some c"):
        if review("App/Windows", names, body.replace(test, "true", 1))[0] == digest:
            raise SystemExit(f"Missed a scoped clipboard change at {test}")


def check_reviews():
    check_scoped_window()
    changed = []
    for module, names, expected in REVIEWED:
        text = source(module)
        digest, sites = review(module, names, text)
        if digest != expected:
            changed.append(f"{module} ({', '.join(sites)})\n  observed {digest}")
        controls = {
            X11 + "Multi": ("tag == s.selectionTag", "payload.bytes = Utf8.encode text"),
            X11 + "SelectionWire": ("sent == serial", "task.channel == .clipboard"),
            X11 + "Host": ("ops.checkedReport bus bytes offset (s.permit x out)",),
            "Backend/Posix": ("offset + count ≤ data.size",),
            "Driver/Posix": ("if allowed : check t then", "off + count ≤ data.size"),
        }
        for needle in controls.get(module, ()):
            if review(module, names, text.replace(needle, "false"))[0] == digest:
                raise SystemExit(f"Missed changed protection at {module} {needle}")
        if module == "Driver/Posix":
            head, rest = text.split("def Socket.writeReported ", 1)
            wrap = head + "def Socket.writeReported " + rest.replace(" ∨ n+1 ≥ USize.size", "", 1)
            if review(module, names, wrap)[0] == digest:
                raise SystemExit("Missed a removed reported offset bound")
        if module == X11 + "Multi":
            # A new handoff needs review even without a new Work variant.
            extra = "\nprivate def newHandoff (wire : MultiSession.State lim) := wire.pollSelection\n"
            if review(module, names, text + extra)[0] == digest:
                raise SystemExit("Missed an unreviewed selection handoff")
            bypass = text.replace("!s.acceptsDrops &&", "false &&", 1)
            if review(module, names, bypass)[0] == digest:
                raise SystemExit("Missed a disabled XDND guard inside existing work")
        if module == X11 + "Host":
            skipped = text.replace("if p.bus then", "if false then", 1)
            if review(module, names, skipped)[0] == digest:
                raise SystemExit("Missed skipped service exchange")
            unchecked = text.replace("ops.checkedWrite bus bytes offset (s.permit x out)",
                                     "ops.checkedWrite bus bytes offset (fun _ => true)", 1)
            if review(module, names, unchecked)[0] == digest:
                raise SystemExit("Missed an unconditional service write permit")
            premature = text.replace("if s.off < b.out.display.size then", "if false then", 1)
            if review(module, names, premature)[0] == digest:
                raise SystemExit("Missed premature display batch completion")
        if module == "Driver/Posix":
            unchecked = text.replace("if check t then some data else none", "some data", 1)
            if review(module, names, unchecked)[0] == digest:
                raise SystemExit("Missed a bypassed first-byte check")
            wrap = text.replace(" ∨ n+1 ≥ USize.size", "", 1)
            if review(module, names, wrap)[0] == digest:
                raise SystemExit("Missed a removed native offset bound")
        if module == "App/Capabilities":
            wrong = text.replace("some .clipboardRead", "some .display", 1)
            if review(module, names, wrong)[0] == digest:
                raise SystemExit("Missed a changed clipboard classification")
    if changed:
        raise SystemExit("Capability review required (docs/safety.md)\n" + "\n".join(changed))


check_probes()
check_reviews()
print("Capability coverage: five inventories exhaustive, handoff and classification mutations rejected")
