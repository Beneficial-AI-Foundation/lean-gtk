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
    "clipboard submission or completion": "clipboard grant",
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
     "6d8ecb31e7f83300f4bddccd4496a2f8f63b5b9ddd47dcc5e1d842f36ecde0dc"),
    ("App/Route", "cutTarget? refusedCut",
     "4a17d855e51eb55e62027546fd69d2e362cd9f706060782423f77475ca208c6b"),
    ("App/Windows", "issue checkedAsk checkedFlush release pasteDenied "
     "Session.completePaste Session.completeClipboard deniedCut? cutInput stage install Machine.allow",
     "9860b7f95987e66b078cdb05dd341149d58c1a04416b50a0f0786d3592eb4f63"),
    (X11 + "Multi", "Output State.work State.commit State.install State.stage State.output iteration "
     "State.acceptsDrops State.dropDrive State.submit beginSelection State.clipboard finishSelection "
     "startRestricted State.permitClaim completeBatch ClaimFrame Output.piece Output.offer Output.withdraw "
     "State.grant State.settle State.stop terminal refusal startScoped startProfile",
     "6da008f14c9ff00537d964b5199845083ca889e29d929c096dcaf9df859d05f6"),
    (X11 + "Windows", "State.submitSelection State.pollSelection State.setXdnd State.pollXdnd "
     "State.driveXdnd State.withdrawClaim State.poll",
     "d67b72ce396ece97ba3a55ba6aa662475a8f76b340de06c31f21cf4b1247b681"),
    (X11 + "SelectionWire", "Command submit plan State.poll State.claim? setsOwner",
     "a14f453c74194665e8410b74bb974ddcc1a85db5e6cfcb53423303acf72ad22f"),
    (X11 + "XdndWire", "configure advertise plan State.maintenance State.drive State.poll",
     "db1c7e8d04153f14b7af7a3b2a1e174dce09d12dca67ac3aba48b28316742509"),
    (X11 + "Loop", "State.sent State.work State.permit State.serviceStep State.next State.tooLate State.orphans",
     "b579238e31ce2e711b6566c9f65e39d2a9fecba15c6f0cdc7296e08100f34996"),
    (X11 + "Host", "Ops Channel carry commands Stable Serviced Exchanged exchange readDisplay replies "
     "ServiceReply ReportedReply plain serviceCall serviceTurn serviceIO serviceDecision serviceResult "
     "peerClosed closePeer Batch Transfer Batch.write Batch.advance "
     "Batch.Returned Batch.Reached Batch.packet Batch.withdraw Batch.Wrote Sent Kept offered displayCall transmit "
     "Turn Turn.first certified "
     "turn run supported checkRestricted connectRestricted acquire withDisplay connect",
     "f6a363f1f4d1f64033e04023fe50517f6560cc06177af5f49614b721214e1190"),
    (X11 + "NativeRequest", "Displays Authorities Grant Grant.ordinary Displays.permits Authorities.permits "
     "Environment Source source Refusal Refusal.error Request AuthorityRead DisplayConnect Plan Operation "
     "Plan.operations select request Request.plan",
     "a336c42e36ae6c8ffafceeec94612f59c1bb49e4d4427b0df58bff9ac813b2b0"),
    ("Driver/Display", "authorityEnvironment readAuthority credentials",
     "2e4ed3023072b0ff385c59bc3b6874c485bc5322493b04ac00144d94ab35cc23"),
    ("Backend/Jobs", "Command Ops perform",
     "01c194774c3e236859286ead5d969368a7aaf4bcfbd28540670f9b47be3c7979"),
    ("Backend/Posix", "WriteReport ClaimReport",
     "9f0b6a6e99b00190d8858ce819f362d82a55e9f2ffc6f89241621272f41ccbb4"),
    ("Driver/Posix", "WritePlan writePlan Socket.withFd Socket.writeChecked report Socket.writeReported "
     "Socket.writeGuarded openPlanned connect withDisplay withSealedDisplay",
     "12e7b4b286851474f5353a0e9183d45494d1497ebc262ea748d6e31d285aa2f7"),
    ("Driver/Run", "operationsWith operations target checkTarget runRestricted sealedOperations sealedArguments runSealed",
     "bac10df58120f9095a9ad3e69174744693583d7fc7da272e9063cb6ca6aaeb94"),
    # The launch lines of the two restricted programs. Hello never uses the clipboard, so no test from outside
    # can tell a restricted launch from an ordinary one.
    ("Driver/App", "App.runRestricted App.runSealed",
     "15a4b598768e1299ab884c74bc55ff6da5087753bdfc327c9f248af39ffc93d3"),
    ("../apps/RestrictedHello", "main",
     "1100c3f8747bc490b40de293635f334f39c73cd2e5abab58925bdbadd44e3e8b"),
    ("../apps/SealedHello", "main",
     "15c7cb96077a77ffde481a5e5d9815856d65e21b30b807e29110b3d439ea67ad"),
)

# Also catch a new helper calling one of these operations in a previously
# unlisted definition. Proof-only predicates describe many of the same calls.
SINKS = {
    X11 + "Multi": r"\.(?:submitSelection|pollSelection|pollXdnd|setXdnd|driveXdnd|fileDrop|"
                   r"pollSettings|attach|startPacing|poll|prepare|openWindow|closeWindow)\b",
    X11 + "Host": r"\b(?:ops\.(?:write|checkedWrite|checkedReport|claimReport|reserve|display|peer|entropy|startupFonts|"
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
            "App/Windows": ("lim.check .activations m.activations", "lim.check .nodes m.unread",
                            "lim.check .nodes m.subscribed"),
            X11 + "Loop": ("if s.service.any (·.excess.isNone) then []",),
            X11 + "Windows": ("if job.op.claims then",),
            X11 + "Multi": ("o.claim.isNone then (o.display,offset)", "tag == s.selectionTag", "payload.bytes = Utf8.encode text",
                           "(.start wire.selections.available)", "c.owner != o || c.tag != s.clipboardTag",
                           "| .scoped config => startScoped profile config p cfg",
                           "if out.exit.isNone then rt.allow out",
                           "keep rt.state.roster.live lim.children"),
            X11 + "XdndWire": ("room lim (s.wanted.length+1)", "s.posted.length + 1 ≤ lim.eventQueue"),
            X11 + "SelectionWire": ("sent == serial", "task.channel == .clipboard"),
            X11 + "Host": ("let (bytes,start) := out.offer off", "ops.checkedReport bus bytes offset (s.permit x out)",
                           "(b.loop.off-f.offset) (b.display.permitClaim f) with",
                           "if stop : b.loop.off + n ≤ f.offset then",
                           "withDisplay ops cfg native fun", "| .error e => ops.checked (.error e.error)",
                           "if fits : b.size ≤ p.readLimit then"),
            X11 + "NativeRequest": ("number == n", "path == p", "private mk ::",
                                    "if display : grant.displays.permits number = true then",
                                    "if file : grant.authority.permits s.path = true then"),
            "Driver/Display": ("limits.check .displayReply buf.size", "| false, .noFileOrDirectory .. => pure none"),
            "Backend/Posix": ("offset + count ≤ data.size",),
            "Driver/Run": ("match checkTarget target adapter with", "profile p cfg access native",
                           "operationsWith Posix.withDisplay withOptionalBus", "operationsWith Posix.withSealedDisplay",
                           "⟨.only number,.only authority⟩",
                           "PlatformCapability.checkHelloTarget adapter with"),
            "Driver/App": ("Driver.runRestricted profile p cfg access (native := native)",
                           "Driver.runSealed profile p cfg number authority access", ":= .ordinary"),
            "../apps/RestrictedHello": ("=\n  App.runRestricted Hello.profile",),
            "../apps/SealedHello": ("=\n  App.runSealed Hello.profile",),
            "Driver/Posix": ("if allowed : check t then", "off + count ≤ data.size", "openDisplay d.number", "sealDisplay d.number"),
        }
        for needle in controls.get(module, ()):
            if needle not in text:
                raise SystemExit(f"Control no longer in {module}: {needle}")
            if review(module, names, text.replace(needle, "false"))[0] == digest:
                raise SystemExit(f"Missed changed protection at {module} {needle}")
        if module == "Driver/Posix":
            head, rest = text.split("def Socket.writeReported ", 1)
            wrap = head + "def Socket.writeReported " + rest.replace(" ∨ n+1 ≥ USize.size", "", 1)
            if review(module, names, wrap)[0] == digest:
                raise SystemExit("Missed a removed reported offset bound")
            head, rest = text.split("def Socket.writeGuarded ", 1)
            open_claim = head + "def Socket.writeGuarded " + rest.replace("if allowed : check t then", "if True then", 1)
            if review(module, names, open_claim)[0] == digest:
                raise SystemExit("Missed an unchecked clipboard claim")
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
