"""Check that an extra runtime request breaks the classifier (review/PLAN.md §1a)."""

from pathlib import Path
import subprocess
import tempfile

app = Path("LeanGtk/App")
commands = (app / "Commands.lean").read_text()
cases = commands[commands.index("inductive Request "):].split("\n\n", 1)[0]
source = (app / "Capabilities.lean").read_text()
classifier = source[source.index("def request :"):].split("\n\n", 1)[0]
classifier = classifier.replace("Commands.Request", "Request")
with tempfile.TemporaryDirectory() as folder:
    probe = Path(folder) / "Coverage.lean"
    for extra in ("", "\n  | unreviewedOperation"):
        probe.write_text(f"""import LeanGtk.App.Capabilities
namespace LeanGtk.Capability.Coverage
variable {{μ ε : Type}}
{cases}{extra}

{classifier}
end LeanGtk.Capability.Coverage
""")
        check = subprocess.run(["lake", "env", "lean", str(probe)], text=True,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if extra:
            if (check.returncode != 1 or "Missing cases" not in check.stdout
                    or "unreviewedOperation" not in check.stdout):
                raise SystemExit("Expected missing request case\n" + check.stdout)
        elif check.returncode:
            raise SystemExit("Unmodified classifier failed\n" + check.stdout)
print("Capability coverage: original accepted, unreviewed operation rejected")
