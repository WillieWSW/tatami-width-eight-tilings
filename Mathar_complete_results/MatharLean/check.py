"""Rebuild locally, print the axioms of each audited declaration and check the audit."""
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parent
subprocess.run(["lake", "build"], cwd=root, check=True)
result = subprocess.run(["lake", "env", "lean", "-t", "0", "Audit.lean"],
                        cwd=root, capture_output=True, text=True, check=True)
print(result.stdout, end="")
expected = re.findall(r"^#print axioms (\S+)$", (root / "Audit.lean").read_text(), re.M)
actual = re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$", result.stdout, re.M)
if [name for name, _ in actual] != expected:
    raise SystemExit("Incomplete axiom audit")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, deps in actual:
    if deps and not set(deps.split(", ")) <= allowed:
        raise SystemExit("Unexpected foundation dependency: " + name)
pattern = re.compile(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b")
for path in [*root.glob("*.lean"), *(root / "MatharLean").glob("*.lean")]:
    for index, line in enumerate(path.read_text().splitlines(), start=1):
        if pattern.search(line):
            raise SystemExit(f"Review forbidden token at {path.name}:{index}")
print(f"Audited {len(actual)} declarations. Source scan passed.")
