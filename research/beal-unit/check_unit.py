from pathlib import Path
import re
import subprocess
import sys

names = ["BealLayers.no_unit_input", "BealLayers.all_bases_nonunit"]
source = Path(sys.argv[1]).read_text(encoding="utf-8")
source += "\n" + "\n".join("#print axioms " + name for name in names)
checks = subprocess.run(["lean", "--trust=0", "--stdin"], input=source, text=True,
                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
print(checks.stdout, end="")
checks.check_returncode()
for name in names:
    line = re.search(re.escape("'" + name + "' depends on axioms:") + r"\s*\[([^\]]*)\]", checks.stdout)
    assert line is not None, f"No axiom report for {name}"
    assert {a.strip() for a in line[1].split(",")} <= {"propext","Classical.choice","Quot.sound"}
print("Verified both Beal corollaries of the complete Catalan theorem")
