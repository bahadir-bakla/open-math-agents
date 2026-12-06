import re
import subprocess
import sys
from pathlib import Path

source = Path(sys.argv[1]).read_text(encoding="utf-8")
theorems = re.findall(r"^theorem (?:BealLayers\.)?(\w+)", source, re.MULTILINE)
if not theorems or len(set(theorems)) != len(theorems):
    raise SystemExit("Missing or duplicate public theorem names")

query = source + "\n" + "\n".join("#print axioms BealLayers." + lemma for lemma in theorems)
run = subprocess.run(["lake", "env", "lean", "--stdin"], input=query, text=True,
                     stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
print(run.stdout, end="")
if run.returncode:
    raise SystemExit(run.returncode)
allowed = {"propext", "Classical.choice", "Quot.sound"}
for lemma in theorems:
    name = "BealLayers." + lemma
    line = re.search(re.escape("'" + name + "' depends on axioms:") + r"\s*\[([^\]]*)\]", run.stdout)
    if line:
        axioms = {s.strip() for s in line[1].split(",") if s.strip()}
        if axioms <= allowed:
            continue
        raise SystemExit(f"Unexpected axioms of {name}: {axioms - allowed}")
    if f"'{name}' does not depend on any axioms" not in run.stdout:
        raise SystemExit("Missing kernel axiom report for " + name)
print(f"Verified {len(theorems)} public theorems")
