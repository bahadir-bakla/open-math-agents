"""Check new submissions in the pinned environment and match the preceding verified files."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

receipt = json.loads(Path(sys.argv[1]).read_text())
source = Path(sys.argv[2]).resolve()
new = set(receipt["new"])
for name, expected in receipt["files"].items():
    raw = (source/name).read_bytes()
    actual = hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
    assert expected == actual, name
    dest=Path(name)
    dest.parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(source/name,dest)
print(f"{len(receipt['files'])-len(new)} unchanged files from successful run {receipt['baseline_run']}; checking {len(new)} new files",flush=True)
paths=sorted(new,key=lambda n:(not n.startswith("reductions/"),n.count("."),n))
with tempfile.TemporaryDirectory() as temp:
    result=Path(temp)/"verdict.json"
    for path in paths:
        result.unlink(missing_ok=True)
        subprocess.run(["bash","tools/check.sh",path,str(result)],check=False)
        verdict=json.loads(result.read_text())
        print(path, verdict["verdict"], verdict["reason"], flush=True)
        assert verdict["file"]==path and verdict["verdict"]=="accepted",verdict.get("log","")[-5000:]
