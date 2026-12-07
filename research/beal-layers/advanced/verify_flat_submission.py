"""Check the new reduction against main, then check its three subproofs."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

receipt = json.loads(Path(sys.argv[1]).read_text())
source = Path(sys.argv[2]).resolve()
assert subprocess.check_output(["git","rev-parse","HEAD"],text=True).strip() == receipt["checker_main"]
for name, expected in receipt["files"].items():
    data = (source/name).read_bytes()
    digest = hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
    assert digest == expected,name
new = sorted(receipt["new"])
reductions = [name for name in new if name.startswith("reductions/")]
proofs = [name for name in new if name.startswith("proofs/")]
assert len(reductions)==1 and len(proofs)==3 and len(new)==4
stem = Path(reductions[0]).stem
assert set(proofs)=={f"proofs/{stem}.H{i}.lean" for i in (1,2,3)}
parent = stem.rsplit(".H",1)[0]
assert Path(f"reductions/{parent}.lean").is_file()
print(f"Matched {len(receipt['files'])} file hashes. Checking {stem} against merged {parent}.",flush=True)
with tempfile.TemporaryDirectory() as temp:
    result = Path(temp)/"verdict.json"
    for name in reductions+proofs:
        target = Path(name)
        assert not target.exists(),name
        target.parent.mkdir(exist_ok=True,parents=True)
        shutil.copyfile(source/name,target)
        result.unlink(missing_ok=True)
        subprocess.run(["bash","tools/check.sh",name,str(result)],check=False)
        verdict = json.loads(result.read_text())
        print(name,verdict["verdict"],verdict["reason"],flush=True)
        assert verdict["file"]==name and verdict["verdict"]=="accepted",verdict.get("log","")[-5000:]
        if name in proofs:
            target.unlink()
