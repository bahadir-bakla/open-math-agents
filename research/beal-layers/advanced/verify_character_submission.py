"""Replay the revised reduction and both children on the pinned upstream checker."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


receipt_path = Path(sys.argv[1])
receipt = json.loads(receipt_path.read_bytes())
prior = json.loads(receipt_path.with_name("mixed_support_submission.json").read_bytes())
source = Path(sys.argv[2]).resolve()
files, old = receipt["files"], prior["files"]
assert prior["head"] == receipt["previous_submission"] and len(old) == 117
assert subprocess.check_output(["git","rev-parse","HEAD"],text=True).strip() == receipt["checker_main"]
for name, expected in receipt["checker_inputs"].items():
    assert blob(Path(name).read_bytes()) == expected,name
for name, expected in files.items():
    assert blob((source/name).read_bytes()) == expected,name

red = "reductions/BealConjecture.beal_conjecture.R1.H1.R3.lean"
h1, h3 = ("proofs/"+Path(red).stem+f".H{i}.lean" for i in (1,3))
parent = "reductions/BealConjecture.beal_conjecture.R1.lean"
assert set(files)-set(old) == {h3} and not set(old)-set(files) and len(files) == 118
assert {k for k in old if old[k]!=files[k]} == {red}
assert receipt["modified"] == [red] and receipt["added"] == [h3]
assert receipt["retained_proof"] == h1 and files[h1] == old[h1]
assert receipt["replay"] == [red,h1,h3]
print("Matched 118 platform blobs. Replaying one amended reduction, its retained H1, and its new H3.",flush=True)

with tempfile.TemporaryDirectory() as stage:
    result = Path(stage)/"verdict.json"
    for name in receipt["replay"]:
        target = Path(name)
        prereq = parent if name == red else red
        details = receipt["local_verdicts"][name]
        assert (details["blob"], details["prerequisite"], details["prerequisite_blob"]) == (
            files[name], prereq, blob(Path(prereq).read_bytes()))
        assert not target.exists(),name
        target.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(source/name,target)
        result.unlink(missing_ok=True)
        subprocess.run(["bash","tools/check.sh",name,str(result)],check=False)
        verdict = json.loads(result.read_bytes())
        print(name,verdict["verdict"],verdict["reason"],flush=True)
        assert verdict["file"]==name and verdict["prerequisite"]==prereq
        assert verdict["verdict"]=="accepted" and verdict["ok"] and not verdict["errors"],verdict.get("log","")[-4000:]
        if name in (h1,h3):
            target.unlink()
