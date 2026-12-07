"""Build the external Catalan theorem's local import closure with bounded parallelism."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import os
from pathlib import Path
import re
import subprocess

repo = Path(os.environ.get("CATALAN_SOURCE",
    "/var/tmp/beal-lts-8431/catalan-lean4-4bf1f742eb341decbdfc59ec56e1616f4d13e33b")).resolve()
workers = int(os.environ.get("CATALAN_WORKERS", "6"))
out = repo / ".h3-checked"
out.mkdir(exist_ok=True)
target = "Catalan.Final.Assembly"
roots = [repo, repo / "vendor/ClassFieldTheory/Lean4"]
source = {}
dependencies = {}
import_line = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+([\w.]+)", re.M)

def artifact(module):
    return (out / module.replace(".", "/")).with_suffix(".olean")

def discover(module):
    if module in dependencies:
        return
    path = Path(*module.split(".")).with_suffix(".lean")
    root = next((r for r in roots if (r / path).is_file()), None)
    if root is None:
        raise RuntimeError(f"Unresolved local module {module}")
    source[module] = (root, path)
    imports = import_line.findall((root / path).read_text(encoding="utf-8"))
    deps = {dep for dep in imports if dep.split(".")[0] in
            {"Catalan", "ClassFieldTheory", "ValuedFieldTheory", "GaloisCohomology"}}
    dependencies[module] = deps
    for dep in deps:
        discover(dep)

def build(module):
    root, path = source[module]
    dest = artifact(module)
    dest.parent.mkdir(exist_ok=True, parents=True)
    options = ["-DmaxHeartbeats=1000000"] if module.startswith("ClassFieldTheory.") else []
    cmd = ["lean", "-j", "2", "--trust=0", *options, "-o", str(dest), str(path)]
    with dest.with_suffix(".log").open("w") as log:
        subprocess.run(cmd, cwd=root, stdout=log, stderr=subprocess.STDOUT, check=True)

discover(target)
os.environ["LEAN_PATH"] = str(out) + ":" + os.environ["LEAN_PATH"]
done = {m for m in dependencies if artifact(m).is_file()}
pending = set(dependencies).difference(done)
print(f"Target {target}: {len(dependencies)} project modules, {len(done)} already built", flush=True)
jobs = {}
with ThreadPoolExecutor(max_workers=workers) as pool:
    while pending or jobs:
        ready = sorted(m for m in pending if dependencies[m] <= done)
        for m in ready[:workers-len(jobs)]:
            jobs[pool.submit(build, m)] = m
            pending.remove(m)
        if not jobs:
            raise RuntimeError(f"No ready job among {len(pending)} remaining modules")
        completed, _ = wait(jobs, return_when=FIRST_COMPLETED)
        for future in completed:
            m = jobs.pop(future)
            future.result()
            done.add(m)
            print(f"{len(done)}/{len(dependencies)} {m}", flush=True)
