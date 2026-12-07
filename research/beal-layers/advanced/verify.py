"""Build the four public modules and audit the declared conclusions on a pinned Lean environment."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

src = Path(sys.argv[1]).resolve()
selection = json.loads(Path(sys.argv[2]).read_text())
allowed = {"propext","Classical.choice","Quot.sound"}
with TemporaryDirectory(prefix="beal-spectral-") as build:
    os.environ["LEAN_PATH"]=build+os.pathsep+os.environ["LEAN_PATH"]
    for module,names in selection.items():
        print("Checking",module,flush=True)
        subprocess.run(["lean","--trust=0","--root="+str(src),"-o",
            str(Path(build)/(module+".olean")),str(src/(module+".lean"))],check=True)
        query="import "+module+"\n"+"\n".join("#print axioms "+name for name in names)
        result=subprocess.run(["lean","--trust=0","--stdin"],input=query,text=True,
            stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        print(result.stdout,flush=True)
        result.check_returncode()
        for name in names:
            prefix=re.escape("'"+name+"' depends on axioms:")
            match=re.search(prefix+r"\s*\[([^\]]*)\]",result.stdout)
            if match:
                assert {a.strip() for a in match[1].split(",")}<=allowed,name
            else:
                assert f"'{name}' does not depend on any axioms" in result.stdout,name
    print("Verified",sum(map(len,selection.values())),"conclusions across",len(selection),"modules")
