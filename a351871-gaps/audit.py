"""Verify the source inventory, dependency pins, theorem contracts and kernel replay."""
import hashlib
import json
from pathlib import Path
import re
import subprocess as sp
import sys

ROOT=Path(__file__).resolve().parent
SOURCES=[ROOT/"Gaps.lean",*sorted((ROOT/"Gaps").glob("*.lean"))]
MODULES={p.relative_to(ROOT).with_suffix("").as_posix().replace("/",".") for p in SOURCES}
ALLOWED={"propext","Classical.choice","Quot.sound"}


def require(ok, why):
    if not ok:
        raise ValueError(why)


def run(*cmd):
    p=sp.run(cmd,cwd=ROOT,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
    if p.returncode:
        print(p.stdout,flush=True)
        p.check_returncode()
    return p.stdout


def inventory():
    files=set()
    for line in (ROOT/"SHA256SUMS").read_text(encoding="utf-8").splitlines():
        sha,rel=line.split("  ",1)
        p=(ROOT/rel).resolve()
        require(ROOT in p.parents and rel not in files,"invalid entry "+rel)
        require(hashlib.sha256(p.read_bytes()).hexdigest()==sha,"different file "+rel)
        files.add(rel)
    require(len(MODULES)==60 and len(SOURCES)==60,"module count")
    for p in SOURCES+[ROOT/"Audit.lean"]:
        require(p.relative_to(ROOT).as_posix() in files,"missing source "+p.name)
        s=p.read_text(encoding="utf-8")
        require(not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|partial|native_decide|implemented_by|run_cmd)\b",s),p.name)
        for name in re.findall(r"^import (\S+)",s,re.M):
            require(name in MODULES or name.split(".")[0]=="Mathlib",name)
    print("PASS: verified",len(files),"files and",len(MODULES),"local library modules",flush=True)


def audit():
    ver=run("lean","--version")
    require("version 4.33.1," in ver,ver)
    print(ver.strip(),flush=True)
    deps=json.loads((ROOT/"lake-manifest.json").read_text())["packages"]
    require(len(deps)==9,"manifest inventory")
    for dep in deps:
        path=ROOT/".lake/packages"/dep["name"]
        require(run("git","-C",path,"rev-parse","HEAD").strip()==dep["rev"],dep["name"])
        require(not run("git","--no-optional-locks","-C",path,"status","--porcelain","--untracked-files=no"),dep["name"])
    print("PASS: nine Git dependency pins and tracked source trees",flush=True)
    lib=ROOT/".lake/build/lib/lean"
    objects={(lib/(n.replace(".","/")+".olean")).resolve() for n in MODULES}
    require({p.resolve() for p in lib.rglob("*.olean")}==objects,"local object inventory")
    chosen={Path(l).resolve() for l in run("lean","--deps","Audit.lean").splitlines() if l.strip()}
    require((lib/"Gaps.olean").resolve() in chosen,"unexpected Gaps.olean")
    output=run("lean","-DwarningAsError=true","Audit.lean")
    names=set((ROOT/"axioms.txt").read_text(encoding="utf-8").splitlines())
    rows=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",output)
    empty=re.findall(r"'([^']+)' does not depend on any axioms",output)
    prints=rows+[(n,"") for n in empty]
    require(len(names)==len(prints)==205 and {n for n,_ in prints}==names,"unexpected declaration set")
    for n,raw in prints:
        axioms={x.strip() for x in raw.split(",") if x.strip()}
        require(axioms<=ALLOWED,n+" uses "+raw)
    require(len(re.findall(r"^example\b",(ROOT/"Audit.lean").read_text(encoding="utf-8"),re.M))==15,"type checks")
    print(output,end="")
    print("PASS: 15 contracts and",len(prints),"axiom lists",flush=True)


def replay():
    proc=sp.Popen(["leanchecker","-v","Gaps"],cwd=ROOT,stdout=sp.PIPE,text=True)
    names=[]
    for line in proc.stdout:
        print(line,end="",flush=True)
        if line.startswith("replaying "):
            names.append(line.split()[1])
    require(proc.wait()==0,"leanchecker failed")
    require(set(names)==MODULES and len(names)==len(MODULES),"wrong replay inventory")
    print("PASS: kernel replay of",len(names),"modules",flush=True)


if __name__=="__main__":
    inventory()
    if sys.argv[1:]==["--integrity"]:
        sys.exit(0)
    require(len(sys.argv)==1,"unknown flag")
    audit()
    replay()
