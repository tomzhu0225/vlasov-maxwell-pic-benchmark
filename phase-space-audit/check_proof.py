"""Check the new Lean source with the same upstream binaries used for the original article."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
UPSTREAM = ("Flow/WithinFlow","Retarded/RetardedPhaseDomain")
AXIOMS = {"propext","Classical.choice","Quot.sound"}


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean",type=Path,required=True)
    ap.add_argument("--upstream-build",type=Path,required=True)
    ap.add_argument("--mathlib",type=Path,required=True)
    ap.add_argument("--write",type=Path)
    args=ap.parse_args()
    files=HERE.parent/"benchmark/lean/upstream-sources"
    if not files.exists(): # In the stand-alone supplement, sources belong to the v1 release.
        files=None
    objects={}
    sources={}
    for piece in UPSTREAM:
        path=Path("OAI/Analysis/VlasovMaxwell")/piece
        objects[piece]=digest((args.upstream_build/path).with_suffix(".olean"))
        if files:
            sources[piece]=digest((files/path).with_suffix(".lean"))
    libs=[args.upstream_build,args.mathlib/".lake/build/lib/lean",
          *sorted((args.mathlib/".lake/packages").glob("*/.lake/build/lib/lean"))]
    env=os.environ|{"LEAN_PATH":os.pathsep.join(str(p.resolve()) for p in libs),"LEAN_NUM_THREADS":"2"}
    src=HERE/"PhaseOccupancy.lean"
    proc=subprocess.run([args.lean.resolve(),src.name],cwd=HERE,env=env,capture_output=True,text=True)
    if proc.returncode:
        raise RuntimeError(proc.stdout+proc.stderr)
    declarations={}
    for theorem,axioms in re.findall(r"'PlasmaOccupancy\.(\w+)' depends on axioms: \[([^\]]*)\]",proc.stdout):
        used=sorted(x.strip() for x in axioms.split(",") if x.strip())
        if not set(used).issubset(AXIOMS): raise ValueError(used)
        declarations[theorem]=used
    if set(declarations)!=set(re.findall(r"^#print axioms (\w+)",src.read_text(),re.M)):
        raise ValueError("A checked result is missing")
    result=dict(compiler=subprocess.check_output([args.lean.resolve(),"--version"],text=True).strip(),
                mathlib_revision=subprocess.check_output(["git","-C",args.mathlib,"rev-parse","HEAD"],text=True).strip(),
                source_sha256=digest(src), imported_object_sha256=objects,declared_axioms=declarations)
    if files:result["upstream_source_sha256"]=sources
    if args.write:
        with args.write.open("x") as stream: stream.write(json.dumps(result,indent=2)+"\n")
    else:
        expected=json.loads((HERE/"measurements/lean.json").read_text())
        for key,value in result.items():
            if value!=expected[key]: raise ValueError(f"Proof binding differs: {key}")
    print(proc.stdout.strip())


if __name__=="__main__":
    main()
