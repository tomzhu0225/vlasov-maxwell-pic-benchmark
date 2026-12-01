#!/usr/bin/env python3
"""Compile all 16 downstream Lean 4 oracle modules in automatic topological order."""
import argparse, os, re, subprocess, sys
from pathlib import Path

def topo_order(here: Path):
    mods = {p.stem: p for p in sorted(here.glob("*.lean"))}
    deps = {m: [i for i in re.findall(r"^import\s+([A-Za-z0-9_]+)", p.read_text(), re.M) if i in mods]
            for m, p in mods.items()}
    done, order = set(), []
    def visit(m):
        if m in done:
            return
        for d in deps[m]:
            visit(d)
        done.add(m)
        order.append(m)
    for m in sorted(mods):
        visit(m)
    return order

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lean", type=Path, required=True)
    ap.add_argument("--mathlib", type=Path, required=True)
    ap.add_argument("--oai-build", type=Path, required=True)
    args = ap.parse_args()
    here = Path(__file__).resolve().parent
    out = here / "build"
    out.mkdir(exist_ok=True)
    libs = [out, args.oai_build.resolve(), args.mathlib.resolve() / ".lake/build/lib/lean",
            *sorted((args.mathlib.resolve() / ".lake/packages").glob("*/.lake/build/lib/lean"))]
    env = os.environ | {"LEAN_PATH": os.pathsep.join(str(p) for p in libs)}
    for mod in topo_order(here):
        cmd = [str(args.lean.resolve()), "-o", str(out / f"{mod}.olean"), f"{mod}.lean"]
        p = subprocess.run(cmd, cwd=here, env=env, capture_output=True, text=True)
        if p.returncode != 0:
            sys.stderr.write(f"FAILED {mod}:\n{p.stdout}\n{p.stderr}\n")
            raise SystemExit(p.returncode)
        print(f"OK {mod}", flush=True)

if __name__ == "__main__":
    main()
