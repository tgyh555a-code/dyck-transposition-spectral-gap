"""Rebuild the Lean modules from source in a clean directory. No downloads.

Use python verify_lean.py --mathlib PATH_TO_BUILT_MATHLIB
By default this uses elan. Pass --lean PATH to use an offline Lean 4.19.0 binary.
"""
from pathlib import Path
import argparse
from datetime import datetime, timezone
import hashlib
import os
import re
import shutil
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent
TOOLCHAIN = "leanprover/lean4:v4.19.0"
MODULES = ["Covariance", "Scalar", "Boundary", "AllSteps", "Coefficients",
           "Transfer", "Stars", "Induction"]
GRAPH = [
    "ConcreteGraph", "Layers", "Potential", "Incidence", "Counting", "Weights",
    "Energy", "Moments", "Split", "TwinLayers", "TwinEnergy", "Mixture",
    "Shifted", "Clone", "Base", "Pairs", "RankTwo", "PairPotential", "Cells",
    "Witness", "Poisson", "GraphTheorem", "Schur", "FiniteData", "Case33",
    "Case43", "Case44", "Data44", "Laplacian", "Certified", "Resolvent", "SmallRanks",
    "GraphLower", "Sharp", "DyckWords",
]
MODULES += GRAPH
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(cmd, cwd, env):
    out = subprocess.run(cmd, cwd=cwd, env=env, encoding="utf8",
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if out.returncode:
        raise RuntimeError(out.stdout)
    return out.stdout.strip()


def check(mathlib, binary=None, *, real=False, replay=False):
    lean = [str(binary.resolve())] if binary else ["lean", "+" + TOOLCHAIN]
    if (mathlib / "lean-toolchain").read_text(encoding="utf8").strip() != TOOLCHAIN:
        raise ValueError("The mathlib checkout must use " + TOOLCHAIN)
    libs = [mathlib/".lake"/"build"/"lib"/"lean"]
    if not (libs[0]/"Mathlib"/"Tactic"/"Ring.olean").is_file():
        raise FileNotFoundError("Build mathlib or install its matching cache first")
    packages = mathlib/".lake"/"packages"
    if not packages.is_dir() and mathlib.parent.name == "packages":
        packages = mathlib.parent
    for dep in sorted(packages.iterdir()):
        if dep.resolve() == mathlib:
            continue
        sub = dep/".lake"/"build"/"lib"/"lean"
        if sub.is_dir():
            libs.append(sub)
    stamp = lambda: datetime.now(timezone.utc).isoformat(timespec="seconds")
    lines = ["Clean build started " + stamp()]
    with tempfile.TemporaryDirectory(prefix="dyck-lean-") as temp:
        dest = Path(temp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [dest]+libs)))
        lines.append(run(lean+["--version"],dest,env))
        if not re.search(r"Lean \(version 4\.19\.0[,)]", lines[-1]):
            raise RuntimeError("Expected Lean 4.19.0")
        lines.append("Toolchain " + TOOLCHAIN)
        for cfg in ["lake-manifest.json","lean-toolchain"]:
            lines.append("mathlib "+cfg+" SHA256 "+hashlib.sha256((mathlib/cfg).read_bytes()).hexdigest())
        count = 0
        modules = MODULES + (["RealGap"] if real else [])
        seen = set()
        for name in modules:
            fn = name+".lean"
            shutil.copyfile(ROOT/fn, dest/fn)
            data = (dest/fn).read_bytes()
            src = data.decode("utf8")
            reports = re.findall(r"^#print axioms (\S+)", src, re.M)
            if not reports or re.search(r"\b(sorry|admit|axiom|native_decide)\b",src):
                raise RuntimeError("Check declarations in "+fn)
            out = run(lean+["-DwarningAsError=true", "-o", name+".olean", fn],dest,env)
            records = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",out)
            namespace = "DyckCovariance" if name == "Covariance" else "DyckStep"
            seen.update(n for n, _ in records)
            if name in GRAPH or name == "RealGap":
                namespace = "DyckGraph"
            if [n for n, _ in records] != [namespace+"."+q for q in reports]:
                raise RuntimeError("Missing axiom output\n"+out)
            if any(set(a.split(", ")) - ALLOWED for _,a in records):
                raise RuntimeError("Unapproved dependency\n"+out)
            lines += ["", fn+" SHA256 "+hashlib.sha256(data).hexdigest(), out]
            print(fn, len(records), "axiom reports OK", flush=True)
            count += len(records)
        targets = {"graph_gap", "dyck_gap", "proposal_gap"}
        if real:
            targets.update({"real_graph_gap", "real_dyck_gap", "real_proposal_gap"})
        if not {"DyckGraph."+n for n in targets}.issubset(seen):
            raise RuntimeError("Final theorem not reported")
        if replay:
            shutil.copyfile(ROOT/"Replay.lean", dest/"Replay.lean")
            result = run(lean+["-DwarningAsError=true", "--run", "Replay.lean"], dest, env)
            if "Kernel replay passed" not in result:
                raise RuntimeError(result)
            lines.extend(["", result])
            print(result, flush=True)
    lines.extend(["", "Clean build finished "+stamp(),
                  f"{len(modules)} modules and {count} axiom reports passed.",
                  "Scope: sharp Poincare inequality for G(a,r) and balanced Dyck words.",
                  "The final theorem includes both the lower bound and attainment."])
    (ROOT/"LEAN-REPORT.txt").write_text("\n".join(lines)+"\n",encoding="utf8")
    print("\n".join(lines[-4:]))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--mathlib",type=Path,default=os.getenv("MATHLIB_DIR"))
    cli.add_argument("--lean", type=Path, help="Path to the pinned lean executable")
    cli.add_argument("--real", action="store_true", help="Also build RealGap with Mathlib.Data.Real.Basic")
    cli.add_argument("--replay", action="store_true", help="Replay the 43 core modules in the kernel")
    args = cli.parse_args()
    if args.mathlib is None:
        cli.error("Specify --mathlib or MATHLIB_DIR")
    check(args.mathlib.resolve(), args.lean, real=args.real, replay=args.replay)
