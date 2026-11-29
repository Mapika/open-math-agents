"""Validate the lower packing and regenerate/check any of the seven LRAT refutations."""
import argparse
import hashlib
import json
from itertools import product
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from cert33 import generate

HERE = Path(__file__).resolve().parent

def digest(path):
    with path.open("rb") as fp:
        return hashlib.file_digest(fp, "sha256").hexdigest()

def check_packing():
    witness = json.loads((HERE/"packing33.json").read_text())
    if witness["N"] != 33 or len(witness["tiles"]) != 214:
        raise ValueError("Expected 214 tiles on the 33-square")
    free = set(product(range(33), repeat=2))
    for r,c,a,b in witness["tiles"]:
        if a not in (-1, 1) or b not in (-1, 1):
            raise ValueError("Invalid rotation")
        # A tile occupies a row and a column of a 3-square, meeting at a corner.
        cells = {(r+a,c+j) for j in (-1,0,1)} | {(r+i,c+b) for i in (-1,0,1)}
        if len(cells) != 5 or not cells <= free:
            raise ValueError("Out of bounds or overlapping")
        free -= cells
    if len(free) != 19:
        raise ValueError("Incorrect uncovered area")
    print("33 by 33: 214 disjoint V-pentominoes, 19 holes",flush=True)

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("cases",type=int,nargs="*",default=list(range(7)))
    p.add_argument("--solver",default="cadical")
    p.add_argument("--checker",default="lrat-check")
    p.add_argument("--workdir",help="Parent directory for temporary CNF and proof")
    args=p.parse_args()
    check_packing()
    manifest=json.loads((HERE/"manifest33.json").read_text())
    for i in args.cases:
        if i not in range(7):
            p.error("Case numbers range from 0 to 6")
        with TemporaryDirectory(dir=args.workdir) as d:
            cnf=Path(d)/"case.cnf";trace=Path(d)/"case.lrat"
            generate(i,cnf)
            if digest(cnf)!=manifest[str(i)]["cnf_sha256"]:
                raise ValueError(f"Case {i}: unexpected CNF")
            solve=subprocess.run([args.solver,"--lrat","--no-binary",str(cnf),str(trace)],capture_output=True,text=True)
            if solve.returncode!=20 or "s UNSATISFIABLE" not in solve.stdout.splitlines():
                raise RuntimeError(f"Case {i}: solver did not refute the CNF")
            result=subprocess.run([args.checker,str(cnf),str(trace)],capture_output=True,text=True,check=True)
            if "c VERIFIED" not in result.stdout.splitlines():
                raise RuntimeError(f"Case {i}: certificate rejected")
            match = digest(trace)==manifest[str(i)]["lrat_sha256"]
            print(f"Case {i}: independently checked UNSAT; reference proof hash match {match}",flush=True)
if __name__=="__main__":main()
