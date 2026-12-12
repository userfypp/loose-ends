"""Regenerate the 2,748 checked cyclic mixed CNFs and optionally replay SAT proofs.

Usage: python3 replay_cyclic_mixed.py OUTPUT [--solve] [--batch N] [--timeout S]
Node.js is needed for generation; --solve also needs CaDiCaL and drat-trim.
A reconstruction prints the number of matching CNFs; full replay additionally
requires UNSAT and 's VERIFIED' for every selected instance.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess

P = argparse.ArgumentParser(description=__doc__)
P.add_argument("output", type=Path)
P.add_argument("--solve", action="store_true")
P.add_argument("--batch", type=int, choices=range(1, 6))
P.add_argument("--timeout", type=float, default=120)
A = P.parse_args()
HERE = Path(__file__).resolve().parent
entries = []
for line in (HERE / "cyclic_mixed_cnf_hashes.tsv").read_text().splitlines():
    if not line or line.startswith("#"):
        continue
    batch, instance, digest = line.split("\t")
    batch = int(batch)
    if A.batch is None or batch == A.batch:
        entries.append((batch, instance, digest))
for batch in sorted({x[0] for x in entries}):
    dst = A.output / str(batch)
    dst.mkdir(parents=True, exist_ok=True)
    subprocess.run(["node", str(HERE / "cyclic_mixed_generate.js"), str(dst),
                    str(batch)], check=True, stdout=subprocess.DEVNULL)
for batch, instance, digest in entries:
    src = A.output / str(batch) / (instance + ".cnf")
    if sha256(src.read_bytes()).hexdigest() != digest:
        raise SystemExit(f"DIMACS hash mismatch: {instance}")
    if A.solve:
        proof = src.with_suffix(".drat")
        result = subprocess.run(["cadical", str(src), str(proof)],
                                check=False, capture_output=True, text=True,
                                timeout=A.timeout)
        if result.returncode != 20 or "s UNSATISFIABLE" not in result.stdout:
            raise SystemExit(f"Not decided UNSAT: {instance}")
        checked = subprocess.run(["drat-trim", str(src), str(proof)],
                                 check=False, capture_output=True, text=True,
                                 timeout=A.timeout)
        if "s VERIFIED" not in checked.stdout.splitlines():
            raise SystemExit(f"Not verified: {instance}")
        print(instance, "VERIFIED")
print(len(entries), "DIMACS hashes match")
