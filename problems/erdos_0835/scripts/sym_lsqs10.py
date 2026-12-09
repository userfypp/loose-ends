"""No large set of SQS(10) (7 pairwise disjoint SQS(10) on 10 points), hence no P(6):
deriving P(6) at a 2-set gives an LSQS(10).  Used in Proposition D.  Exact cover with xc:
items = the 210 quadruples, options = all SQS(10) on [10] (found by xc from scratch)."""
import subprocess, os
from itertools import combinations
XC = os.path.join(os.path.dirname(os.path.abspath(__file__)), "xc")
Q = list(combinations(range(10), 4)); qi = {q: i for i, q in enumerate(Q)}
T = list(combinations(range(10), 3)); ti = {t: i for i, t in enumerate(T)}
inp = f"{len(T)} 0 {len(Q)}\n" + "".join("4 " + " ".join(str(ti[t]) for t in combinations(q, 3)) + "\n" for q in Q)
out = subprocess.run([XC, "0", "dump"], input=inp, capture_output=True, text=True).stdout
sqs = [frozenset(map(int, l.split())) for l in out.splitlines() if l and not l.startswith("count")]
print("SQS(10) on 10 labelled points:", len(sqs))
assert len(sqs) == 2520  # 10!/|PGammaL(2,9)| = 3628800/1440 and all(len(s) == 30 for s in sqs)
inp2 = f"{len(Q)} 0 {len(sqs)}\n" + "".join("30 " + " ".join(map(str, sorted(s))) + "\n" for s in sqs)
r = subprocess.run([XC, "0"], input=inp2, capture_output=True, text=True)
print("large sets (7 disjoint SQS(10) covering all quadruples):", r.stdout.strip(), r.stderr.strip())
assert r.stdout.strip() == "count 0"
print("all checks passed")

def large_sets(v, t):
    """count of large sets of S(t-1,t,v) on [v] (all systems listed by xc first)."""
    B = list(combinations(range(v), t)); S = list(combinations(range(v), t - 1)); si = {s: i for i, s in enumerate(S)}
    inp = f"{len(S)} 0 {len(B)}\n" + "".join(f"{t} " + " ".join(str(si[s]) for s in combinations(b, t - 1)) + "\n" for b in B)
    out = subprocess.run([XC, "0", "dump"], input=inp, capture_output=True, text=True).stdout
    sy = [sorted(map(int, l.split())) for l in out.splitlines() if l and not l.startswith("count")]
    inp2 = f"{len(B)} 0 {len(sy)}\n" + "".join(f"{len(s)} " + " ".join(map(str, s)) + "\n" for s in sy)
    return len(sy), subprocess.run([XC, "0"], input=inp2, capture_output=True, text=True).stdout.strip()
print("controls: STS(7):", large_sets(7, 3), " STS(9):", large_sets(9, 3))
