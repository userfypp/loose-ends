"""T3: quotient (partition-profile) integer programs for large sets LS(t, t+1, v), N = v - t classes.

Fix a partition of the v points into parts of sizes mu.  For each class i and each block
profile x (x_r points in part r, sum x = t+1) let n[i,x] >= 0 be an integer.  Necessary:
  (a) for each class i and each t-set profile s: sum_x prod C(x_r, s_r) n[i,x] = prod C(mu_r, s_r)
  (b) for each profile x: sum_i n[i,x] = prod C(mu_r, x_r)          (classes partition all blocks)
  (c) optionally (top level v = 2t+2 only): n[i,x] = n[i, mu - x]     (complement closure, t+1 even)
Infeasibility for some mu proves that the large set does not exist.
Controls: LSTS(7), LS(3,4,8), LSQS(10), LS(5,6,12) do not exist; LSTS(9), LSTS(13) exist.
Usage: python3 t3_quotient_ip.py [maxparts] [timelimit]
"""
import sys
import time
from math import comb, prod
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds


def compositions(total, caps):
    if not caps:
        if total == 0:
            yield ()
        return
    for a in range(min(total, caps[0]) + 1):
        for rest in compositions(total - a, caps[1:]):
            yield (a,) + rest


def partitions(n, maxpart=None):
    if maxpart is None:
        maxpart = n
    if n == 0:
        yield ()
        return
    for a in range(min(n, maxpart), 0, -1):
        for rest in partitions(n - a, a):
            yield (a,) + rest


def quotient_ip(v, t, mu, complement=False, tl=20.0):
    N = v - t
    X = list(compositions(t + 1, list(mu)))
    S = list(compositions(t, list(mu)))
    nx = len(X)
    nvar = N * nx
    rows, rhs = [], []
    for i in range(N):
        for s in S:
            r = np.zeros(nvar)
            for j, x in enumerate(X):
                c = prod(comb(x[q], s[q]) for q in range(len(mu)))
                if c:
                    r[i * nx + j] = c
            rows.append(r)
            rhs.append(prod(comb(mu[q], s[q]) for q in range(len(mu))))
    ub = np.zeros(nvar)
    for j, x in enumerate(X):
        r = np.zeros(nvar)
        M = prod(comb(mu[q], x[q]) for q in range(len(mu)))
        for i in range(N):
            r[i * nx + j] = 1
            ub[i * nx + j] = M
        rows.append(r)
        rhs.append(M)
    if complement:
        pos = {x: j for j, x in enumerate(X)}
        for i in range(N):
            for j, x in enumerate(X):
                y = tuple(mu[q] - x[q] for q in range(len(mu)))
                jj = pos[y]
                if jj > j:
                    r = np.zeros(nvar)
                    r[i * nx + j] = 1
                    r[i * nx + jj] = -1
                    rows.append(r)
                    rhs.append(0)
    A = np.array(rows)
    b = np.array(rhs, dtype=float)
    res = milp(c=np.zeros(nvar), constraints=LinearConstraint(A, b, b), integrality=np.ones(nvar),
               bounds=Bounds(np.zeros(nvar), ub), options={'time_limit': tl})
    return {0: 'feasible', 2: 'INFEASIBLE', 1: 'timeout'}.get(res.status, f'status{res.status}'), nvar


def run(v, t, maxparts, tl, complement=False, label=''):
    t0 = time.time()
    infeas, timeouts, tested = [], [], 0
    for mu in partitions(v):
        if len(mu) > maxparts or len(mu) < 2:
            continue
        st, nvar = quotient_ip(v, t, mu, complement, tl)
        tested += 1
        if st == 'INFEASIBLE':
            infeas.append(mu)
        elif st != 'feasible':
            timeouts.append(mu)
    print(f"{label} LS({t},{t+1},{v}) N={v-t} compl={complement} parts<={maxparts}: tested {tested}, "
          f"infeasible {len(infeas)} {infeas[:4]}, undecided {len(timeouts)} {timeouts[:3]}  [{time.time()-t0:.0f}s]",
          flush=True)


if __name__ == '__main__':
    maxparts = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    tl = float(sys.argv[2]) if len(sys.argv) > 2 else 10.0
    # controls (nonexistent)
    run(7, 2, 7, tl, label='[control, does not exist]')
    run(8, 3, 8, tl, complement=True, label='[control, does not exist; = P(4)]')
    run(10, 3, maxparts, tl, label='[control, does not exist; k=6]')
    run(12, 5, maxparts, tl, complement=True, label='[control, does not exist; = P(6)]')
    # controls (exist)
    run(9, 2, maxparts, tl, label='[control, exists]')
    # targets
    run(20, 3, maxparts, tl, label='[k=16 target LSQS(20)]')
    run(21, 4, maxparts, tl, label='[k=16 target LS(4,5,21)]')
    run(15, 4, maxparts, tl, label='[control, S(4,5,15) does not exist; k=10]')
