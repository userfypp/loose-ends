"""T2: the small-k failures with k+1 prime, located at the level where they occur.

P(k) restricted to a (k+1+t)-set gives a large set LS(t,t+1,k+1+t) with k+1 classes.
 k=4: t=2 -> LSTS(7) needs 5 disjoint Fano planes  (classically at most 2: Cayley).
 k=4: t=3 -> LS(3,4,8) needs 5 disjoint SQS(8).
 k=6: t=3 -> LSQS(10) needs 7 disjoint SQS(10)    (Kramer-Mesner 1974: at most 5).
We enumerate every system on the point set as the orbit of one system under S_v
(each of these systems is unique up to isomorphism) and compute the maximum number
of pairwise disjoint ones (max clique in the disjointness graph).
Usage: python3 t2_small_controls.py
"""
from itertools import combinations


def orbit(blocks, v):
    start = frozenset(frozenset(b) for b in blocks)
    gens = [tuple([1, 0] + list(range(2, v))), tuple(list(range(1, v)) + [0])]
    seen = {start}
    todo = [start]
    while todo:
        s = todo.pop()
        for g in gens:
            t = frozenset(frozenset(g[x] for x in b) for b in s)
            if t not in seen:
                seen.add(t)
                todo.append(t)
    return list(seen)


def max_disjoint(systems):
    n = len(systems)
    allb = sorted({b for s in systems for b in s}, key=sorted)
    idx = {b: i for i, b in enumerate(allb)}
    masks = [sum(1 << idx[b] for b in s) for s in systems]
    adj = [0] * n
    for i in range(n):
        for j in range(i + 1, n):
            if masks[i] & masks[j] == 0:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    best = [0]

    def expand(size, cand):
        if size > best[0]:
            best[0] = size
        while cand:
            if size + bin(cand).count('1') <= best[0]:
                return
            i = cand.bit_length() - 1
            cand &= ~(1 << i)
            expand(size + 1, cand & adj[i])
    expand(0, (1 << n) - 1)
    return best[0]


fano = [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5), (1, 4, 6), (2, 3, 6), (2, 4, 5)]
# SQS(8): the 14 planes of AG(3,2) on F_2^3
sqs8 = [b for b in combinations(range(8), 4) if b[0] ^ b[1] ^ b[2] ^ b[3] == 0]
# SQS(10): 3-(10,4,1) design from PGL(2,9)-orbit; build greedily by exact search instead
def sqs10():
    pts = range(10)
    trip = {t: 0 for t in combinations(pts, 3)}
    quads = list(combinations(pts, 4))
    sol = []

    def rec():
        free = next((t for t, c in trip.items() if c == 0), None)
        if free is None:
            return True
        for q in quads:
            if set(free) <= set(q) and all(trip[t] == 0 for t in combinations(q, 3)):
                for t in combinations(q, 3):
                    trip[t] = 1
                sol.append(q)
                if rec():
                    return True
                sol.pop()
                for t in combinations(q, 3):
                    trip[t] = 0
        return False
    assert rec()
    return sol


if __name__ == '__main__':
    for name, B, v, need in [('STS(7)', fano, 7, 5), ('SQS(8)', sqs8, 8, 5), ('SQS(10)', sqs10(), 10, 7)]:
        orb = orbit(B, v)
        print(f"{name}: {len(orb)} systems on {v} points; max pairwise disjoint = {max_disjoint(orb)}; "
              f"large set needs {need}")
