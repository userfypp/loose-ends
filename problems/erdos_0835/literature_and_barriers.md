# Erdős #835: literature check and obstructions for prime k+1 (9 December 2026)

Labels: **Source** (URL, theorem number), **Proved** (full proof here), **Computed** (script, command, output), **Speculation**.
Scripts: `scripts/lit_t1_intersections.py`, `lit_t2_small_controls.py`, `lit_t3_quotient_ip.py`, `lit_t4_johnson_chain.py` (run from `scripts/`). Notation: p = k+1, P(k) = "χ(J(2k,k)) = k+1".

## 1. What the sources say

1. **Source.** Problem page https://www.erdosproblems.com/835 (last edited 22 Jan 2026). It records failure for 3 ≤ k ≤ 8 (Brouwer's table) and Ma–Tang for k+1 not prime. There are no proof claims. The page was read on 9 Dec 2026 with curl (WebFetch got a 403).
2. **Source.** Forum https://www.erdosproblems.com/forum/thread/835. It has 9 comments, and new posts are suspended. In order:
   - Tang, 31 Dec 2025: the note.
   - Bloom, 31 Dec 2025: suggests a "monotonicity trick", i.e. a lower bound k+3 for k ≠ p−1 would give k+2 for all k.
   - eigensolver, 31 Dec 2025: the code-table bound excludes 3 ≤ k ≤ 14. His claim to have checked up to k ≤ 500 was withdrawn as a precision error. He cites [Jor25] for the optimality of the recursive Johnson bound.
   - Dillies, 26 Jan 2026: AlphaProof proved J(18,9), then all odd k. He observes that Johnson's bound gives χ ≥ k+2 exactly when k+1 is composite.
   - edkirkby, 14 Mar 2026: complement symmetry, stated without proof.
   - athvedt, 21 May 2026: derived designs, k = 10, 12 via S(4,5,15) and S(4,5,17).
   - KentaKitamura, 30 May 2026: complement closure proved via Hoffman equality, 1_C − j/(k+1) ∈ E_k, and the Eberlein eigenvalue (−1)^k of A ↦ A^c on E_k.
   - veljjanoski, 21 and 28 Sep 2026: no S(15,16,32) invariant under AGL(5,2) or PGL(2,31); PSL(2,31), AΓL(1,32) and AGL(1,32) undecided; no coloring invariant under an element of prime order 19, 23, 29 or 31. Code: https://github.com/veljjanoski/erdos835
3. **Source.** Ma–Tang note, https://github.com/QuanyuTang/erdos-problem-835/blob/main/On_Problem_835.pdf (read in full).
   - Prop. 2.1: P(k) ⇒ t | C(k+t, t−1) for 1 ≤ t ≤ k. Proof: a maximum independent set F has |F| ≥ C(2k,k)/(k+1). The members of F containing a fixed (k−t)-set λ give an edge-disjoint packing of K_t^{(t−1)} in K_{k+t}^{(t−1)}, of size ≤ ⌊C(k+t,t−1)/t⌋. Averaging over λ forces equality, so the floor must be exact.
   - Thm 2.2: take a prime q | k+1 with q ≤ k. Lucas gives C(k+q, q−1) ≡ 1 (mod q), because k+q ≡ q−1 (mod q).
   - Lemma 2.3: for prime k+1 = p, every divisibility holds. Proof: C(p−1+t, t−1) = (t/p)·C(p−1+t, t), and p divides the latter.
   - In design language, the quantity is the block count of a derived Steiner system; see Section 2.
4. **Source (priority, new to the repo).** S. F. Jørgensen, *On the clique covering numbers of Johnson graphs*, arXiv:2502.15019 (20 Feb 2025), Des. Codes Cryptogr. (2025), doi:10.1007/s10623-025-01663-3. Read in full.
   - **Prop. 4.5:** α(J(2k,k)) = C_k ⇒ k+1 prime. The proof iterates the Johnson bound A(N,4,k) ≤ ⌊N/k · A(N−1,4,k−1)⌋. Since P(k) ⇒ α ≥ C(2k,k)/(k+1) = C_k, and this bound gives α ≤ C_k, this is the composite case 10 months before Ma–Tang.
   - **Example 4.6:** using the table of Zeger–Vardy–Agrell (IEEE Trans. IT 46 (2000) 2373–2395), α(J(20,10)) ≤ 16652 < 16796 = C_10 and α(J(24,12)) ≤ 207078 < 208012 = C_12. This rules out k = 10 and k = 12, and the paper says that all other k with k+1 prime "are left open".
   - So the repo's k = 10, 12 (and PR #8338) were in print in Feb 2025.
   - Thm 4.12 there, θ(J(32,16)) = C_16, is about clique covers, not χ. It says nothing about S(15,16,32).
5. **Computed (t4).** The table chain that Jørgensen quotes. `python3 lit_t4_johnson_chain.py` gives:
   - A(15,4,5) ≤ 271 ⇒ A(20,4,10) ≤ 16652, and ≤ 272 already gives 16720 < 16796.
   - A(17,4,5) ≤ 474 ⇒ A(24,4,12) ≤ 207078, and ≤ 475 gives 207514 < 208012.
   - A(21,4,5) ≤ 1196 (no S(4,5,21)) would give A(32,4,16) ≤ 35323122 < C_16 = 35357670.
   - The codes.se table (https://codes.se/bounds/cw.html, read today) still lists A(20,4,5) ≤ 912 and A(21,4,5) ≤ 1197, the Johnson values, so there is no improvement.
6. **Source.** formal-conjectures PR #8338 (`gh pr view 8338`): by keremakir, opened 26 Nov 2026, state OPEN, not merged. It adds k = 10, 12 by derived designs and closes 3 ≤ k ≤ 15. The current `835.lean` on main states Ma–Tang (composite) and odd k as `sorry`-ed "research solved" theorems. The open statement is `erdos_835`.
7. **Source.** Other 2025–2026 items:
   - The literature summary https://erdosproblems.ai/wiki/problems/set_systems/E0835 (updated 4 Dec) lists the same forum items and no further manuscript.
   - MathWorld "Johnson Graph" cites a Lean formalization of Ma–Tang by M. Stokes (https://github.com/stokes/erdos835-palomar, registry entry PALOMAR-2026-11-01-000008). It also cites D. Paul, arXiv:2612.04145 (twisted Johnson graphs, unrelated).
   - Two arXiv ids that a search engine summary attributed to "Ma–Tang" and "Stokes" (2311.09001, 2612.04145) are wrong attributions. I checked both against the arXiv API.
   - I found no 2020–2026 paper that bounds χ(J(2k,k)) for k+1 prime beyond the Johnson bound.
8. **Source.** Status of S(4,5,21):
   - Still open. Kiermaier, Krčadinac and Wassermann, *Steiner 3-designs as extensions*, arXiv:2509.23483 (Sep 2025), §4 after Thm 4.2: S(3,4,20) is the smallest Steiner 3-design whose extension problem is open; many runs with extension groups |G| ≥ 10 found no S(4,5,21); and "very little evidence" of nonexistence.
   - Kolotoğlu–Magliveras (J. Combin. Des. 22, 2014): |Aut| ∈ {1,2,3,4,5,6,7,10}. I saw only the abstract, as the notes say.
   - S(4,5,15): Mendelsohn–Hung 1972. S(4,5,17): Östergård–Pottonen, http://pottonen.kapsi.fi/nonexistence.pdf.
9. **Source.** Large sets of SQS. Etzion–Zhou, arXiv:1912.04489, §1:
   - No nontrivial large set of SQS(n) has been constructed for any n.
   - They exist for all large admissible n by Keevash [their ref. 7].
   - LSTS(n) exists for all admissible n > 7 (Lu; Teirlinck; Ji).
   - Kramer–Mesner, JCTA 16 (1974) 273–285: at most 2 pairwise disjoint S(5,6,12), at most 5 S(3,4,10). This is from the abstract via the search snippet; I did not read the full paper.
10. **Source.** Keevash, *The existence of designs II*, arXiv:1802.05900, **Thm 1.2:**
    - Statement: for fixed q ≥ r ≥ 1 and n > n0(q,r), if λ | C(n−r, q−r) and C(q−i, r−i) | λ·C(n−i, r−i) for all i, then a large set of (n,q,r,λ)-designs exists.
    - Read from the PDF, p. 3.
11. **Source (not re-read).** Integral designs. Graver–Jurkat, JCTA 15 (1973) 75–90; R. M. Wilson, Utilitas Math. 4 (1973) 207–217. An integer-weighted t-design exists iff the divisibility conditions hold. This is cited by title only, via search results.

## 2. Mechanism behind every known nonexistence

**Proposition A (Proved).** Assume P(k), 1 ≤ j ≤ k, and let Y be a (k+j)-subset of [2k].
- **Claim.** For each color i, the family {Y∖A : A ⊂ Y, |A| = k, c(A) = i} is an S(j−1, j, k+j) on Y. These k+1 families partition the j-subsets of Y.
- **Proof.** Each (k+1)-subset W ⊂ Y sees every color exactly once among its k-subsets. Complementing inside Y turns "A ⊂ W" into "Y∖W ⊂ Y∖A".
- **Consequences.**
  - So P(k) ⇒ LS(t, t+1, p+t) on every (p+t)-set, for t = 1..k−1.
  - By complement closure this is the derived large set at [2k]∖Y.
  - Deriving or restricting an LS(t,t+1,v) with v−t classes gives an LS(t−1,t,v−1) with the same number of classes. So **every structure reachable by deriving and restricting is an LS(t, t+1, p+t) with exactly p classes.**

How the known failures sit in this picture:
- **Odd k:** t = 1 needs a one-factorization of K_{k+2}, so k+2 is even (Proved).
- **Composite k+1 (Ma–Tang / Jørgensen):** at t = q−1 with q a prime divisor of k+1, the class size C(p+t, t)/p = C(k+q, q−1)/q is not an integer (Lucas).
- **k = 4:** t = 2 needs 5 pairwise disjoint Fano planes, but at most 2 exist (Cayley).
- **k = 6:** t = 3 needs 7 disjoint SQS(10), but at most 5 exist (Kramer–Mesner).
- **k = 10, 12:** t = 4, since S(4,5,15) and S(4,5,17) do not exist.
- **Computed (t2).** `python3 lit_t2_small_controls.py` rebuilds every Steiner system on the point set as the orbit of one system and computes the maximum number of pairwise disjoint ones:
  - STS(7): 30 systems, max 2 disjoint (needs 5).
  - SQS(8): 30 systems, max 2 (needs 5).
  - SQS(10): 2520 systems, max 5 (needs 7).
  - This agrees with Cayley and Kramer–Mesner.

So the failing level t is 1 (odd k), q−1 (composite), 2, 3, 4, 4. For k = 16:
- t = 2 is LSTS(19), which exists.
- t = 3 is LSQS(20), open.
- t = 4 is LS(4,5,21), open, and even one S(4,5,21) is open.

## 3. Why the arithmetic stops at prime k+1 (barriers)

**B1. No fake divisors (Proved).**
- An LS(t,t+1,v) with N = v−t classes is admissible iff (t+1−i) | C(v−i, t−i) for 0 ≤ i ≤ t. Then N·(class size) = C(v, t+1) holds automatically.
- With v = p+t and u = t+1−i, the condition reads u | C(p+u−1, u−1). This is Ma–Tang's Prop. 2.1 with t ↦ u.
- By Proposition A the class count p is the only arithmetic invariant of the reachable structures. Merging colors gives λ-fold designs, which are always admissible.
- So no structure built by deriving, restricting or merging has a divisibility condition beyond u | C(p+u−1, u−1).
- For prime p these all hold (Lemma 2.3). For composite p the first failure is at u = smallest prime factor. "Prime k+1" is exactly the admissible case, and no prime divisor q of k+1 below k+1 exists to feed Lucas.

**B2. Fixed-level barrier (Proved, given Keevash II Thm 1.2).**
- Fix t. Apply Thm 1.2 with q = t+1, r = t, λ = 1, n = p+t: by B1, the divisibility hypotheses hold for every prime p > t+1. So LS(t,t+1,p+t) exists for all primes p > P0(t).
- Hence **no argument that only uses the restriction of a coloring to (p+t)-sets with t bounded can exclude more than finitely many prime k+1.** The same holds for the derived large sets at (k−1−t)-sets.
- A general obstruction must use levels t → ∞ together. The known small failures (t ≤ 4) are of the excluded "bounded-t" kind, and only at small p.
- The single-design version also holds: S(t,t+1,v) exists for large admissible v (Keevash 2014).

**B3. No linear certificate over Z or Z/m (Proved, given Graver–Jurkat/Wilson).**
- By B1 (Lemma 2.3), integral (k−1)-(2k,k,1) designs D exist for prime k+1.
- Then (D, …, D, 𝟙 − kD) is an integer-valued large set: W(𝟙 − kD) = (k+1)𝟙 − k𝟙 = 𝟙.
- So for any modulus m there is no y with yᵀA ≡ 0 and yᵀb ≢ 0 (mod m) for the full 0/1 system Ax = b of P(k). In particular no mod-p or Lucas-type linear count on the unsymmetrized problem can work.
- An obstruction must use x ∈ {0,1} (nonnegativity, products, exhaustive search) or a symmetry assumption. This explains the repo's "all-ones vector is in the span" findings (notes §9) for the plain cyclic systems.
- The mod-p rank gives nothing either: rank_p W_{k−1,k}(2k) = C(2k,k−1) by Wilson's rank formula, since p ∤ (k−i) for 0 ≤ i ≤ k−1. So the mod-p kernel is just the reduction of E_k ∩ ℤ^V (Proved from that formula; formula cited, not re-read).

**B4. Spectral.**
- P(k) means equality in Hoffman's bound, so each 1_{C_i} − 𝟙/(k+1) ∈ E_k (Source: Kitamura's comment).
- Delsarte, Lovász and Schrijver-type relaxations cannot go below the fractional chromatic number, which is k+1 iff S(k−2,k−1,2k−1) exists (notes §9).
- The Schrijver/Agrell tables give nothing at (20,4,5) or (21,4,5) (item 1.5).

## 4. Tests of candidate obstructions (all negative)

**T1. Intersection numbers at every level, inside and across classes (Computed).**
- For an S(t,t+1,v) and a (t+1)-set B, the counts n_m = #{blocks B′ : |B∩B′| = m} are determined by Mendelsohn's equations together with n_{t+1} = ε.
- ε = 1 if B is a block. ε = 0 if B lies in another class of the large set; this case was not checked in the repo.
- Closed form: n_m = Σ_{s≥m} (−1)^{s−m} C(s,m) N_s, with N_s = C(t+1,s)·C(v−s,t−s)/(t+1−s) for s ≤ t and N_{t+1} = ε.
- In particular n_m(cross) = n_m(same) − (−1)^{t+1−m}·C(t+1, m).
- `python3 lit_t1_intersections.py` checks every level t = 1..k−1 (v = p+t), both ε. Results:
  - k = 4, 6, 10, 12, 16, 18, 22, 28, 30, 36, 40, 42, 46, 52, 58, 60: all nonnegative integers, 0 failures .
  - Controls with k+1 composite (k = 3, 5, 7, 8, 9, 11, 13, 14) fail at exactly Ma–Tang's t values.
  - The test does **not** detect k = 4, 6, 10, 12, so it is too weak.

**T2. Small-case mechanisms (Computed).** See Section 2.

**T3. Quotient integer programs for large sets (Computed).**
- Setup: fix a partition μ of the v points. The variables are the block counts n[i,x] per class i and profile x, with:
  - each class an S(t,t+1,v) on profiles;
  - classes partitioning all blocks;
  - complement closure at the top level.
- These are necessary conditions. Command: `OMP_NUM_THREADS=1 nice -n 19 python3 lit_t3_quotient_ip.py 4 10` (scipy HiGHS milp, 10 s per instance). Results:
  - Controls that do not exist:
    - LSTS(7): infeasible only for the all-singletons partition, i.e. the full problem. The partition (2,1,1,1,1,1) is already feasible.
    - LS(3,4,8) = P(4): only all-singletons.
    - LSQS(10) (k = 6): all 37 partitions with ≤ 7 parts are feasible.
    - LS(5,6,12) = P(6): all 33 partitions with ≤ 4 parts are feasible.
    - LS(4,5,15): all 53 partitions with ≤ 4 parts are feasible, although S(4,5,15) does not exist.
  - Targets at k = 16, partitions into ≤ 4 parts:
    - LSQS(20): all 107 shapes are feasible.
    - LS(4,5,21): 106 shapes are feasible and 13 undecided at 10 s, for example (9,5,4,3).
  - Conclusion: the quotient relaxation sees nothing until the partition is essentially discrete. That is the full exact-cover problem, out of reach at v = 20 (notes §7, §9).
- The repo's profile-count tests (notes §9, "Integrality of profile counts") are a special case and agree with this.

**T4.** Section 1.5.

## 5. Assessment

- **What is new relative to the repo:**
  - (i) Priority. Jørgensen (Feb 2025, DCC) already had the composite case (Prop. 4.5) and k = 10, 12 (Ex. 4.6, from the Zeger–Vardy–Agrell table). The README should cite it ahead of Dec 2025 – Nov 2026.
  - (ii) Proposition A and B1: every reachable substructure is an LS(t,t+1,p+t) with p classes, and Ma–Tang = admissibility of these.
  - (iii) B2, the Keevash barrier: bounded-t arguments can exclude only finitely many primes p.
  - (iv) B3: integral large sets exist, so there are no linear certificates modulo any m.
  - (v) The cross-class intersection numbers (T1) and the quotient-IP controls (T3) say nothing.
- **What is not new:** Ma–Tang's mechanism, complement closure, the derived-design reduction, the Kramer–Mesner and Cayley facts.
- **Speculation.**
  - The only routes left that are not ruled out by B1–B3 are those using 0/1 structure at growing t: exhaustive search at a fixed small k, or a non-linear invariant such as a sign or determinant of the Latin squares L_T (notes §9 tried signs).
  - Another route is a proof that A(21,4,5) ≤ 1196.
  - I do not see a mod-p argument for prime k+1, and B3 shows that none can be linear.
- **Confidence:**
  - High in the literature facts I read in full (Ma–Tang, Jørgensen, Keevash Thm 1.2, the forum, the PR, Kiermaier et al.).
  - Medium in those known only from abstracts or snippets (Kramer–Mesner, Kolotoğlu–Magliveras, Graver–Jurkat/Wilson, Wilson's rank formula).
  - High in B1–B3 as stated. B2 depends on n0(q,r) being finite, which is not explicit.
