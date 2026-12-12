# Erdős #835: exclusion of the second trade volume for a fixed 17-cycle

**Result.** Two distinct translation-transversal S(15,16,32) systems for the same order-17 action differ by at least **57,344 blocks per side** (symmetric difference at least 114,688). This result is computer-assisted and independent of binary rank. It applies to base colors in the order-17 case of Erdős #835; it does not decide whether any such system exists.

## Logical chain

1. A difference of systems is a Steiner 15-trade. Each of its two sides uses the same translation orbits, without repetition. The old minimum volume 32,768 is ruled out by the centered-power-sum proof in cyclic_trade_addendum.md. The same proof works for all primes p≥5 in the two formats explained there.
2. The known gaps in the Steiner trade spectrum exclude volumes between 32,768 and 49,152, and those between 49,152 and 57,344. See Theorem 3.2 with t=15 and i=0,1 in [Asgari and Soltankhah, 0806.1390](https://arxiv.org/pdf/0806.1390).
3. The classification in cyclic_trade_addendum.md, using the low-weight Reed–Muller classification in [Ghorbani et al., 1810.02296](https://arxiv.org/pdf/1810.02296), reduces a volume-49,152 trade on 32 points to 12 paired switches and two groups of four core points. Each core block takes an edge in each group. Both groups have three parallel classes of edges; one class correspondence is omitted and the off-diagonal 6-cycle determines the signs. Every choice of outside pairs flips the sign according to its parity.
4. A core group with at least two fixed points is eliminated by the elementary slices in the first part of cyclic_trade_core_fixed_points.md. If a fixed edge in one group is prescribed, the other contributes a finite 4-cycle, two opposite choices, or one fixed edge; the centered power sum or midpoint argument applies. This leaves (0,0), (0,1), (1,0), (1,1) fixed-point profiles for the two core groups, the middle two being equivalent after interchange of groups. The same note gives an analytic proof against (1,1); we also checked it computationally.
5. The standalone C++ enumeration below checks all the remaining profiles. There are no survivors. This excludes the second volume and proves the claimed bound.

## Reproduction without moment pruning

Compile with:
```sh
g++ -O3 -std=c++17 scripts/core_orbit_exhaustion.cpp -o core_orbit_exhaustion
./core_orbit_exhaustion 0 0
./core_orbit_exhaustion 0 1
./core_orbit_exhaustion 1 1
```
Each command prints the number checked by size of the exterior finite matching and the survivors after the first/all slices.

For each profile, the program puts the first group's finite points in affine normal form, tries every disjoint second finite set, and tries all six ways to match their edge classes. Relabeling the fixed points is free because translations fix each of them. It then enumerates every partial matching of the remaining finite points. Paired finite points are the exterior finite switches, and unmatched finite points are the finite ends of mixed switches. The number of fixed–fixed pairs is determined by the remaining fixed-point count; their actual labels and selections have no effect on the translation-orbit test in a slice.

Every subset of the core fixed points and of the mixed finite endpoints is checked. That subset specifies a slice in which all other fixed choices can be held constant. The only remaining variation is the product of the finite paired switches and the compatible core edges. The code uses the least 17-bit cyclic shift of the finite mask as its orbit identifier. In a slice the fixed subset is shared, so the translation orbit agrees if and only if these finite orbit identifiers agree. Duplicate identifiers on either signed side, or unequal identifiers between sides, reject the assignment. Allowing overcounted affine representatives does not remove potential trades.

| Core profile | Coupled cores | Exterior matchings across cores | First-slice survivors | All-slice survivors |
| --- | ---: | ---: | ---: | ---: |
| (0,0) | 47,190 | 123,637,800 | 0 | 0 |
| (0,1) | 18,876 | 179,246,496 | 24 | 0 |
| (1,1) | 6,552 | 233,880,192 | 113 | 0 |
| Total | | 536,764,488 | 137 | 0 |

The 137 first-slice cases give a useful control: omitting the checks on subsequent fixed subsets would fail to reject every assignment. The pruned Astra implementation and a separate pruned implementation in this package also agree on all all-finite-core counts; the unpruned program does not need their moment conditions. The no-pruning enumeration for (0,1) and (1,1) also does not rely on the higher-moment formulas. Code and raw output are included, but compiled binaries are not.
