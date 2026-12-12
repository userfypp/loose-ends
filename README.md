# loose-ends

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24733863.svg)](https://doi.org/10.5281/zenodo.24733863)
[![CI](https://github.com/userfypp/loose-ends/actions/workflows/ci.yml/badge.svg)](https://github.com/userfypp/loose-ends/actions/workflows/ci.yml)

Proofs, counterexamples and partial results on open problems, checked in Lean 4 with Mathlib where possible.

## Results

| | Problem&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp; | Result&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp; | Files |
|:-:|---|---|:-:|
| ✅ | [Rivera's kth-roots conjecture](problems/rivera_kth_roots) | True for every k. Also proved independently by A. Curtis | [📄](problems/rivera_kth_roots/paper.pdf)&nbsp;[🔷](problems/rivera_kth_roots/lean)&nbsp;[🧪](problems/rivera_kth_roots/scripts) |
| ✅ | [Double occurrence words of index two](problems/dow_recurrence_index) | True: the count of index-2 words is 7n³/3 − 6n² − 7n/3 + 10. Also a formula for index 3 | [📄](problems/dow_recurrence_index/paper.pdf)&nbsp;[🔷](problems/dow_recurrence_index/lean)&nbsp;[🧪](problems/dow_recurrence_index/scripts) |
| ❌ | [TxGraffiti Conjecture 3](problems/txgraffiti_0003) | False in every degree divisible by 3 | [🔷](problems/txgraffiti_0003/lean)&nbsp;[🧪](problems/txgraffiti_0003/scripts) |
| 📝 | [Erdős #176](problems/erdos_0176) | Partial: N(k, c√k) = O(k²) for fixed c < 1, so p² − p + 2 ≤ N(p, 2) ≤ 2p² + 2p − 4 for odd primes p (previously O(k³)) | [📄](problems/erdos_0176/paper.pdf)&nbsp;[🧪](problems/erdos_0176/scripts) |
| 🧩 | [Erdős #727](problems/erdos_0727) | The cases k = 2 and k = 3 | [📄](problems/erdos_0727/paper.pdf)&nbsp;[🔷](problems/erdos_0727/lean)&nbsp;[🧪](problems/erdos_0727/scripts) |
| 🧩 | [Erdős #835](problems/erdos_0835) | k = 10, 12 excluded. At the least solution, at most k² point symmetries (paper) | [📄](problems/erdos_0835/paper.pdf)&nbsp;[Symmetries](problems/erdos_0835/symmetries.pdf)&nbsp;[🔷](problems/erdos_0835/lean) |
| 🚧 | [Shankar's lattice-path Conjecture 4.1](problems/shankar_eventown_paths) | Proof sketch: the extremal even-intersecting families are exactly the C_n families F_M. Claimed earlier by D. Bhattacharjee (Zenodo, Oct 2026) | [🧪](problems/shankar_eventown_paths/scripts) |

| Icon | Meaning |
|:-:|---|
| ✅ | **Proved**: the statement is true, and the proof is checked in Lean |
| 📝 | **Proved on paper**: a written proof with computer checks, not yet in Lean |
| ❌ | **Disproved**: a counterexample, checked in Lean |
| 🧩 | **Partial**: a checked result that does not settle the whole problem |
| 🚧 | **Work in progress**: a proof sketch or unfinished write-up, recorded in its current state |
| 📄 | Paper |
| 🔷 | Lean proof |
| 🧪 | Computations: searches and numerical checks |

Each problem folder has a README with the statement, the result, what was known before and what each file contains.

Done with the help of Claude (Anthropic). The theorems in [`.github/axioms.lean`](.github/axioms.lean) use only Lean's standard axioms. Corrections are welcome in the [issues](https://github.com/userfypp/loose-ends/issues).

## Structure

```
problems/               one folder per problem
└── <problem>/
    ├── README.md       statement, result, prior work, file guide
    ├── paper.tex       write-up, built into paper.pdf
    ├── lean/           formal proof
    └── scripts/        searches and numerical checks
palomar/                entries for the Palomar registry of Lean-verified results
.github/
├── axioms.lean         the main theorems, whose axioms CI checks
├── dependabot.yml      keeps the pinned CI actions up to date
└── workflows/ci.yml    builds the Lean files that changed, and their dependents
lakefile.toml           Lean project, with Mathlib as dependency
CITATION.cff            how to cite this repository
AGENTS.md               working rules for contributors and AI agents
```

## Build

You need [elan](https://github.com/leanprover/elan).

```bash
lake exe cache get                  # prebuilt Mathlib, once
lake build                          # check every proof
lake env lean .github/axioms.lean   # list the axioms of each main theorem
```

Papers build with `pdflatex paper.tex`. Scripts are single files: `cc -O2 -o search search.c` or `python3 search.py`.

CI rebuilds only the Lean files that changed and the files that import them, and skips Lean entirely when a pull request touches no Lean file. Once a week it checks everything from scratch.

## License

[Apache-2.0](LICENSE), the license of Mathlib and of formal-conjectures, whose statements some files copy verbatim.
