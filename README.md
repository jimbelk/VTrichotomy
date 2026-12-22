# VTrichotomy

Lean code formalizing a subgroup trichotomy for Thompson's group V and several consequences.

**Trichotomy theorem.** Every finitely generated subgroup of V is either virtually free, contains a subgroup isomorphic to ℤ², or contains a subgroup isomorphic to the restricted wreath product Cₚ ≀ ℤ for some prime p, where Cₚ is the cyclic group of order p.

The formalization also establishes:

- Six equivalent characterizations of virtual freeness for finitely generated subgroups of V, including word-hyperbolicity.
- The dichotomy that a finitely generated torsion-free subgroup of V is free or contains a copy of ℤ².
- Nonembedding of closed hyperbolic surface groups, expressed using their standard group presentations.
- A decision procedure for virtual freeness and word-hyperbolicity, given generators of a subgroup of V as finite binary prefix tables. On positive inputs the procedure provides additional witnesses, including a free basis of a finite-index subgroup and a context-free grammar for the word problem.

The Lean formalization was developed using ChatGPT.

## Distributions

The code uses Lean's Mathlib, as well as [TauCeti](https://github.com/TauCetiProject/TauCeti), Google's [PaperLib](https://github.com/google-deepmind/formal-papers), [Cslib](https://github.com/leanprover/cslib), and [Cslib Frontier](https://github.com/cslib-community/cslib-frontier). We provide two versions:

1. [Google-dependent](Google-dependent/): Lake fetches Google's FormalPapers repository and its dependencies.
2. [Standalone](Standalone/): requires only Mathlib as a direct dependency and incorporates the relevant portions of the other libraries.

Both distributions use Lean 4.36.0. To explore the main theorems, import `TrichotomyCertificate`. Each distribution's README lists the principal Lean declarations and verification instructions.

## Verification

The original formalization was compiled and checked using Lean 4.36.0. Its Windows certificate audit covered 159 declarations, including the main theorems, with no dependencies on axioms other than the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`. A separate historical macOS certification included kernel replay of 95 proof modules.

The two distributions contain the certified sources and have passed static dependency and source-integrity checks. The newly assembled Lake projects have not yet been built from a clean checkout. Their direct dependencies are pinned; further dependency revisions are recorded in each distribution's `dependencies.json`.

See the [release report](Release-Report.md) and [historical verification evidence](Historical-evidence/) for details and limitations.

## License

Both versions are released under the [Apache License 2.0](LICENSE). See the third-party notices in the [Google-dependent](Google-dependent/THIRD_PARTY_NOTICES.md) and [Standalone](Standalone/THIRD_PARTY_NOTICES.md) distributions for upstream attribution and licensing information.
