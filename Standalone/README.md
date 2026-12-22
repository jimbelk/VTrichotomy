# A subgroup trichotomy for Thompson’s group V

This Standalone edition contains the complete Lean certificate, including the surface group result and decision procedure. Mathlib is the sole direct dependency. PaperLib, TauCeti, Cslib and CslibFrontier sources used here are bundled. The shared Thompson modules are included. Use Lean 4.36.0.

The original formalization was compiled and checked in its certification environment. This distribution was assembled from those sources and checked statically. A clean build of this distribution has not been run.

## Results

Import `TrichotomyCertificate` to access the principal results.

| Result | Lean declaration |
|---|---|
| A finitely generated subgroup of V is virtually free or contains a copy of ℤ² or a prime-lamp restricted wreath product with ℤ | `Trichotomy.subgroup_trichotomy`, `TrichotomyAudit.rawTrichotomy` |
| Binary prefix action and lamp multiplication | `TrichotomyAudit.exactV`, `TrichotomyAudit.actionExact`, `TrichotomyAudit.shiftLaw` |
| Six equivalent conditions including hyperbolicity | `Trichotomy.characterizations_of_virtual_freeness`, `OtherAudit.six`, `OtherAudit.thinExact` |
| Torsion-free consequences | `OtherAudit.tfThin`, `OtherAudit.dichotomy` |
| Closed hyperbolic surface groups do not embed | `OtherAudit.orientNoInjection`, `OtherAudit.plusNoInjection`, `OtherAudit.crosscapNoInjection` |
| For finitely generated ℤ²-free groups, a finite joint germ kernel on a closed invariant set gives a singleton witness there | `Trichotomy.finite_tuple_criterion`, `OtherAudit.tuple` |
| Neutral regions and simultaneous dynamics | `Trichotomy.uniform_neutral_region_of_tables`, `Trichotomy.exists_pure_neutralFree` |
| Finite ambient germ kernel implies virtual freeness | `OtherAudit.ambientCriterion` |
| Decision on finite prefix tables | `OtherAudit.rawDecides`, `OtherAudit.decision`, `Trichotomy.Algorithm.solve_correct` |
| Positive witnesses and word problem | `OtherAudit.output`, `OtherAudit.grammarExact` |

Germs use neighbourhoods in the entire Cantor space. The surface statements use standard presentations for orientable genus ≥ 2 and nonorientable genus ≥ 3. Identification with fundamental groups of topologically constructed surfaces is external.

For valid inputs the solver terminates and decides virtual freeness and word-hyperbolicity. Positive output includes a free basis for a finite-index subgroup, representatives covering the left cosets, an eventually periodic ray, its complete identity-germ kernel and a context-free grammar for the word problem. No practical runtime bound is claimed.

## Future verification

Use a clean checkout with Git, elan and no inherited LEAN_PATH. Choose a short path on Windows. From the root run

```sh
lake update
lake exe cache get
lake build
lake env lean AuditCertificate.lean
lake build Verification
```

Compare the generated manifest against the relevant pins in dependencies.json before accepting a build. No matching root manifest was available. The default target builds the proof. The audit prints statements and 159 axiom reports. Check for only the standard Lean axioms (propext, Classical.choice and Quot.sound). Verification also builds AuditStress and the four M10 test modules. These commands do not repeat the historical kernel replay.

## Module lists

Each list has one module per line. Modules.txt gives the full 1,388-module selection in dependency order, including verification targets and any modules provided by FormalPapers. Bundled.txt lists just the sources in this checkout. Boundary.txt lists direct imports from Lean, Mathlib and Batteries, stopping at that boundary. Inventory.json gives the import edges and distinguishes proof, audit and supplementary modules.

## Sources

| Origin | Modules | Source bytes |
|---|---:|---:|
| Trichotomy | 91 | 609,987 |
| Thompson | 10 | 141,962 |
| FormalPapers | 215 | 10,377,430 |
| TauCeti | 1056 | 13,773,080 |
| cslib | 4 | 3,363 |
| cslib-frontier | 12 | 112,003 |

See Inventory.json for bundled and external status, SHA256SUMS for file integrity and THIRD_PARTY_NOTICES.md for attribution. Original software is released under the Apache License 2.0 (Apache-2.0). Upstream software retains its own terms.
