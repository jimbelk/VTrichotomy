# Trichotomy release report · 22 December 2026

The two distributions contain the same certified formalization with different arrangements for upstream dependencies. Both source trees have passed static checks. Neither newly assembled Lake configuration has been built from a clean checkout.

## Source selection

| Distribution | Direct Lake dependency | Bundled Lean modules |
|---|---|---:|
| Standalone | Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 | 1,388 |
| Google-dependent | FormalPapers at 4573418837ba257bb7b870b5536c64527b803642 | 101 |

Both use Lean 4.36.0. Each contains identical copies of 91 trichotomy files and 10 shared Thompson files (751,949 bytes). Of these, 95 are in the proof closure, one is the certificate audit and five are supplementary. Standalone adds 215 PaperLib, 1,056 TauCeti, 4 Cslib and 12 CslibFrontier modules (24,265,876 bytes). Google-dependent obtains these through Lake.

Modules.txt lists all 1,388 modules in dependency order. Bundled.txt lists the local subset. Boundary.txt records 1,232 Mathlib, six Lean and one Batteries imports, without expanding their internal dependencies. Inventory.json records the import graph, provenance and digests. Each distribution README lists the principal Lean declarations and gives verification commands.

## Completeness of the import closure

Two imports break after the import keyword, in DavisQuotientComplex and DavisVcd.DimensionShift. Omitting both edges removes exactly these six modules from the closure. All six appear in both full lists and in Standalone as source files.

- PaperLib.RepresentationTheory.Homological.RelativeProjectivity.Basic
- PaperLib.RepresentationTheory.Homological.RelativeProjectivity.CohomologicalDimension
- PaperLib.RepresentationTheory.Induction.RelativeProjectivity
- TauCeti.Data.ENat.LeastBound
- TauCeti.RepresentationTheory.Homological.GroupCohomology.DimensionShift
- TauCeti.RepresentationTheory.Induction.Basic

A second whitespace-token scan agreed with the import graph in both trees. The 101 local module names match the original Windows build inventory. The remaining 1,287 match the complete set of dependency object names from that build, including 13 without individual build logs. This explains the difference from the final 1,375 build jobs.

## Evidence and limits

The SHA-256 of the original certification manifest (CERTIFICATE_SHA256.txt) is bc3d90b11f9cb2cd7206c0d54c0544404046d54e464c71b1f2b611e826811550. All 101 selected project and shared files match their entries byte for byte, including M10LoopRules. The original 166-entry manifest also covers material outside the distributions. The 1,287 third-party files match their pinned Git blobs after CRLF normalization. The distributions preserve the checkout bytes. Upstream revision checks are separate from certificate hashes.

The historical Mac certificate reports successful replay of 95 modules (2,263 entries, 10 unsafe or partial), 86 comparisons and 11 external library checks. The active Windows audit reports 159 declarations with only Classical.choice, Quot.sound and propext, four warnings in M9SurfaceCycles, and matching algorithm tests. The Windows library run stopped on a Mathlib file read after nine successes. Separate retries passed the last two checks. [Historical-evidence](Historical-evidence/) contains selected extracts and logs; it does not reproduce the entire original certification record.

Both configurations and inventories parse. The dependency scan found no unresolved imports, duplicate providers, case errors, private path requirements or extra runtime assets. No proof placeholders or new axioms surfaced in the selected sources. Upstream partial helpers and elaborators remain intact. All distributed files were checked against SHA256SUMS, which excludes itself. No compiled artifacts or automatic builds are included. Static checks cannot establish that Lake resolves and elaborates the new trees.

## Reproducibility

The original formalization was compiled and checked. The release distributions preserve the certified Lean sources, but a compatible root `lake-manifest.json` was not available for either newly assembled Lake project. The direct dependencies are fixed in the Lake configurations, and the tested revisions of the external packages are recorded in `dependencies.json`.

To verify either distribution independently, follow its README, generate the Lake manifest in a clean checkout, compare it with the recorded dependency pins, and run the documented build and audits. A complete clean build may take considerable time.

- [Standalone instructions](Standalone/README.md)
- [Google-dependent instructions](Google-dependent/README.md)

## Licensing

The original formalization and shared code are released under the Apache License 2.0 (Apache-2.0), with contributor agreement confirmed on 22 December 2026. Both distributions include the full license text, separate upstream licenses and attribution.
