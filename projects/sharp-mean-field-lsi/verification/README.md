# Verification records

[Release history](RELEASE.md) · [Scope and qualifications](RELEASE.md#current-scope-and-qualifications) · [Build instructions](RELEASE.md#toolchain-and-package-layout)

## Comparator checks for the manuscript

Both runs used Lean 4.35.0-rc3 and the same Mathlib revision. In each run, Comparator matched the selected statements in the Challenge with the proofs in the Solution. Lean's default kernel, NanoDa, and Con-Ron accepted both solutions.

| Date | Source | Evidence |
| --- | --- | --- |
| 22 December 2026 | [Standalone package prepared for Palomar at `98d942a`](https://github.com/matthewrosenzweigwork-max/DGR-Collab-Public/tree/98d942af3b7eef8f88699f5e47e9053067b84aea) | [47 statements, tool versions, export hashes, and kernel results](palomar-lsi/verification-receipt.json) |
| 19 December 2026 | [Original package](../lean/comparator/) | [38 statements and three negative controls](../lean/comparator/verification-receipt.json) |

The standalone run reused compiled modules and generated fresh exports. All 1,014 Lean files and four configuration files matched the pinned commit. The [export record](palomar-lsi/support-export-scan.json) reports which of 16 supporting theorems occur by name in that export. Lean also [replayed the declarations in all 12 modules containing those theorems](palomar-lsi/support-replay.json), using each module's compiled imports.

The [statement index](palomar-lsi/statement-comparison.json) gives the names, files, and line numbers in both revisions. The [manuscript comparison](../CORRESPONDENCE.md) explains the mathematical scope and differences in the proofs. These records describe local proof checks. Palomar registration and editorial review are separate.

## Current source refresh

Source pin: `40f266f117e2ac74b447f5fa7372ba2d0355b327`. Current cloud combined gate: **PASS**. See [the dated current release record](release-verification-20261030.md); do not use the historical receipts below as certification of the refreshed entire tree. The new gate selects `DGPS` plus explicit T05/T06 imports and inspects 35 public declarations; this is an inventory, not a count of 35 independent campaign obligations.

The manifest binds all distributed source bytes, including six auxiliary modules outside the current root gate. Distribution does not imply verification of those optional modules. The root Lake build does not recursively compile every tracked source. See the [release history and qualifications](RELEASE.md) and [build instructions](RELEASE.md#toolchain-and-package-layout).

## Prior repair-campaign acceptance and later integration

- [T01 final-root acceptance](https://github.com/matthewrosenzweigwork-max/DGPS-LSI-/blob/40f266f117e2ac74b447f5fa7372ba2d0355b327/Campaign/repair/20261028/checks/T01_FINAL_ROOT_ACCEPTANCE.json), 29 October: seven public declarations, 139 freshly affected modules, 1,098 independently matched source hashes and 143 checked receipt/log hashes. Status is **internally accepted; applied-pending-review by author**. It expressly excludes a cold/global rebuild, Comparator, Nanoda, independent-kernel verification and author acceptance.
- [Quartic T13 final-root acceptance](https://github.com/matthewrosenzweigwork-max/DGPS-LSI-/blob/40f266f117e2ac74b447f5fa7372ba2d0355b327/Campaign/repair/20261028/checks/T13_FINAL_ROOT_ACCEPTANCE.json): the quartic headline plus 19 protected public declarations (seven T01, six T14, two T02, four T10). Its inherited-cache and historical-receipt qualifications remain part of the evidence; no retroactive unchanged-source guarantee is inferred. The optional stronger FIN074 exponential-shell statement is not required for the accepted headline powers.
- The T13 record's then-open T08/T11 status is historical, not a current deficit list. The later [T08/T11 public library probe](https://github.com/matthewrosenzweigwork-max/DGPS-LSI-/blob/40f266f117e2ac74b447f5fa7372ba2d0355b327/Campaign/repair/20261030/T11/T01FinalLibraryProbe.lean) provides the current selected-name interface; the [current combined receipt](release-20261030/receipts/combined-release-current-v2.json) and [axiom results](release-20261030/PUBLIC_AXIOM_RESULTS.json) now check those selected exports together with the earlier protected exports. Probe source alone is not treated as proof of a successful run.
- [T05/T06 integration scope](https://github.com/matthewrosenzweigwork-max/DGPS-LSI-/blob/40f266f117e2ac74b447f5fa7372ba2d0355b327/Campaign/repair/20261030/t06-cloud-evidence/INTEGRATION_SCOPE.md) explicitly distinguishes the accepted affected-root check from the historic full root and requires separate module imports. The current combined cloud gate is intended to close that integration boundary; its result is **PASS**, with all 35 selected type outputs present and only the three allowed axioms.

These records establish their exact recorded checks, not acceptance of every original manuscript specification. Preserve author-review qualifications and the difference between reused bound artifacts and fresh compilation.

## Preserved historical records

The four JSON receipts are unmodified upstream records from commit `9285e3b551e9b6377021e75d0d11c56e4b87feb5`. Their count fields include definition anchors and must not be reported as independent mathematical theorem counts.

- `receipt-sym-main-2.json`: original symmetric layer.
- `receipt-symx-main-1.json`: post-freeze symmetric results.
- `receipt-fl-main-1.json`: unrestricted/labeled development.
- `receipt-prop82-main-2.json`: non-vacuity.
- [Campaign certificate](campaign-certificate.md): later actual-declaration validity and checked singular extension; the original expanded T01–T14 manuscript campaign is expressly not certified. Its evidence links point to pinned upstream records.

The Section 9 receipt records accepted run `sec9-main-1` (9 October 2026): 14 targets and 84 definition anchors, with successful challenge and solution builds, Comparator acceptance under the three permitted axioms, strict Nanoda and official kernel acceptance. The fourteenth target, `harmonic_one_site_regularity`, was referenced to the author-approved `Audit/FLX/laneE/BRIEF_OneSite.md`, not to a hash-frozen statement file. Definition fidelity rests on the recorded review and author sign-off, not on Comparator consistency alone. The original receipt is at upstream `Audit/FLX/laneE/SEC9_REPLAY_RECEIPT.md`; this paragraph is a public summary rather than a new certificate.

The source-manifest, when generated during packaging, records exact Git blob identities and SHA256 hashes of distributed files. Static import-closure and byte-identity checks are packaging checks, not a new Lean build or independent proof replay. Large exports, caches, historical worktrees and private operational paths are deliberately not distributed.

## Historical 29 October clean build

At the earlier source snapshot, all three recorded release build targets passed, including the separately imported singular extension. This does not certify the later source changes. See [the clean-build record](clean-build-20261029.md), which records the omitted-target correction and the unchanged-source check.

## Singular entrypoint boundary

The 941-module source closure of `DGPS.SingularCounterexample.Main` is unchanged from the historical verified release; the explicit historical build recorded exit 0 on 29 October 2026 at 20:22:46 UTC. Its acceptance is preserved on that evidence, not a fresh cloud singular-entrypoint replay. The combined current gate does not import the separate singular entrypoint. Final publication should include the source-closure comparison evidence with the new release record.

## Final cloud evidence and package integrity

The [dated release record](release-verification-20261030.md) summarizes the two fresh checks, the 2,064-module source/object-bound dependency namespace, and the successful 2,393-file package integrity check. [Per-declaration axiom results](release-20261030/PUBLIC_AXIOM_RESULTS.json), [source/object provenance](release-20261030/SOURCE_OBJECT_PROVENANCE.json), [sidecar bindings](release-20261030/SIDECAR_LINK_BINDINGS.json), [singular preservation](release-20261030/SINGULAR_PRESERVATION_BINDING.json) and the [actual-byte hash manifest](release-20261030/HASH_MANIFEST.json) are bundled. The original failed infrastructure attempts and successful retries are retained without editing their receipts/logs.

The [DGPS evidence commit](https://github.com/matthewrosenzweigwork-max/DGPS-LSI-/commit/915524b3d5ba1c89e29b7cba1af09848855a20f6) publishes the corresponding evidence; the code pin remains `40f266f117e2ac74b447f5fa7372ba2d0355b327`. No new global independent proof audit, author approval or manuscript certification is claimed.
