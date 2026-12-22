# Local verification on 22 December 2026

The [checksum manifest](../../SHA256SUMS) identifies the files in this repository. The logs below record the checks on the [original snapshot](https://github.com/kchromatic/pctsp-three-halves-lean/tree/b993c5f19319a70652bed4b4059c342c53382061) before the paper was retitled. Of the 568 Lean files, 565 are byte-for-byte identical to the tested sources. Only the documentation headings changed in `Challenge.lean`, `Solution.lean` and `PCTSP/PaperV13.lean`. All definitions, theorem statements, proofs, build files, dependency pins and comparison settings are unchanged.

## Scope

All 563 implementation modules were rebuilt with Lean 4.37.0 from an empty project build directory. External dependencies were available in local directories with the pinned revisions. A Mathlib cache was used. Lake's `--packages` option redirected dependencies to these directories without changing the project manifest. After the clean build, a proof of injectivity for the integer encoding was rewritten by cases in both statement modules. Both were rebuilt. The [build log](../build.log) records that final build, including the replayed diagnostics for unchanged modules. The three intentional placeholder warnings belong to the separate Challenge.

The [source checks](sources.log) cover the project metadata, classification, source headers, imported modules, archive revisions and the public WTAP files. Cslib supplies the deterministic machine model and polynomial bounds. The Challenge uses no CslibFrontier or PCTSP import. Cslib is a qualified dependency under Palomar's [submission policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md).

## Verification of the Lean project

The root [verification script](../../verify.sh) builds the implementation and both comparison modules and runs five linear-solver examples. The [audit](../audit.log) found 17,603 safe logical declarations including 11,146 theorems. Only `propext`, `Classical.choice` and `Quot.sound` occurred as axioms. The [kernel replay](../replay.log) covered all 17,603 distinct declarations, with 17,731 entries checked when counting repeated module-local proofs. When Lean generates the same equation in different modules, the replay script checks the statement and rechecks the extra proof under a fresh name. For the equation `finProdFinEquiv.eq_1`, already present in an external dependency, it also checks that both proof terms agree. All 111 generated runtime recursion helpers have logical counterparts in the replay set. The audit and replay include the proof in Solution and exclude the independent Challenge.

## Comparison of the three vertex guarantees

The local preflight used the configuration and checker parsers from [PalomarSubmission](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61). A fresh copy of the Challenge was compiled under a distinct module name with no access to the project or CslibFrontier. The original Challenge and the fresh copy had the same bytes. The two sides were exported separately with `leanexport` using the protected target list.

The [Comparator report](comparator.json) records the statement, axiom and default Lean kernel judgments. The build and export stages listed as skipped in that report had already run separately. [Con-Ron](con-ron.json) in verified mode and [NanoDa](nanoda.json) read the same Solution export. Its digest was checked after each run. The [local log](local.log) includes the export sizes and hashes and the checker exit statuses. The generated Challenge module name is fresh on each run, so its export hash can vary.

This was a local check on trusted project files. Lake's bubblewrap sandbox was disabled for the two local exports. Palomar runs its own isolated checks and review. This record makes no claim of registration.
