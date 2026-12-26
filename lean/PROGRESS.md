# Lean verification record · v2.0.0

**Trees of diameter seven are determined by their chromatic symmetric functions**  
Shuhao Yan · Nankai University, Tianjin, China · December 26, 2026  
[ORCID 0009-0002-6707-6889](https://orcid.org/0009-0002-6707-6889) · [Source repository](https://github.com/top-ace/stanley-tree-diameter7)

## Completed statement

[Reconstruction](D7/Reconstruction.lean) proves `D7.diameter_seven`.
The vertices of the two finite simple graphs may belong to different types.
Only the first tree has a prescribed diameter. The hypothesis
`D7.Trunk.OrdinaryCSFEq` compares the two integer polynomials summing the
monomials of all proper colourings for each finite palette. Neither an
allocation nor a branch multiset is part of that hypothesis.

[Verify.lean](Verify.lean) checks the target and an equivalent statement
with the sums over proper colourings expanded. [The examples](README.md)
also recover the unoriented branch pool directly from the graphs before
invoking the isomorphism theorem.

## Coverage

| Measure | Verified result |
| --- | ---: |
| Lean version | 4.36.0 |
| Modules under `D7/` | 746 |
| Named lemmas | 4,949 |
| Named theorems | 830 |
| Total named results | 5,779 |
| Lean source lines in the proof modules | 70,489 |
| Modules replayed by `leanchecker` | 746/746 |
| Declaration records matched by the direct and Lake builds | 13,197/13,197 |
| Distinct local constant names | 13,182 |
| Main module import closure, including itself | 729 |
| Modules reached by following the theorem's local references | 709 |
| Local constants reached, including definitions and auxiliaries | 10,690 |
| Named results reached | 5,312 |
| Uses of `sorry`, `admit` or `native_decide` in proofs | 0 |

The counts exclude the import-only [umbrella](D7.lean) and external checks.
The new library retains the 74 proof modules of v1 unchanged. It adds 672
modules and 5,237 named results. The only axioms used by the library and by
the main theorem are `propext`, `Classical.choice` and `Quot.sound`.

## How the cases close

[Comparison](D7/Comparison.lean) obtains the common cut table and the
four depth conditions from the graph hypotheses. [StateRecognize](D7/StateRecognize.lean)
recognizes the two centre statuses up to reversal. A zero centre has no
original leaf neighbour.

| Matching number | First tree | Entry points |
| --- | --- | --- |
| 0 | Two positive centres | [StatePositiveRecover](D7/StatePositiveRecover.lean), including [StateSolo](D7/StateSolo.lean) for a single positive child and [QuietComplete](D7/QuietComplete.lean) for distinct centre labels with no positive children. |
| 0 | One zero centre, no zero edge | [ZeroPrivatePrepared](D7/ZeroPrivatePrepared.lean) and [SinglePrepared](D7/SinglePrepared.lean). |
| 1 | One zero centre, at least one zero edge | [RowRecStarPrepared](D7/RowRecStarPrepared.lean) and [OneComplete](D7/OneComplete.lean). |
| 1 | Two zero centres | [ZeroPairRecover](D7/ZeroPairRecover.lean) covers a single edge and a larger star. |
| 2 | Pure or mixed double star | [DoubleComplete](D7/DoubleComplete.lean), [RowRecPure](D7/RowRecPure.lean), [ZeroSoloRecover](D7/ZeroSoloRecover.lean) and [RowRecMixed](D7/RowRecMixed.lean). |

From these cases `D7.recover_children` determines the pooled nonterminal
children. `D7.recover_branches` restores the full unoriented multiset.
`Trunk.lift` uses the child criterion and edge allocation to complete
the graph proof. [REFINEMENTS.md](REFINEMENTS.md) explains the alternative
formal arguments and the coincident index in Section 7.

## Evidence and counting conventions

* The [full replay record](logs/full-replay.log) contains the compiler version,
  graph statement, axiom summary and all 746 module names in replay order.
  Each module was checked in its imported environment, with four Lean threads
  and a single kernel checker running at a time. The pinned dependencies
  were reused. The build and check input digest stayed fixed at
  `fd05f6dca07cb50fa14caa557517f0570d46bc17fff8bd6f8dbb02802b605c80`.
* The [individual axiom reports](logs/axioms.log) were read from the compiled
  library using `#print axioms` for each of the 5,779 named results.
  [Statement checks](logs/graph-exact.log) give the type of the main
  theorem and the definitions of the ordinary invariant.
* The [build comparison](logs/compare-builds.log) compares Lean
  `ConstantInfo` by name in each pair of modules. One early direct-build
  cache entry for `D7.RowRec.trim_sub` expanded a semiring instance
  differently. Recompiling that module from unchanged source, checking its
  21 named results and replaying it resolved the discrepancy. The final
  comparison agrees on every record. Across the modules, [15 repeated entries](logs/generated-overlap.txt)
  come from automatically generated auxiliary theorems with matching types.
* The [module index](logs/proof-modules.tsv) distinguishes actual references,
  modules imported for context, and the 17 additional modules retained via
  [ReadMoment](D7/ReadMoment.lean) and [SelectionWeight](D7/SelectionWeight.lean).
  [The named dependency graph](logs/proof-edges.tsv) contracts intervening
  definitions and automatically generated constants. Its distance column
  records the shortest path from the theorem. Blank entries are outside that
  path closure. The import graph and the named-result graph are acyclic.
  [Importing the main module alone](logs/direct-trace.log) gives the same
  reachable named results and edges as importing the whole library.
  [Sample paths](logs/proof-trace.txt) locate the major case splits.

## Reproduction

Run `python3 -BIS verify_evidence.py` in this directory to check the
[SHA-256 source manifest](logs/verified.sha256), the build fingerprint,
the axiom reports, replay coverage and dependency counts without a Lean
installation. The original hexadecimal manifest also supports
`sha256sum -c logs/verified.sha256`.
For an independent build and kernel replay follow [the build instructions](README.md).
