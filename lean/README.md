# Trees of diameter seven are determined by their chromatic symmetric functions

**Shuhao Yan** · Nankai University, Tianjin, China  
[ORCID 0009-0002-6707-6889](https://orcid.org/0009-0002-6707-6889) · [Preprint and sources](https://github.com/top-ace/stanley-tree-diameter7)  
December 26, 2026 · v2.0.0

**Lean 4.36.0** · Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

[**Main theorem**](D7/Reconstruction.lean) · [Statement checks](Verify.lean) · [Verification](check.py) · [Proof refinements](REFINEMENTS.md) · [Verification record](PROGRESS.md)

This library proves the diameter-seven theorem for finite simple trees.
The previously released v1 supplement proves the central-edge reduction and
selected auxiliary results. The proof below also recovers the unoriented
branch multiset from the ordinary chromatic symmetric function.

## Statement

The following example uses just the reconstruction module.

```lean
import D7.Reconstruction
open SimpleGraph

example {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    (hg : G.IsTree) (hh : H.IsTree) (hd : G.diam = 7)
    (e : D7.Trunk.OrdinaryCSFEq G H) : Nonempty (G ≃g H) :=
  D7.diameter_seven hg hh hd e
```

`G.IsTree`, `G.diam` and graph isomorphism are the Mathlib notions.
The vertex types may differ. Only the first tree has a prescribed
diameter. The proof constructs the central-edge presentations and derives
the second diameter from the ordinary invariant.

[Comparison](D7/Comparison.lean) defines `D7.Trunk.OrdinaryCSFEq` as
`D7.EqualChromatic`. For every natural number $n$, [CentralEdge](D7/CentralEdge.lean)
compares the two polynomials

$$
 X_G(x_1,\ldots,x_n) =
 \sum_{\substack{f:V(G)\to [n]\\ f\ \mathrm{proper}}}
 \prod_{v\in V(G)} x_{f(v)}
 \quad\text{in }\mathbb Z[x_1,\ldots,x_n].
$$

[Colourings](D7/Colourings.lean) tests that adjacent vertices have different
colours. [Verify.lean](Verify.lean) checks the theorem against both the
requested type and a formulation that expands the two sums and the adjacency
condition in full.

## Where the classification enters

The central edge divides the tree into sides $s,t$. A centre is called
zero when it carries no original leaf. A zero child is defined by the same
test at the next level. The parameter $\nu$ counts a maximum matching in
the induced zero forest. [ForestMatch](D7/ForestMatch.lean) represents its
value by the three possible normal forms.

1. [Diameter](D7/Diameter.lean) and [Comparison](D7/Comparison.lean)
   derive `Trunk.Match s t u v` from the two input trees. It records
   the depth conditions on the four sides and equality of the cut tables.
2. [StateRecognize](D7/StateRecognize.lean) recovers the unordered centre
   statuses. [Reconstruction](D7/Reconstruction.lean) proves
   `D7.recover_children` by the cases below. The hypothesis is just
   `Match`. No assignment of the second tree to the first is given.
3. `D7.recover_branches` converts the child equality into $s+t=u+v$.
   `Trunk.lift` uses the equivalent child criterion and the distinguished-edge
   result to give an isomorphism of the original graphs.

| First tree | $\nu$ | Proof entry |
| --- | --- | --- |
| Both centre labels positive | 0 | [StatePositiveRecover](D7/StatePositiveRecover.lean) combines the regular case, the singular case with positive children, and the case with only zero children. |
| One zero centre, no zero edge | 0 | [ZeroPrivatePrepared](D7/ZeroPrivatePrepared.lean) identifies the private row. [SinglePrepared](D7/SinglePrepared.lean) resolves the marked positive centre. |
| One zero centre, at least one zero edge | 1 | [RowRecStarPrepared](D7/RowRecStarPrepared.lean) handles the single spoke and the larger star with possible isolates. [OneComplete](D7/OneComplete.lean) restores the orientation. |
| Two zero centres, one edge or a single star | 1 | [ZeroPairRecover](D7/ZeroPairRecover.lean) includes the unoriented single edge and [ZeroBareStarGraph](D7/ZeroBareStarGraph.lean) covers the larger star. |
| Two zero centres, a double star | 2 | [DoubleComplete](D7/DoubleComplete.lean) combines [RowRecPure](D7/RowRecPure.lean), [ZeroSoloRecover](D7/ZeroSoloRecover.lean) and [RowRecMixed](D7/RowRecMixed.lean). |

### Reading the unoriented branch pool directly

This example recovers the pool from the two input graphs without using
the final isomorphism theorem. The two presentations are constructed
inside the proof.

```lean
import D7.Reconstruction
open SimpleGraph

example {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    (hg : G.IsTree) (hh : H.IsTree) (hd : G.diam = 7)
    (e : D7.Trunk.OrdinaryCSFEq G H) :
    D7.Geometry.pool G 2 = D7.Geometry.pool H 2 := by
  obtain ⟨p⟩ := (D7.Geometry.diameter_seven hg hd).2
  have dh : H.diam = 7 := (D7.Distance.diameter hg hh e).symm.trans hd
  obtain ⟨q⟩ := (D7.Geometry.diameter_seven hh dh).2
  rw [D7.Geometry.pool_eq p, D7.Geometry.pool_eq q]
  exact D7.recover_branches (D7.Trunk.observations hg hh hd e p q)
```

### Points where multiplicity or orientation matters

| Sections | Local proof |
| --- | --- |
| 3–4 | [Matching](D7/Matching.lean) identifies the matching number and [StarCharge](D7/StarCharge.lean) keeps the normalization for each bare centre. |
| 5–7 | [PositiveIncidence](D7/PositiveIncidence.lean) counts repeated positions in subrows. [LawFinal](D7/LawFinal.lean) handles arbitrary positive shifts. [PoleMiddle](D7/PoleMiddle.lean) treats the coincident index $h=b+1$. |
| 9–11 | [StateSolo](D7/StateSolo.lean) handles one positive child. [QuietComplete](D7/QuietComplete.lean) resolves different centre labels even at a shared pole. |
| 12–15 | [SingleResidue](D7/SingleResidue.lean) separates the marked member of a type. [RowRecStarFar](D7/RowRecStarFar.lean) recovers the isolate factor along power directions. |
| 16–19 | [ZeroFlipTotals](D7/ZeroFlipTotals.lean) and [ZeroEdgeInputs](D7/ZeroEdgeInputs.lean) prepare the mixed comparison. [RowRecTopBalance](D7/RowRecTopBalance.lean) covers constant profiles. [ZeroPureShort](D7/ZeroPureShort.lean) covers the shortest side. |
| 20–23 | [RowRecEqual](D7/RowRecEqual.lean) handles equal nonconstant profiles with repetition. [RowRecBudget](D7/RowRecBudget.lean), [RowRecNarrow](D7/RowRecNarrow.lean) and [RowRecLow](D7/RowRecLow.lean) exclude changes for different profiles. |
| 24 | [RowRecSame](D7/RowRecSame.lean) and [RowRecPairEnd](D7/RowRecPairEnd.lean) resolve the two equal-reciprocal cases. [BareComplete](D7/BareComplete.lean) closes the two-zero-centre branch. |

The formalization sometimes takes a shorter route than the paper.
[REFINEMENTS.md](REFINEMENTS.md) gives the mathematical differences and
the correction to the specialization in §7.

## Reproduction

The library pins Lean 4.36.0 and Mathlib revision
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. This distribution contains
source, the dependency manifest and verification records. It excludes
compiled objects and dependency caches. Run the commands below in the
directory containing [lakefile.toml](lakefile.toml).

**Check the archived evidence.** With Python 3.10 or later, no extra packages
or network access are required.

```sh
python3 -BIS verify_evidence.py
```

The [offline verifier](verify_evidence.py) recomputes the source hashes,
checks the recorded axiom sets and replay list, and follows the named
dependency graph. It runs in a clean source tree, before any local update
of the Lake manifest. The SHA-256 checks use the original UTF-8 files
with LF line endings.

**Build and replay.** Use a Unix-like environment with Lean and Lake.
If the dependencies are absent, first run `lake update` and
`lake exe cache get` with the pinned toolchain to populate the local
dependencies. This preparation may require network access and can
extend the Lake manifest with transitive packages. Then run

```sh
export LEAN_NUM_THREADS=4
python3 -BIS check.py
```

The shorter command `lake build D7.Reconstruction` checks the main
module with its imports. For the full run, use the command above.
To regenerate the dependency tables from a built project on Linux,
run `python3 -BIS tools/trace_local.py`. The optional
[comparison tool](tools/CompareBuilds.lean) is for maintainers who
also keep a separate direct compilation under `lib/D7/`.

[check.py](check.py) uses only the Python standard library. It builds
[D7.lean](D7.lean) incrementally with warnings treated as errors, runs the
two statement tests, checks all compiled declarations including generated
auxiliaries, asks Lean for the axioms of every named theorem and lemma,
and runs `leanchecker -v` on one proof module at a time. It verifies that
the proof and check inputs have the same digest at the end of the run.

The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
Kernel replay checks each local module in its imported environment. The
precompiled dependencies are reused throughout. The umbrella also imports
[ReadMoment](D7/ReadMoment.lean) and [SelectionWeight](D7/SelectionWeight.lean)
to retain the independent calculations of the earlier supplement.

## Distinguished-edge result

`D7.AtEdge G a b s t` is a presentation of the graph by rooted
branches at the specified vertices `a` and `b`. The two endpoints
are adjacent, by `D7.is_edge`. The lists of branches are multisets,
so repeated isomorphic branches are counted separately. A rooted
shape of height at most two is a multiset of rooted shapes of height
at most one. The empty multiset represents a single vertex at any
positive height bound.

**`D7.central_edge`.** For two such presentations assume
`s + t = u + v` and equality of the chromatic symmetric polynomials
in every finite number of variables.
Then an isomorphism sends the specified edge to the specified edge.
It either matches the two branch multisets in the displayed order
and sends the first endpoint to the first, or interchanges both
endpoints and both multisets. `D7.allocation` proves the same assertion
for every fixed height bound.

## Reduction for arbitrary finite trees

[`D7.Distance.diameter_seven_reduction`](D7/Diameter.lean) is the graph-level reduction.
Both graphs are finite trees. Assume that the first has diameter seven
and that their chromatic symmetric polynomials coincide for every
finite number of variables. Then the second tree also has diameter
seven, both radii equal four and
`Nonempty (G ≃g H) ↔ D7.Geometry.pool G 2 = D7.Geometry.pool H 2`.
No choice of a centre or of a presentation is an input here.
The classification above proves the required pool equality from the ordinary invariant.

[`D7.Geometry.pool`](D7/CanonicalPool.lean) sums the two multisets
in a presentation at the centre. The presentation exists at height
bound `n` when the diameter is `2n+3`. Its sum is independent of
the choice of orientation and of the order of the children. In this
range `D7.Distance.odd_reduction` gives the analogous equivalence.
This reduction does not assert reconstruction at larger odd diameters.

## How the edge proof fits together

| Modules | Content |
| --- | --- |
| [EdgeSplit](D7/EdgeSplit.lean) | Monic Eisenstein shape factors in two variables, uniqueness of a multiset of factors, and recovery from the sum and product of the side polynomials. |
| [CutData](D7/CutData.lean), [Allocation](D7/Allocation.lean) | Open-root component records. A polynomial weight for retaining or cutting an edge reads the connected-set statistic from the full unmarked table. |
| [Gluing](D7/Gluing.lean), [Regions](D7/Regions.lean), [GraphData](D7/GraphData.lean) | Bijection on actual spanning subgraphs of a Mathlib `SimpleGraph`. Reachability identifies the component sets. Their sizes, with multiplicities, give exactly the recursive table. |
| [Relabel](D7/Relabel.lean), [PowerSums](D7/PowerSums.lean) | Transport along graph isomorphisms and injectivity of component monomials in formal power-sum variables. |
| [Palette](D7/Palette.lean) | Independence of moment evaluations. Repeated colour weights give a polynomial identity in their multiplicities, then Vandermonde inversion realizes arbitrary finite moments. |
| [Colourings](D7/Colourings.lean), [Bridge](D7/Bridge.lean), [CentralEdge](D7/CentralEdge.lean) | Weighted proper assignments and the root-colour recurrence, the signed substitution, and the final isomorphism with endpoint correspondence. |
| [RootedIso](D7/RootedIso.lean), [JoinMetric](D7/JoinMetric.lean), [Bisect](D7/Bisect.lean), [RootedHeight](D7/RootedHeight.lean) | A cut at a tree edge gives induced trees. Distances within each side are unchanged. Induction on height and order gives the rooted multiset presentation. |
| [Middle](D7/Middle.lean), [CentreSet](D7/CentreSet.lean), [Presentation](D7/Presentation.lean) | A diametral path and eccentricities identify the centre and bound the two heights. |
| [Anchor](D7/Anchor.lean), [CanonicalPool](D7/CanonicalPool.lean) | Open component statistics at the two endpoints identify the ordered lists on a labelled tree. Their sum is invariant under isomorphism. |
| [AllCuts](D7/AllCuts.lean), [PairScore](D7/PairScore.lean), [JoinCounts](D7/JoinCounts.lean), [Diameter](D7/Diameter.lean) | For all finite trees the ordinary invariant determines the cut table, the ordered-pair distance enumerator and the diameter. |

## Further formal results and their inputs

* **Section 4.** [Head](D7/Head.lean) treats the unknown head after
  pairing rows by size. For at least three rows it excludes the
  perturbation identity by restricting to the zero of each factor.
  For two it uses the coefficient equations and their linearization,
  allowing consecutive head indices.
* **Section 5, actual set partitions.** [Partitions](D7/Partitions.lean)
  counts set partitions using equivalence relations.
  [Initial](D7/Initial.lean) and [CommonTerm](D7/CommonTerm.lean)
  locate the earliest surviving coefficient when all block numerators
  are set to one. [Translated](D7/Translated.lean) starts from the
  original multiset coefficients and performs the change of variables.
  [Positions](D7/Positions.lean) labels the positions, including
  repeated values, and [Numerators](D7/Numerators.lean) sums over
  the partitions of those positions together with one mark.
  [Cutoff](D7/Cutoff.lean) and [Levels](D7/Levels.lean) restore the
  numerators in increasing index order.
  [Marked](D7/Marked.lean) proves `D7.Cutoff.common_partition_term`
  for the actual sum at every positive shift, including ordinary
  length zero. Its input is a finite nonzero homogeneous rational table
  on positive roots and labels. [SeriesOps](D7/SeriesOps.lean) and
  [Weighted](D7/Weighted.lean) prove multiplicativity and the
  comparison for homogeneous multipliers invariant under translation.
  `D7.Cutoff.combined_partitions` gives the resulting nonzero sum
  in the multivariate power series ring.
* **Section 5, coefficient check.** [Slots](D7/Slots.lean) and
  [Selection](D7/Selection.lean) count assignments of occurrences
  to prescribed blocks, partitions of the remaining positions and
  the ordering factors. [SelectionWeight](D7/SelectionWeight.lean)
  identifies the scalar of one ordered list with its position count.
  [Falling](D7/Falling.lean) and [Realize](D7/Realize.lean) prove the
  falling-factorial and translation identities.
  [ShiftSupport](D7/ShiftSupport.lean), [Grouped](D7/Grouped.lean) and
  [Original](D7/Original.lean) compare the two ways of computing the
  correction for any finite collection of ordered block types.
  The cutoff proof uses the set partitions directly and is independent
  of this enumeration of correction terms.
* **Section 16.** [MomentData](D7/MomentData.lean) reverses the
  Taylor polynomial to obtain the actual child product. [FreeMoments](D7/FreeMoments.lean)
  and [RowLimits](D7/RowLimits.lean) solve the two constraints and
  prove the three limits for the remaining rows. [LogDegree](D7/LogDegree.lean)
  bounds the degree of the Wronskian. [OneRow](D7/OneRow.lean),
  [ReducedRows](D7/ReducedRows.lean), [LastRow](D7/LastRow.lean)
  and [Rival](D7/Rival.lean) reduce a possible exceptional identity
  to the pole calculation in [PoleOrder](D7/PoleOrder.lean) and
  [Exceptional](D7/Exceptional.lean). [Simultaneous](D7/Simultaneous.lean)
  obtains one rational witness for all competing rows.
  [Transverse](D7/Transverse.lean) constructs a line with the candidate's
  second form zero and its first form equal to the parameter.
  [Multiplicity](D7/Multiplicity.lean), [TopForms](D7/TopForms.lean)
  and [ReadMoment](D7/ReadMoment.lean) show divisibility on every
  such line and attain the exact multiplicity on one line. The inputs
  are a candidate of size at least three, rows of positive integer
  labels of sizes from two to the candidate size, positive exponents
  and a normalized form from the table in the text. These calculations are retained as auxiliary results. The main graph
  proof uses the mixed double-star argument in the table above.
* **Sections 18, 20 and 22.** [Bounds](D7/Bounds.lean) proves the
  residue exponent and consequences of the counting inequalities.
  [Reversed](D7/Reversed.lean) and [TwoSizes](D7/TwoSizes.lean)
  prove the two-size exclusion for all multiplicities at least two
  over any field of characteristic zero. [ThreeSizes](D7/ThreeSizes.lean)
  separates the final column over the rationals by a linear functional
  and a sum of squares.
* **Sections 22–23.** [FullCost](D7/FullCost.lean) derives the scalar
  degree bound and the full-cost pencil from the cross-multiplied
  equation and its divisibility hypotheses. [Quadratic](D7/Quadratic.lean),
  [Pencils](D7/Pencils.lean) and [Sextic](D7/Sextic.lean) give the
  polynomial contradictions on the surviving profiles. The last
  certificate is an integer Bezout identity with right-hand side 14,336.
* **Sections 22–23, multiplicities.** [RankBudget](D7/RankBudget.lean)
  gives the two dimension bounds for the injective projected data,
  using the moment equations and the cross product respectively.
  [Jets](D7/Jets.lean) proves the obstruction to two successive zero
  Taylor coefficients for a polynomial that splits over the reals.
  The last step allows vector coefficients in the comparison.
  [ProfileCounts](D7/ProfileCounts.lean) lists the hypotheses in
  `D7.Profiles.Feasible`. Under those counting restrictions,
  [ProfileCases](D7/ProfileCases.lean) derives the possibilities for
  arbitrary lists, including equal and opposite changes at a size.
  [RowRecFeasible](D7/RowRecFeasible.lean) proves these restrictions for the actual comparison.
  [TwoRadii](D7/TwoRadii.lean) and [Uniform](D7/Uniform.lean) prove
  that the cross equation for a uniform side with the indicated
  length and order forces every opposite size to equal its size.
  The two distinct radii are obtained from a primitive root of unity.

## License and source note

Copyright © 2026 Shuhao Yan. Original Lean and Python code is released
under the [MIT License](LICENSE). The documentation is licensed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

[EdgeSplit.lean](D7/EdgeSplit.lean) adapts a supplied proof of
separation at a distinguished edge. The namespace and placement
of the axiom checks have changed. Its Apache-2.0 notice is retained.
The corresponding [license text](LICENSE-EdgeSplit.txt) is included.
