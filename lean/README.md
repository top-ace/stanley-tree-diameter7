# Formal supplement for the diameter-seven manuscript

[Shuhao Yan](https://orcid.org/0009-0002-6707-6889) · Nankai University, Tianjin, China  
[Diameter-seven preprint](https://github.com/top-ace/stanley-tree-diameter7) · December 26, 2026 · v1.0.0

Lean 4.36.0 · Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

The library verifies the allocation theorem at a distinguished edge
and selected counting, coefficient and elimination arguments. The
classification recovering the branch multiset is proved in the
manuscript. A formal proof of the entire diameter-seven theorem is
outside the scope of this library.

## Entry theorem

[CentralEdge.lean](D7/CentralEdge.lean) defines `D7.chromatic G n`
as the sum of the monomials of all proper vertex assignments to
`Fin n`, over the integers. `D7.EqualChromatic G H` requires equality
of these polynomials for every natural number `n`.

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

The strongest graph-level statement is
[`D7.Distance.diameter_seven_reduction`](D7/Diameter.lean).
Both graphs are finite trees. Assume that the first has diameter seven
and that their chromatic symmetric polynomials coincide for every
finite number of variables. Then the second tree also has diameter
seven, both radii equal four and
`Nonempty (G ≃g H) ↔ D7.Geometry.pool G 2 = D7.Geometry.pool H 2`.
No choice of a center or of a presentation is an input here.
The remaining task of proving equality of these two pools from the
chromatic symmetric function is carried out in the manuscript.

[`D7.Geometry.pool`](D7/CanonicalPool.lean) sums the two multisets
in a presentation at the center. The presentation exists at height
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
| [Middle](D7/Middle.lean), [CentreSet](D7/CentreSet.lean), [Presentation](D7/Presentation.lean) | A diametral path and eccentricities identify the center and bound the two heights. |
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
  and a normalized form from the table in the text. The derivation
  of that table from the tree and the subsequent descent through
  smaller sizes are in the manuscript.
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
  The row-recovery arguments that yield the restrictions are in the text.
  [TwoRadii](D7/TwoRadii.lean) and [Uniform](D7/Uniform.lean) prove
  that the cross equation for a uniform side with the indicated
  length and order forces every opposite size to equal its size.
  The two distinct radii are obtained from a primitive root of unity.

## Reproduction

[lean-toolchain](lean-toolchain) and [lakefile.toml](lakefile.toml)
pin the compiler and library. The archive contains source only.
A first build on a machine without the dependencies requires access
to the Lean toolchain and Mathlib sources and compiled objects. Once
they are available, from this directory on a Unix-like system run

```sh
export LEAN_NUM_THREADS=4
lake build D7
python3 -I -S -B check.py
```

The Python wrapper uses the standard library. It builds the umbrella
module with warnings treated as errors, asks Lean to report the axioms
of every stated theorem and lemma, and invokes `leanchecker -v` on each
proof module separately. It accepts only `propext`, `Classical.choice` and
`Quot.sound`. The umbrella [D7.lean](D7.lean) contains imports only.
The kernel replay checks local declarations in their imported
environments. It does not rebuild the mathematical library from axioms.

With a matching local Lake package override and manifest, pass
`--packages local-packages.json` to `check.py`. The offline run uses
a local override pointing to objects from the pinned revision.
The archive contains no machine-specific overrides or caches.

## Source note

[EdgeSplit.lean](D7/EdgeSplit.lean) adapts a supplied proof of
separation at a distinguished edge. The namespace and placement
of the axiom checks have changed. Its Apache-2.0 notice is retained.
The corresponding [license text](LICENSE-EdgeSplit.txt) is included.

## License

Copyright © 2026 Shuhao Yan. The original Lean and Python code is available
under the [MIT License](LICENSE), with the Apache-2.0 exception identified
above. This guide is licensed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
