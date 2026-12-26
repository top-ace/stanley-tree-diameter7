# Proof refinements · v2.0.0

These notes explain the formal proof of the [main theorem](D7/Reconstruction.lean).
Section numbers follow the diameter-seven preprint. The displayed correction
to the projection in Section 7 is incorporated in this edition. It affects
an intermediate coefficient when $h=b+1$ and leaves the conclusion unchanged.
The other entries describe alternative arguments and the exact hypotheses
used by the Lean library. In particular, the second-order cancellation in
Section 23 is retained explicitly.

## Section 2 · the vanishing normalization factor

StateCancel.lean proves equality even on the divisor 1+x+g=0. Vary x by (1−z)T and g by zT. The relation y(1+v)+g=z(1+x+g) persists and the factor becomes 1+x+g+T. Compare orders using the test x=v=−1, y=z=2, g=0, on which every positive type contributes a nonzero factor. Cancel the resulting equal powers before evaluating at T=0.

## Section 3 · distinguishing the three matching numbers

Instead of a maximum matching construction, the formal proof evaluates the weighted forest polynomial at Y=g=1. For the allowed forests every nontrivial star loses one factor of two and a double star with both leaf sets nonempty loses two. Thus the value times 2^ν equals 2 to the number of zero vertices. The type list gives the latter. ZeroForest.lean proves this for each normal form and Matching.lean instantiates the result on the original cut table.

For the extraction at x=0, use y=Y, g=XY, z=0, v=−1−X. The extra scale is removed by the injectivity of X↦XY. This avoids assuming y is invertible. In particular the one-edge case keeps both possible assignments of endpoints.

## Sections 4 and 6 · normalization without a Laurent series

For a linear functional L on R[E], take the part of size j to have weight L((E−L(1))^(j−1)). Hub.lean proves the cut and retained edge rules with no specialization of the ring. In StarScale.lean and StarBranch.lean use E↦tE and star moments Z₁=tu, Zᵢ₊₁=tⁱYᵢ (i>0). All powers are nonnegative. Carry the first divided difference of a product by the ordinary product rule, even over rings where t cannot be divided out. The cost of a branch is h+∑c+1[h=0]. StarCharge.lean shows the omitted charge of each bare centre must be retained until the number of bare centres has been identified.

## Sections 5–7 · binomial selections and exact products

PositiveDeck.lean uses the subrow of each choice of j terminal positions, keeping its root h, as the order-j record. The powerset operation is on multisets and counts multiplicities of occurrences. This avoids assigning a total order to repeated terminals. Equality at every order determines the bag by removing one maximal row at a time.

There is a useful strengthening of the incidence condition for genuine branch comparisons. At a fixed type (p,h), each occurrence of a terminal label appears in exactly binom(p−1,j−1) of the j-selections. Equal aggregates at every type imply equality of the full incidence table at **every positive order**. See PositiveIncidence.lean, Good.all_incidence. This statement requires the aggregates by type. It is not asserted for an arbitrary table of rational coefficients.

ForwardDiff.lean through SeriesJoin.lean use ordinary finite differences on the terminal rows. A difference on a multiset L costs at least |L| powers of the scale. At equality the product rule becomes subset convolution. Use the Euler logarithmic derivative t f′/f for each series of constant coefficient one. In order j this gives j times the ordinary first difference. In a joined factor 1+tD the first order is j+1 instead. No analytic convergence and no division by an unknown coefficient are needed. SeriesOpen.lean interchanges the scale and the polynomial variable of the open component. BranchLink and CentralMachine check the full two-centre formula from Match, including direct terminals, isolated zero vertices and the common normalizing mass.

## Sections 5–7 · orders, poles and the zero-centre comparison

Use the all-orders incidence identity above on a genuine difference of subrow selections. At a root h the most singular power detects the rows containing their own root label. After these have been excluded, an order-j pole from another root requires the entire row to consist of j copies of h. Choose the largest such root s and differentiate the pole coefficient at Y_(s+jh) with all other variables set to one. Incidence cancels the singleton contribution at h. The only remaining one-block term has multiplicity j and detects the chosen row. CumulantIndependent and CumulantTransfer apply this argument to the first actual difference of the free product. Appending one fixed positive label gives ShiftDetect and MarkedShift without the incidence assumption. IsolatedRecover shows that one isolated zero centre and a nonisolated neighbour require the two type tables and only the pooled aggregate.

### Correction for §7, after the equation labelled `eq:isoshift`

Assume $\eta>0$, $b\ge2$, $h\ge2$ and $h\ne b$. The pole test first removes the coefficient of $z_h$ in $W_0$. Put
$$
 \widehat z_b^{(h)}
 =\left.z_b\right|_{Y_h=0}
 =\begin{cases}
    0 & h=b+1,\\
    z_b & h\ne b+1.
  \end{cases}
$$
The coefficient identity at the selected order is
$$
 \left.W_0\right|_{Y_h=0}Y_{h+1}+(D-P)Y_{h+2}
 -\eta\frac{Y_1}{Y_b}
      \bigl(Y_{h+b+1}-\widehat z_b^{(h)}Y_{h+b}\bigr)=0.
$$
Indeed $z_b=Y_{b+1}/Y_b$ has an extra power of $Y_h$ precisely in the first case. The displaced coefficient comes from strictly below the first possible order and is zero. In the equation above take exponent one in $Y_{h+b+1}$ and exponent zero in $Y_{h+b}$. The only competing term from the linear expression in the $z_i$ would contain $Y_{h+b}^{-1}$. It is removed by the second projection, leaving a nonzero multiple of $\eta$. This proves the contradiction also at $h=b+1$. See [PoleMiddle](D7/PoleMiddle.lean) (`Packet.second_proj`, `Packet.middle`) and [PoleCross](D7/PoleCross.lean) (`impossible_middle`). The cases $h=b$ and $h=1$ are handled separately in the same chain.

### Two zero centres

For four normalized bound series P, Q, U, V, use the exact identity
P(P+Q−U−V) = PQ−UV+(P−U)(P−V).
At a common core the same linear closure operates on all four series. The product of their two closures has the same difference-of-products identity. This yields the allocation coefficient at the sum of the two orders without introducing formal exponentials. PairIdentity, PairCommon and PairCollision cover a zero first order, as well as an identically vanishing difference by taking its test order larger than the total order.

## Sections 5–7 · linking the common initial term to the actual tree

LawResponse through LawFinal pass from the exact subset convolution for the response to a finite specialization of the label variables. In that specialization one can restore numerator labels one level at a time. A term introduced at a restored level lies strictly after the padded monomial in the comparison. With all numerators temporarily equal to one, j successive single choices give the unique contribution of highest degree in the root variable, with coefficient (−1)^j j!. This proves a simultaneous first coefficient without first enumerating set partitions with repeated labels. Arc.common is quantified over every positive shift.

The equal-reciprocal comparison uses the exact cross product in RowRecDet. For the first varying row its top auxiliary coefficient compares a marked product times the opposite unmarked product. The method works also when the difference begins at order zero. In the remaining equal-core case, RowRecPairEnd uses the two marked contributions before taking their product. The coefficient with two independent markings prevents the cancellation that a comparison of the first marks alone would allow. DoubleComplete combines these results with the sparse and distinct cases.

## Section 8 · testing the two possible centre statuses

StateRecognize.lean proves the equivalence for two positive centres from the actual cut table. In the only remaining replacement configuration the nontrivial positive component is unique. StateLaw.lean extracts a polynomial identity by taking the coefficient of ε before the coefficient of t at V=X=ε, g=(1+ε)/t, Z=(1+Yt)/(1+t). The values at zero and one and the separate degeneration at Y=2, β=0 give contradictory strict comparisons for the terminal label sums. In particular this proof does not depend on later recovery of the positive rows.

## Sections 9–10 · equal proportions and a single active side

The effective degree of a centre is its number of direct terminals plus its number of positive children. A zero child does not contribute to this count. [StatePackets](D7/StatePackets.lean) first tests whether both effective degrees are positive. This test is symmetric in the two trees. In the positive case the packet product is nonzero. The remaining test for a centre without a positive child is restricted to the roots of its own row. At those roots all possibly changing rows have the same proportions. Equality of the child types fixes the widths and prevents a change. This is the last step of [StateRegularRecover](D7/StateRegularRecover.lean). If both sides have positive children, [StateBothActive](D7/StateBothActive.lean) uses the nonzero positive-child count at the unmarked centre when recovering its label.

Consider the remaining comparison with both original labels positive. Orient a side of effective degree zero first. The case with no zero child on the other side has its own proof in [StateOpposite](D7/StateOpposite.lean). Suppose now that each side has a zero child. If the second side has a positive child, then it has at least two children in all. The branching test therefore determines its direct row. With at least two positive children, [StateBareRead](D7/StateBareRead.lean) compares proper groups of proportional rows and uses the known type list if a single group exhausts the positive rows.

For a single positive child one can read its row without separating any proper groups. Let the two original centre labels be $a,b$ and put $i=\min(a,b)$. Subtract the observed head intervals from the intervals given by the two complete centre types. Only the unused tail of the active interval remains. This tail starts strictly above $i$, because the active centre has a zero child. Thus the aggregate positive row has a known multiplicity at $i$. There are two ways to finish, depending on the minimum width $Q$ on the side of effective degree zero.

* When $Q=1$, all larger zero widths have already been read. The surviving projected singleton rows give the aggregate after the labels $a,b$ are identified. Removing that aggregate from the total terminal list gives the merged aggregate of the positive children. The count at $i$ separates the two labels, including the trivial identification when $a=b$.
* When $Q>1$, the reversed product at zero gives the aggregate with one extra entry, the first centre label. The count at $i$ identifies which centre label was added if the two labels differ. Delete exactly one occurrence.

See [StateTail](D7/StateTail.lean), [StateTailMerge](D7/StateTailMerge.lean) and [StateSolo](D7/StateSolo.lean). The type and the single aggregate now give the positive child itself. For widths below $Q$, the extra first coefficient of the opposite side need not vanish with just one positive child. [StateSizeTie](D7/StateSizeTie.lean) proves equality of the two delayed contributions before cancelling them. [StateSizeThreshold](D7/StateSizeThreshold.lean) handles widths above $Q$. [QuietOne](D7/QuietOne.lean) fills the remaining width. This order avoids using the unknown positive row to read the data that determine it.

## Section 11 · distinguishing the two positive centres without positive children

It remains to discuss a centre of effective degree zero with a zero child on each side. When the original centre labels agree, [StateSingularEqual](D7/StateSingularEqual.lean) uses the head intervals and the unmerged proportions. Suppose instead that the known centre types are $(d,h)$ and $(e,b)$ with $h\ne b$. Pair the centres by type. This pairing has yet to be shown to preserve the empty direct row.

In the two-state edge identity write $q(w)=w/(w-1)$ for the share of a vertex of weight $w=Y^pZ^j$. Cancel the common central edge before taking a residue. Put $Y=T^{-h}(1+U)$ and $Z=T^d$. Multiply by $U$ and evaluate at $U=0$ over $\mathbb Q(T)$. Edges joining a zero child to a terminal have no pole. The two centre contributions are their respective neighbour sums weighted by
$$
  \frac1d,\qquad
  \begin{cases}
     1/e & db=he,\\
     0   & db\ne he.
  \end{cases}
$$
These coefficients are distinct even at a shared pole, since $db=he$ and $h\ne b$ imply $d\ne e$. At $T=0$ each positive terminal contributes zero and each zero child contributes one, using $q(w^{-1})=1-q(w)$. The residue and the total count thus fix the two zero-child counts. The known degrees fix the direct counts, so the first direct row is empty for both candidates. The head intervals and the total terminal list then determine the other direct row. Repeat the same two-by-two separation over $\mathbb Q(T)$ using the pooled width list. Injectivity of the share sums gives both width profiles. The steps are in [QuietEdges](D7/QuietEdges.lean), [QuietCount](D7/QuietCount.lean), [QuietWidths](D7/QuietWidths.lean) and [QuietAlign](D7/QuietAlign.lean).

Write $Q$ for the minimum width at the first centre. If both direct rows are empty, put the larger minimum first. If the opposite minimum is larger and that centre has a direct terminal, [ZeroQuietUpper](D7/ZeroQuietUpper.lean) cancels only the known nonzero scalar, keeping the full marker power. Otherwise the increasing induction in [StateDeepRecover](D7/StateDeepRecover.lean) resolves widths $p$ with $p+2\le Q$. At the first width it uses the next-to-leading marker coefficient, as there may be no smaller row to force vanishing. The upper test resolves $p>Q$. Only the adjacent positive widths among $Q-1,Q$ can remain. The ordinary and width-weighted sums separate their merged totals. The monic and proportional records finish the recovery in [RowRecAdjacent](D7/RowRecAdjacent.lean). For $Q=1$ the width zero never represents a child. [QuietComplete](D7/QuietComplete.lean) enforces this positivity explicitly.

## Section 12 · one isolated zero child of the positive centre

Keep the two ordinary entries of the positive centre unnormalized. When its sole child has a zero label, write K₀ and K₁ for the two transmitted factors of that child. The first marked difference contains K₁−Y K₀. At V=X this equals (1−Y)g times the star product of that child. This factor is nonzero in the rational function field. SingleIsolate obtains the identity before specializing X. SingleIsolateWeight evaluates the remaining coefficient at X=0 as YP+W. Its nonvanishing follows immediately by setting Y=Z in the polynomial representative of P+W/Y, at which the tilt vanishes. This avoids inverting an individual conditional factor.

## Section 12 · identifying the centre when it has no zero child

SinglePolynomial derives the marked polynomial identity from the actual three-state messages. SingleHigh and SingleCost allow a remainder regular at every pole of a type of width greater than the stated bound. The separating-pole argument still kills every coefficient above that bound. For two different possible marks, comparing degrees now forces both candidate widths to be one.

The following shorter argument avoids the auxiliary nontrivial-root claim. Let the single far type have width R. In the notation of the paper, A is a multiple of Y^R, and the product of the mark difference with the far type has the form Y^(R+1)D with D nonzero. The factor P+W/Y is a unit at zero over the rational label field, including when the bare centre has degree one. Consequently Y^R divides E. Its degree bound gives E=Y^R B. Write A=Y^R A₀. After division, evaluating at Y=Z gives A₀+B+ZD=0. For d≥2 the value at zero gives A₀+B=0, impossible. For d=1 it instead gives (Z−1)A₀=B and hence A₀=−D, B nonzero. The near unmarked vertex has just one terminal. The total terminal list and A₀=−D force the near terminal labels to be the respective centre labels. This makes the near change zero, again impossible. SingleLinear, SingleEndpoints, SinglePath and SingleIdentify implement this argument for all R at once.

## Section 12 · separating the marked row by two ordinary states

In SingleBinary use g=0, x=−1+Yε, v=−1+Zε. The two-state model is exact along this entire line. The centre with a single positive child is one marked member of the near type list. Incorporating the child into both alternatives of this member yields the extra cross term in SingleEntry. SingleSignal cancels the common terms by comparing twice the quadratic coefficient on both sides.

For the target kind (e,b), put Z=T^e and Y=T^(−b)(1+U) with T transcendental. Every vertex monomial is then w=c(1+U)^p. Multiply the variance q(1−q)=−w/(w−1)^2 by U². If c≠1 the constant and linear coefficients are zero. If c=1 both are −1/p². The latter case always applies to the marked type. The unmarked sum therefore has two equal coefficients, as established by SingleVariance and SingleLocal. If the marked term also has equal coefficients, multiply by the child denominator w−1 before evaluation. Subtracting the resulting constant comparison from the linear comparison cancels all terms except the difference of the two base coefficients times cp. Since cp is nonzero, those bases agree, and the constant comparison forces both to vanish. This proves the marked row comparison with coincident and distinct poles handled identically, without analytic residues. SingleResidue and SinglePrepared complete the recovery.

## Section 13 · marking a private row among independent zeros

Suppose the zero centre $C$ has no zero child and the positive centre $B$ has at least one. A private row at $C$ consists of its direct labels and the root labels of its positive children. Remove one scale factor in the ordered star transform before specializing. The unknown-head theorem now sees this private row and all the zero rows at $B$. There are at least two rows and all have positive width, exactly the hypotheses needed in [ZeroPrivateRows](D7/ZeroPrivateRows.lean). The case of a unique zero instead uses `Quiet.unique_zero`.

There is no need to pick out the private row by its size. With at least two positive children in total, the leading comparison in [ZeroPrivateLeading](D7/ZeroPrivateLeading.lean) tests whether the effective degree at $B$ vanishes. With only one positive child it must be on the side of $C$, and the separate size computation applies. [ZeroPrivateDegree](D7/ZeroPrivateDegree.lean) fixes the degree at $B$ before testing the possible degrees at $C$. Set $Y=2$ in the resulting excess identity. Each possible degree at $C$ gives a different linear denominator in $Z$. The excess numerator is strictly positive at the corresponding root, so the degree must agree. See [ZeroPrivatePole](D7/ZeroPrivatePole.lean).

If $B$ has effective degree zero, combine the leading identity with the product over the entire known multiset of rows. At $x>0$, $z>1$ and $a=(1+x)/(z-1)$ the difference of the two candidate direct terminal products is multiplied by a strictly positive scalar. The products must agree on this grid. Their linear coefficients in $x$ recover the direct labels at $C$. This resolves the possible exchange even for equal row sizes. See [ZeroPrivateCancel](D7/ZeroPrivateCancel.lean) and [ZeroPrivatePrepared](D7/ZeroPrivatePrepared.lean).

## Section 14 · a single spoke, the isolate factor and the last moment

**One spoke.** Let $D$ be the direct labels at the zero centre and $c$ its unique zero row. The sum $D+c$ is known. If the effective degree of the zero centre is zero, then $D$ is empty. Otherwise clear the common factors in the comparison at $V=X$ and put
$$
  X=Y-1,\qquad g=Y(Y-Z)/(Z-1).
$$
Cancel the common factor $Yg$ before evaluating at $Y=0$. The term with the opposite transmission then vanishes. The surviving common factor is nonzero. With $T(c)=\prod_{i\in c}(1+XZ^i)$ and $S(c)=\prod_{i\in c}(Y+XZ^i)$ one reads $T(D)S(c)$ at $X=-1,Y=0$. Divide by the known nonzero $S(D+c)$ there to recover $\prod_{i\in D}(1-Z^{-i})$. The labels are positive, so successive lowest degrees and their multiplicities determine $D$, hence $c$. The argument does not compare the width of $c$ with the degree of its parent. See [RowRecStarOneRay](D7/RowRecStarOneRay.lean) and [RowRecStarOneSolved](D7/RowRecStarOneSolved.lean).

**At least two spokes.** Write $P(v)=\prod_{c\in A}(v+|c|)$ over the star rows and $Q(v)=\prod_{c\in M}(v+|c|)$ over the isolated rows. The quadratic observations of $M$ are available along $z_i=r^i$. Keep this same direction throughout the induction. If all lower moments agree, the first possible discrepancy at order $h\ge3$ satisfies
$$
 Q(v)\mid \frac{P(v)-P(0)}{v}\sum_t d_t\frac{Q(v)}{(v+t)^h},
$$
where $d_t$ is the width-$t$ moment difference times $(-1)^{h-1}/h$. Terms from groups of multiplicity less than $h$ vanish by the lower moments. A nonzero $d_t$ forces $(v+t)^h$ to divide $(P(v)-P(0))/v$. Then $P'(-t)=P''(-t)=0$ while $P(-t)=P(0)\ne0$, impossible for this nonconstant real-rooted polynomial. The proof in [RowRecStarTriple](D7/RowRecStarTriple.lean) and [RowRecStarFar](D7/RowRecStarFar.lean) thus uses the available second moments exactly on their observed curve. It does not require a polarization assumption on those data.

**The last order.** In the residual case let $q=|A|$, $N_c(X)=\prod_{i\in c}(1+XZ^i)$ and $L_j(c)=\sum_{i\in c}Z^{ij}$. Use
$$
 n[X^n]N_c^k=k\sum_{i=0}^{n-1}(-1)^i L_{i+1}(c)[X^{n-1-i}]N_c^k.
$$
Each recursion adds one linear row form and decreases the coefficient order by at least one. Products of fewer than $q$ such forms can already be summed over the rows. Consequently the product of the shifted factors $a+XN_c$ agrees through order $q$. The reversed tree identity with $a=(1+X)/(Z-1)$ then gives equality of $[X^q]\sum_c N_c$. In the recurrence all terms with $i>0$ require fewer than $q$ forms, leaving equality of $\sum_c L_1(c)^q$. This is the missing moment without a common-width assumption. See [RowRecStarWord](D7/RowRecStarWord.lean), [RowRecStarMoments](D7/RowRecStarMoments.lean) and [RowRecStarPrepared](D7/RowRecStarPrepared.lean).

## Section 15 · the zero forest with one edge

When the two zero centres are the entire zero forest, a useful replacement for pointwise partial fractions is an integral encoding. Choose one $m$ larger than every terminal label and every parent label in both finite tables. Encode a positive parent type $(p,h)$ as $mp+h$ and keep its terminal at its original label. In the transverse difference the second copy of each edge has its large endpoint lowered by $m$. This new edge may have both endpoints below $m$, so it must remain an unordered pair.

In any nonempty residual collection the maximum endpoint of an original encoded edge is strictly larger than either endpoint of its lowered copy. Thus the largest surviving original entries agree with multiplicity. Subtracting matched entries removes their lowered copies as well. This finite descent proves injectivity in [ZeroPairDescend](D7/ZeroPairDescend.lean), including $p=1$. [ZeroPairExchange](D7/ZeroPairExchange.lean) separately detects the apparent exchange when one centre degree is twice the other. The two assignments of an unoriented single edge are both kept in [ZeroPairRecover](D7/ZeroPairRecover.lean). For a larger zero star the distinguished leaf and the case of just one positive child are treated in [ZeroBareStarGraph](D7/ZeroBareStarGraph.lean).

## Sections 16–17 · mixed double stars before the positive comparison

[ZeroFlipTotals](D7/ZeroFlipTotals.lean) deals with two or more positive children even when all are on one side. In the extraction with a visible correction, [ZeroFlipExclude](D7/ZeroFlipExclude.lean) compares orders at $-1$ and $0$. A coincidence with an ordinary zero-row factor would require the entire number of terminal labels at the first point, but the second point bounds the order by the labels below zero children. The case of one zero child and no direct terminal has zero correction and is retained separately. With exactly one positive child, [ZeroSoloRecover](D7/ZeroSoloRecover.lean) subtracts its additional leading terms first.

One may align the two sides by their zero rows before choosing an orientation for the positive types. With unequal profiles, lowering a positive width by one cannot conceal the last differing width, which gives [RowRecAllocated](D7/RowRecAllocated.lean). With equal reciprocal sums but different zero collections, the individual positive type lists need not yet be paired. In [RowRecMixed](D7/RowRecMixed.lean) the orientation is therefore conditional only where the later argument uses it.

## Sections 17–18 · two finite alternatives in the pure case

For a double star with no positive children, include each centre as a row padded with as many zeros as it has children. The equalities of the unoriented degree-pair tables and of the central and child sizes give the symmetric part of the incidence matrix between row sizes and positive labels. The zero column is known separately. At the largest size p where a row of this matrix could differ, symmetry fixes every label above p. The monic records N give reciprocal moments through p−1, including order zero by size. Vandermonde inversion on the remaining labels 1 through p fixes the row. This is the argument in PowerColumns, OrientLabels, DegreeTable and PureTotals. Only after subtracting known centre rows do we assert the corresponding aggregate for children.

For A B = U V in the bivariate ring, A divides (A−U)(A−V). If A has nonzero constant jet and the factors of the latter product start at orders j and l, the quotient starts no earlier than j+l, so the constant jet of A divides the product of the two indicated jets. In FlatJet and FlatSelect choose the same rational direction for both differences. On a side of constant size p and length m≥2 a proper first difference cannot vanish at p(ζ−1) for a primitive m-th root ζ. This gives the equal-profile factor alignment without constructing a formal root. With different radii the two circles through zero meet only there. With the same radius the primitive root excludes all shorter lengths. See FlatSeparate.

RowProjection supplies an independent replacement for one use of the next layer. Equal G and one overlapping maximal-size monic record N force equality of the two whole sides of length at least two. If the two rows for the common record differ, their supports are disjoint. The largest reciprocal in their union occurs simply because the derivative of the other monic polynomial is positive there. Project the label variables along the difference of the two rows, using that simple coordinate. A common projected root restores the missing constant. Each nonzero displacement between matched rows is an integral multiple of the difference. Its positive part contains a whole maximal row, contradicting the equal aggregate and the absence of an actual shared row. This proves overlap. For different constant profiles, failure of overlap on the larger side would require all its N records in the shorter side or at a different size, impossible. In the equal constant case FlatShared leaves only crossed, disjoint records; it does not dispose of this last possibility.

## Section 18 · equal constant profiles

The crossing left by FlatShared is now resolved. RowRecTopRead restores the highest moment on all labels by translating away label one and using constant width and the lower moments. RowRecTopBalance first reads the pooled moment from the sum of the two quadratic numerators, then returns the entire pooled tensor to the polynomial identity. The resulting product of two differences forces an alignment. RowRecReflect returns from Laurent ratios to ordinary variables. RowRecPure.pure_graph has no exceptional-profile hypothesis.

## Section 19 · short sides

ZeroPureShort.lean closes either assignment when one side has precisely one zero child and there are no positive children. The four-vertex path with equal weights is included. The proof first separates the end label sums, then removes the centre contribution to the product of the monic records. Comparing the two products before and after restoring constants recovers the unordered pair at the ends. The graph theorem pure_short_graph no longer needs an extra condition that the centres be marked.

For the four-vertex path the formal proof can avoid enumerating patterns of equal weights. Write the weights in order as $p,a,b,q$ and the four differences of terminal sums as $l,c,d,r$. The class totals are zero separately for each weight. [ZeroPathDerivative](D7/ZeroPathDerivative.lean) reduces the comparison to
$$
 Y^{p+a}(l+c)+Y^{a+b}(c+d)+Y^{b+q}(d+r)+Y^{p+a+b}r+Y^{a+b+q}l=0.
$$
Assume $p\le q$ by reversal. The coefficient at $a+b+q$ gives $l+r=0$ for $p=q$, and $l=0$ otherwise. In the latter case, if $q<p+a$ the coefficient at $p+a+b$ gives $r=0$. If $q\ge p+a$, then $q$ differs from $p,a$. Its class total either gives $r=0$ directly or $d+r=0$ when $q=b$, which suffices in the same coefficient comparison. See [ZeroPathBalance](D7/ZeroPathBalance.lean) and [ZeroPathProducts](D7/ZeroPathProducts.lean).

## Section 20 · equal nonconstant profiles

[RowRecEqual](D7/RowRecEqual.lean) requires the common profile to have a repeated size and at least two different sizes. At each size occurring just once it uses only the unordered pair of actual rows. If neither orientation works, the two first differences give an obstruction. [RowRecCount](D7/RowRecCount.lean) bounds its support using the moments at infinity. [RowRecResidue](D7/RowRecResidue.lean) tests the next power of a linear factor after the leading diagonal cancellation. The remaining two-position and three-position possibilities are contradicted separately. The constant profile case is handled in §18 above.

## Sections 21–23 · active multiplicities and cancellations

The weak input in [RowRecPrefix](D7/RowRecPrefix.lean) is the monic multiset at widths at least three and the pooled reciprocal square sum at width two. When a profile has multiplicity exactly $h$, the corresponding vanishing argument first applies only to the initial positions of the combined support. Extension to every nonzero combined coordinate is used only with rank one. [RowRecBudget](D7/RowRecBudget.lean) obtains the two dimension bounds from injective maps on the actual arrays. [RowRecHigh](D7/RowRecHigh.lean) excludes orders at least five by a common-factor argument. At order two the credit for a residual triple is counted only on the chosen initial positions in [RowRecSecond](D7/RowRecSecond.lean).

Two flags must be retained at the distinguished size $p$. Activity on the longer side and activity after addition of the two changes are different predicates. The flag for the longer side survives even when the changes cancel. In particular, for $h=2$ and shorter length three, the shorter profile may contain just two copies of $p$ against two copies on the larger side. The latter also has two other groups of size three. [RowRecThreeCase](D7/RowRecThreeCase.lean) explicitly calls `Narrow.cancelled` in [RowRecQuad](D7/RowRecQuad.lean). This argument also allows the third short-side copy to be $p$. The cubic and quartic alternatives are eliminated by [RowRecLow](D7/RowRecLow.lean). The count permutation is lifted to actual distinct sizes in [RowRecAssign](D7/RowRecAssign.lean), avoiding any inference from equality of multiplicities to equality of sizes.

## Section 24 · closing the graph statement

[OneComplete](D7/OneComplete.lean) handles at least one zero centre, including matching number zero whenever a zero centre is present. [StatePositiveRecover](D7/StatePositiveRecover.lean) covers both positive centres. The disjunction is decided from the first tree alone. [Reconstruction](D7/Reconstruction.lean) first recovers the children, then the unoriented branch pool. The graph proof uses the equivalent child-pool criterion in [Comparison](D7/Comparison.lean). The only graph assumptions are that both graphs are finite trees, the first has diameter seven, and their ordinary chromatic symmetric functions agree.
