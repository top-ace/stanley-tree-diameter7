# Verification supplement for the diameter-seven manuscript

[Shuhao Yan](https://orcid.org/0009-0002-6707-6889) · Nankai University, Tianjin, China  
[Diameter-seven preprint](https://github.com/top-ace/stanley-tree-diameter7) · December 26, 2026 · v1.0.0

The programs use only Python 3.10 or later and its standard library.
They require no network connection, data files, compiled extension
packages, TeX installation, or computer algebra system. Run the following
commands from the directory containing `verify.py`. In the combined
source archive this directory is `code/`.

```sh
python -I -S -B verify.py
python -I -S -B verify.py --extended
python -I -S -B verify.py --only identities budgets shifts
python -I -S -B verify.py --only brute --extended
```

Use `python3` if that is the name of the interpreter. The runner
explicitly inserts its own directory into the module search path. The
flags disable user paths, site initialization and bytecode writes.
Assertions are essential. The runner rejects `-O` and `-OO`. An assertion
failure produces a traceback and a nonzero exit status. A complete
successful run ends with `Passed 14 verification groups.`

## Coverage

The two modes differ only in the final group. The default visits 18,208
trees through order 17, with all 313,216 edge masks through order 12.
The extended run visits 753,713 trees through order 22 and all 8,644,480
masks through order 14. Other groups include selected much larger trees.
No enumeration bound enters the theorem.

| Group | Manuscript | Independent check or finite test |
| --- | --- | --- |
| [trees](trees.py) | 2, 4 | Compare the open-root cut recursion with literal component partitions on all 2,048 edge subsets of a 12-vertex example. |
| [identities](identities.py) | 20, 23 | Expand the two resultants, general binomial remainder, three-column cancellation, four-column determinant, sum of squares, low-order remainders and the sextic-square obstruction over exact polynomial rings. A second certificate for the last obstruction uses an integer Bezout identity with constant 14,336. |
| [budgets](budgets.py) | 21–23 | Generate active and cancelling groups before polynomial elimination. The normalized counts for orders 2, 3, 4 are 11, 1, 7. Retain opposite changes even when their sum vanishes. |
| [shifts](shifts.py) | 5–7 | Enumerate marked set partitions and block types separately. Compare 9,773 grouped coefficients, 38,178 numerator increments and the leading terms, including scalars, on 1,280 rational basis vectors at six shifts. |
| [moments](moments.py) | 16 | Substitute independent moments into the unpruned tree, then impose the two hyperplanes in order. Test multiplicities 0 through 6, exceptional signs and the three descent operations. Verify 29,078 pole residues for 12,558 reduced rational functions by synthetic division. |
| [pools](pools.py) | 14, 17, 20–22 | Test 82,160 triples of size-two rows, their 298 ties, small multiplicities, a deficient pair of columns, the order-68 example, and 484,540 pairs of branch lists. |
| [layers](layers.py) | 17–18 | Compare both upper coefficients on original trees, test power-sum ties, order the residue images of 24,300 monomials, and check two-row recovery. |
| [forests](forests.py) | 2–4, 14 | Compare connected-subset counts with the edge formula. Classify weighted zero components independently by rooted encodings and check the formula with isolated zeros. |
| [transverse](transverse.py) | 6, 13–14, 19, 25 | Enumerate weighted paths, retain the signs in short-side identities, and reproduce the exact finite-field coefficients for the 27- and 182-vertex pairs. |
| [boundaries](boundaries.py) | 4, 8–11, 13 | Test the head inversion, vector residues and merged poles, degree table, vanishing coefficient and tied terms in the size filter. |
| [ratios](ratios.py) | 9–10 | Interpolate along tangents to a common root at 120 settings. Include repeated branches and a vanishing centre. Compare the transverse first variation and the ratio of the two highest coefficients. |
| [incidence](incidence.py) | 3, 12, 14–15, 17 | Recompute the cut-edge subtraction, edge derivative, repeated head type, highest moment of a uniform star, marked leaf and pole at a change of centre. |
| [operators](operators.py) | 5–7 | Compare the complete central-edge formula on 144 original trees, differences starting at orders 0–3, two simultaneous exchanges, 156 signed switches and 1,092 polynomial coefficient tests. |
| [brute](brute.py) | 2–3, 25 | Generate unordered pairs of rooted height-three halves. Check the counts by an Euler transform, evaluate the forest and colour recursions separately, and compare with literal cuts on smaller trees. |

[polynomial.py](polynomial.py) provides a sparse rational polynomial ring,
determinants and univariate operations. It has no external dependencies.

## Interpreting the checks

* The symbolic identities use integer or rational arithmetic. A finite
  list of exact evaluations tests only the listed inputs. The bound on
  the number of active sizes comes from the inequalities in the text.
* The cutoff test restores all block numerators at one index together.
  It uses ordinary lengths 0 through 5, labels 1 through 5, roots 1, 2, 4
  and shifts 1, 3, 9. Once the ordinary denominator is removed, two inputs
  with the same length and the same labels below the new index must give
  the same quotient by the new variable. The test compares 2,625 such
  pairs, of which 1,744 have nonzero quotient.
* The common initial term test uses lengths 0 through 6 and respective
  label and root bounds 9, 9, 7, 6, 5, 4, 3. For each length the same
  rational column operations are applied at shifts 1, 2, 3, 4, 7, 11.
  Distinct pivots give the result for every rational linear combination
  on that support. Higher indices can be set to zero in the expansion
  variables because the retained initial coefficient is nonzero.
* The prime modulus is 1,000,000,007. The first full-tree evaluation
  uses the three-colour substitution at $(X,V,Y,Z)=(3,5,7,11)$.
  The second uses independent component weights from a local generator
  initialized with seed 9017. All random generators have fixed seeds.
  Different evaluations certify inequality of the integer polynomials.
  Agreement at finitely many evaluations cannot certify equality in general.
* A branch is stored as a root label and a tuple of terminal labels.
  A positive branch with an empty tuple is a terminal adjacent to a centre.
  The tree constructor expands every original leaf and checks diameter
  directly. The cut recurrence uses the resulting rooted shape alone.

## Extended enumeration totals

| Order | Trees | Order | Trees | Order | Trees |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 8 | 1 | 13 | 334 | 18 | 21,990 |
| 9 | 3 | 14 | 850 | 19 | 46,108 |
| 10 | 14 | 15 | 2,010 | 20 | 94,912 |
| 11 | 42 | 16 | 4,625 | 21 | 191,562 |
| 12 | 128 | 17 | 10,201 | 22 | 380,933 |

The respective counts at zero-forest matching numbers 0, 1, 2 are
345,954, 345,712 and 62,047. The comparisons of restricted data in
the examples do not provide pairs of nonisomorphic trees with equal
chromatic symmetric functions.

## License

Copyright © 2026 Shuhao Yan. The Python code is available under the
[MIT License](LICENSE). This guide is licensed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
