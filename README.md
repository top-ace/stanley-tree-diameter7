<h1 align="center">Trees of diameter seven are determined<br>by their chromatic symmetric functions</h1>

<p align="center">
  <strong>Shuhao Yan</strong> · Nankai University, Tianjin, China<br>
  December 26, 2026 · v2.0.0
</p>

<p align="center">
  <a href="main.pdf"><img src="assets/pdf.svg" alt="Preprint PDF · 75 pages"></a>
  <a href="CITATION.cff"><img src="assets/version.svg" alt="Release · v2.0.0"></a>
  <a href="https://orcid.org/0009-0002-6707-6889"><img src="assets/orcid.svg" alt="ORCID · 0009-0002-6707-6889"></a><br>
  <a href="lean/D7/Reconstruction.lean"><img src="assets/lean.svg" alt="Lean 4.36 · 100% Verified (0 sorry, 746/746 leanchecker)"></a>
  <a href="code/README.md"><img src="assets/python.svg" alt="Python · 14/14 Checks"></a><br>
  <a href="https://doi.org/10.5281/zenodo.25647818"><img src="assets/concept.svg" alt="Concept DOI · 10.5281/zenodo.25647818"></a>
  <a href="https://creativecommons.org/licenses/by/4.0/"><img src="assets/paper-license.svg" alt="Paper · CC BY 4.0"></a>
  <a href="LICENSE"><img src="assets/code-license.svg" alt="Code · MIT"></a>
</p>

<p align="center">
  <a href="main.pdf"><strong>Read the paper</strong></a> ·
  <a href="lean/D7/Reconstruction.lean"><strong>Main theorem in Lean</strong></a> ·
  <a href="lean/PROGRESS.md">Verification record</a> ·
  <a href="main.tex">LaTeX</a> ·
  <a href="code/README.md">Python</a> ·
  <a href="#citation">Cite</a>
</p>

## Main Theorem

> Let $T$ be a finite tree of diameter seven and let $T'$ be any finite tree.
> If their ordinary chromatic symmetric functions agree, then $T$ and $T'$ are isomorphic.

$$
\mathrm{diam}(T)=7,\qquad \mathcal{X}_T=\mathcal{X}_{T'} \quad\Longrightarrow\quad T\cong T'.
$$

Diameter is measured in edges. The second tree has no prescribed diameter.
The theorem places no bound on the number of vertices, degrees or multiplicities.

## What changed in v2.0.0

- **The complete theorem is now formalized.** The first edition reduced graph
  isomorphism to equality of the unoriented branch multisets. The new
  [recovery proof](lean/D7/Reconstruction.lean) derives that equality from the
  ordinary invariant. It includes every matching number of the zero forest
  and the allocation of positive branches with repeated root labels.
- **Section 7 now treats the coincident index explicitly.** When $h=b+1$,
  the numerator of $z_b=Y_{b+1}/Y_b$ contains $Y_h$. Its contribution
  at the selected order vanishes. The [revised argument](sections/07_positive.tex)
  and [Lean projection](lean/D7/PoleMiddle.lean) give the same conclusion.
- **The verification record is reproducible.** [Section 25.2](sections/25_checks.tex)
  distinguishes the complete library from the dependencies of the main theorem.
  [Proof refinements](lean/REFINEMENTS.md) explain where Lean uses alternative
  intermediate arguments.

## The statement in Lean

[**`D7.diameter_seven`**](lean/D7/Reconstruction.lean) has the following type,
using Mathlib's `SimpleGraph`, tree predicate, diameter and graph isomorphism.

```lean
D7.diameter_seven :
  ∀ {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W},
    G.IsTree → H.IsTree → G.diam = 7 →
    D7.Trunk.OrdinaryCSFEq G H → Nonempty (G ≃g H)
```

[`OrdinaryCSFEq`](lean/D7/Comparison.lean) compares the integer polynomials
obtained by summing one monomial per proper colouring for every finite
palette. [Verify.lean](lean/Verify.lean) checks the same implication with the
two sums written out. The proof constructs the central edges and recovers
the diameter of the second tree.

| Verification | Result |
| :--- | ---: |
| Lean toolchain | 4.36.0 |
| Proof modules | 746 |
| Named lemmas and theorems | 5,779 |
| Lines in the proof modules | 70,489 |
| [Kernel replay](lean/logs/full-replay.log) | 746/746 |
| [Matching declaration records in two builds](lean/logs/compare-builds.log) | 13,197/13,197 |
| [Modules reached from the main theorem](lean/logs/proof-modules.tsv) | 709 |
| [Named results reached from the main theorem](lean/logs/proof-edges.tsv) | 5,312 |
| `sorry`, `admit`, `native_decide` in the proofs | 0 |
| Independent Python checks | 14/14 |

The [axiom reports](lean/logs/axioms.log) contain only `propext`,
`Classical.choice` and `Quot.sound`. The [formalization guide](lean/README.md)
explains how these checks work. The finite Python tests are independent
of the proof.

## How the proof works

Removing all leaves twice exposes the central edge of a double star.
In the example below each step removes every current leaf at once.
The orange edge stays fixed.

![A 19-vertex tree of diameter seven becomes a 10-vertex tree of diameter five and then a six-vertex double star of diameter three.](assets/pruning.svg)

Delete the two ends of that edge in the **original** tree. Each remaining
component is rooted at its former neighbour of the edge and has height at
most two. Which rooted branches occur, with what multiplicities? Which
end does each branch belong to?

The second question has a short answer. Once the multiset of branches is
known, the invariant determines the sum and product of two polynomials, one
for each side. Factoring them assigns the branches up to interchanging the
ends. Recovering the multiset takes most of the paper.

| Sections | Step in the reconstruction |
| :--- | :--- |
| [2–4](sections/02_tools.tex) | Read connected sets from edge subsets, prove allocation at an edge and extract the forest of vertices without original leaf neighbours. |
| [5–7](sections/05_partitions.tex) | Align the first surviving terms of marked partition sums and separate branches with repeated root labels. |
| [8–15](sections/08_centres.tex) | Distinguish the centre types and resolve the cases where the forest has matching number zero or one. |
| [16–19](sections/16_variable.tex) | Use independent moments to read multiplicities and recover missing coefficients, including the short-side cases. |
| [20–23](sections/20_equal.tex) | Compare equal size profiles and bound the multiplicities possible at the first difference between unequal profiles. |
| [24](sections/24_conclusion.tex) | Align the recovered lists and finish the proof by allocation at the central edge. |
| [25](sections/25_checks.tex) | Reproduce finite tests and document the complete Lean proof and its dependencies. |

## Reproduce the results

Run these commands from the repository root or the unpacked combined source.
The archive contains the same sources as the repository. Building the paper
produces `main.pdf`.

**Verify the recorded evidence first.** Only Python 3.10 or newer is needed.

```sh
python3 -BIS lean/verify_evidence.py
```

**Rebuild the paper, run the extended tests and replay the proof.** With
Tectonic 0.17.0, the TeX bundle, Lean 4.36.0 and the pinned Mathlib
dependencies in place, run

```sh
SOURCE_DATE_EPOCH=1798243200 tectonic -C --untrusted main.tex && \
  python3 -BIS code/verify.py --extended && \
  (cd lean && LEAN_NUM_THREADS=4 python3 -BIS check.py)
```

The TeX command uses cached resources only. For a first Lean installation,
see [dependency preparation](lean/README.md). The kernel checker replays one
local module at a time in its imported environment. The [Python suite](code/README.md)
uses only the standard library.

| Separate check | Command | Scope |
| :--- | :--- | :--- |
| Paper | `SOURCE_DATE_EPOCH=1798243200 tectonic -C --untrusted main.tex` | 75 pages, no warnings |
| Python | `python3 -BIS code/verify.py` | 18,208 trees through order 17 |
| Extended Python | `python3 -BIS code/verify.py --extended` | 753,713 trees through order 22 |
| Lean | `(cd lean && LEAN_NUM_THREADS=4 python3 -BIS check.py)` | All 746 proof modules |

The extended run visits every unlabelled diameter-seven tree through order 22.
It also checks all 8,644,480 edge subsets of the trees through order 14.

## Citation

[CITATION.cff](CITATION.cff) contains the preferred citation.

- **Version 2.0.0 DOI:** [10.5281/zenodo.25654164](https://doi.org/10.5281/zenodo.25654164)
- **All-versions Concept DOI:** [10.5281/zenodo.25647818](https://doi.org/10.5281/zenodo.25647818)

```bibtex
@misc{YanDiameterSeven2026v2,
  author    = {Shuhao Yan},
  title     = {Trees of diameter seven are determined by their chromatic symmetric functions},
  year      = {2026},
  month     = dec,
  version   = {2.0.0},
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.25654164},
  url       = {https://doi.org/10.5281/zenodo.25654164}
}
```

<details>
<summary>Archived v1.0.0 citation and BibTeX</summary>

The [first edition](https://doi.org/10.5281/zenodo.25647819) contains the
original 74-module Lean supplement.

```bibtex
@misc{YanDiameterSeven2026v1,
  author    = {Shuhao Yan},
  title     = {Trees of diameter seven are determined by their chromatic symmetric functions},
  year      = {2026},
  month     = dec,
  version   = {1.0.0},
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.25647819},
  url       = {https://doi.org/10.5281/zenodo.25647819}
}
```

</details>

## Companion preprints

| Paper | Edition | Zenodo DOI | Formal verification |
| :--- | :--- | :--- | :--- |
| [8] [Reconstructing trees with at least three edges of maximum split size](https://github.com/top-ace/stanley-tree-m3) | v3.0.0 (2026) | [10.5281/zenodo.25651282](https://doi.org/10.5281/zenodo.25651282) | 100% · Lean 4.36 |
| [9] [Four structural reductions for the chromatic symmetric function of a tree](https://github.com/top-ace/stanley-tree-reductions) | v1.0.0 (2026) | [10.5281/zenodo.25647288](https://doi.org/10.5281/zenodo.25647288) | 100% · Lean 4.36 |

## License and contact

The paper, LaTeX sources, documentation and illustrations are available under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The original
[Python](code/LICENSE) and [Lean](lean/LICENSE) code uses the MIT License.
The adapted [EdgeSplit proof](lean/D7/EdgeSplit.lean) retains its
[Apache-2.0 license](lean/LICENSE-EdgeSplit.txt). See [LICENSE](LICENSE).

**Shuhao Yan** · Nankai University, Tianjin, China  
[ORCID 0009-0002-6707-6889](https://orcid.org/0009-0002-6707-6889) ·
[topaace@gmail.com](mailto:topaace@gmail.com) ·
[2612088@mail.nankai.edu.cn](mailto:2612088@mail.nankai.edu.cn)
