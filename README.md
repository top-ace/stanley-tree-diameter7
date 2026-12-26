<h1 align="center">Trees of diameter seven are determined<br>by their chromatic symmetric functions</h1>

<p align="center">
  <strong>Shuhao Yan</strong> · Nankai University, Tianjin, China<br>
  December 26, 2026 · v1.0.0
</p>

<p align="center">
  <a href="https://doi.org/10.5281/zenodo.25647819"><img src="https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25647819-007EC6?style=flat-square&logo=zenodo&logoColor=white" alt="DOI · 10.5281/zenodo.25647819"></a>
  <a href="main.pdf"><img src="assets/pdf.svg" alt="Preprint PDF · 74 pages"></a>
  <a href="CITATION.cff"><img src="assets/version.svg" alt="Release · v1.0.0"></a>
  <a href="https://orcid.org/0009-0002-6707-6889"><img src="assets/orcid.svg" alt="ORCID · 0009-0002-6707-6889"></a><br>
  <a href="lean/README.md"><img src="assets/lean.svg" alt="Lean 4.36 · 74 Modules / 542 Theorems Verified (0 sorry)"></a>
  <a href="code/README.md"><img src="assets/python.svg" alt="Python · 14/14 Checks"></a><br>
  <a href="https://creativecommons.org/licenses/by/4.0/"><img src="assets/paper-license.svg" alt="Paper · CC BY 4.0"></a>
  <a href="LICENSE"><img src="assets/code-license.svg" alt="Code · MIT"></a>
</p>

<p align="center">
  <a href="https://doi.org/10.5281/zenodo.25647819"><strong>Zenodo v1.0.0</strong></a> ·
  <a href="https://doi.org/10.5281/zenodo.25647818">All versions</a> ·
  <a href="main.pdf"><strong>Read the paper</strong></a> ·
  <a href="main.tex">LaTeX source</a> ·
  <a href="code/README.md">Python checks</a> ·
  <a href="lean/README.md">Lean proofs</a> ·
  <a href="#citation">BibTeX</a>
</p>

## Main Theorem

> Let $T$ be a finite tree of diameter seven and let $T'$ be any finite tree.
> If their ordinary chromatic symmetric functions agree, then $T$ and $T'$ are isomorphic.

$$
\mathrm{diam}(T)=7,\qquad \mathcal{X}_T=\mathcal{X}_{T'} \quad\Longrightarrow\quad T\cong T'.
$$

Diameter is measured in edges. There is no diameter assumption on the second tree
and no restriction on order, degree or branch multiplicity. The proof in the
[preprint](main.pdf) is independent of the finite computations.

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
| [25](sections/25_checks.tex) | Reproduce finite tests and identify exactly which deductions have been formalized. |

## What Lean verifies

**74 proof modules · 542 lemmas and theorems · 0 sorry.** The checker reports
the axiom dependencies of every named result and replays each proof module
in the Lean kernel. The tally covers the formal supplement.

| Statement | Scope |
| :--- | :--- |
| [Diameter-seven reduction](lean/D7/Diameter.lean) | For two finite trees with equal chromatic symmetric functions, if the first has diameter seven, the second does too. Both radii are four. Isomorphism is equivalent to equality of the unassigned rooted branch multisets. |
| [Allocation at an edge](lean/D7/CentralEdge.lean) | Given the unassigned multiset and the invariant, recover the allocation up to reversal and obtain an isomorphism preserving the distinguished edge. |
| [Marked partitions](lean/D7/Marked.lean) and [multiplicity](lean/D7/ReadMoment.lean) | Prove the common initial term and the multiplicity test on the normalized forms. Further modules check selected algebraic eliminations and counting bounds. |
| Recovery of the unassigned multiset | **Proved in the paper.** The complete classification deriving this multiset from the invariant has not been formalized. |

The [formalization guide](lean/README.md) gives the exact inputs, module
map and pinned Mathlib revision. The [verification guide](code/README.md)
details the independent polynomial calculations and finite tests.

## Reproduce the results

Run from the repository root or the unpacked combined source archive.
Building the paper from the archive produces `main.pdf`.

**Run all three checks in one command.** On a Unix-like system with Tectonic
0.17.0, Python 3.10 or later, Lean 4.36.0 and their resources in place, run

```sh
SOURCE_DATE_EPOCH=1798243200 tectonic -C --untrusted main.tex && \
  python3 -I -S -B code/verify.py --extended && \
  (cd lean && LEAN_NUM_THREADS=4 python3 -I -S -B check.py)
```

The TeX command uses cached resources only. The first Lean build needs the
pinned toolchain and Mathlib dependencies. To prepare them when absent, run
`(cd lean && LEAN_NUM_THREADS=4 lake build D7)`. The Python checks use only
the standard library and can be run independently.

| Check | Command from the repository root | Verified result |
| :--- | :--- | :--- |
| Paper | `tectonic -C --untrusted main.tex` | 74 pages, no warnings |
| Python | `python3 -I -S -B code/verify.py` | 14 groups, 18,208 trees through order 17 |
| Extended Python | `python3 -I -S -B code/verify.py --extended` | 14 groups, 753,713 trees through order 22 |
| Lean | `(cd lean && LEAN_NUM_THREADS=4 python3 -I -S -B check.py)` | 542 declarations, 74 modules replayed |

The extended run enumerates every unlabelled diameter-seven tree through
order 22. For orders 8 through 14 it also visits all 8,644,480 edge subsets.
The two bounds refer to different tests.

## Citation

[CITATION.cff](CITATION.cff) provides the citation metadata for this version.

```bibtex
@misc{YanDiameterSeven2026,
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

- **Version 1.0.0 DOI:** [10.5281/zenodo.25647819](https://doi.org/10.5281/zenodo.25647819)
- **All-versions Concept DOI:** [10.5281/zenodo.25647818](https://doi.org/10.5281/zenodo.25647818)

## Companion preprints

- [Reconstructing trees with at least three edges of maximum split size](https://github.com/top-ace/stanley-tree-m3) · v3.0.0 (100% Lean 4.36 verified) · [Zenodo DOI 10.5281/zenodo.25651282](https://doi.org/10.5281/zenodo.25651282)
- [Four structural reductions for the chromatic symmetric function of a tree](https://github.com/top-ace/stanley-tree-reductions) · v1.0.0 · [Zenodo DOI 10.5281/zenodo.25647288](https://doi.org/10.5281/zenodo.25647288)

## License and contact

The paper, LaTeX sources, README files and illustrations are licensed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The original
[Python](code/LICENSE) and [Lean](lean/LICENSE) code is licensed under MIT.
The adapted [EdgeSplit proof](lean/D7/EdgeSplit.lean) retains its
[Apache-2.0 license](lean/LICENSE-EdgeSplit.txt). See the [license notice](LICENSE).

**Shuhao Yan** · Nankai University, Tianjin, China  
[ORCID 0009-0002-6707-6889](https://orcid.org/0009-0002-6707-6889) ·
[topaace@gmail.com](mailto:topaace@gmail.com) ·
[2612088@mail.nankai.edu.cn](mailto:2612088@mail.nankai.edu.cn)
