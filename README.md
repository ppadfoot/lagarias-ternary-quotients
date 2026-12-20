# Integer quotients of ternary Cantor numbers: carry paths in Lagarias's Problems 1.10 and 1.11

Contact email: <yuzhakovtimofei@gmail.com>

**Timofei Iuzhakov** · Manuscript version **5.0.0** · 20 December 2026

[Article and abstract](https://zenodo.org/records/25440483) · [Archived preprint (DOI 10.5281/zenodo.25440483)](https://doi.org/10.5281/zenodo.25440483) · [Read the paper (PDF)](ternary-cantor-quotients-v5.pdf) · [LaTeX source](ternary_cantor_quotients.tex) · [Lean 4 proofs](formalization/Lagarias.lean) · [Download the formalization (ZIP)](https://github.com/ppadfoot/lagarias-ternary-quotients/releases/download/v5.0.0/lagarias-lean.zip) · [GitHub release](https://github.com/ppadfoot/lagarias-ternary-quotients/releases/tag/v5.0.0) · [BibTeX](CITATION.bib) · [Author website](https://ppadfoot.github.io/)

Which positive integers are quotients of two sums of distinct powers of three? And for which positive integers $M$ does the set of 3-adic integers $x$ for which both $x$ and $Mx$ have ternary digits in $\{0,1\}$ have positive Hausdorff dimension?

These are the two counting questions in Problems 1.10 and 1.11 of Jeffrey C. Lagarias, [*Ternary expansions of powers of 2*](https://doi.org/10.1112/jlms/jdn080). The two proportions behave differently.

## Main results

**Problem 1.10.** Let $C(X)$ count the integer quotients up to $X$, each counted once. For $X\geq 1$,

$$
\frac X8\leq C(X)\leq\frac{5X}{12}+O(\log^2(2X)),\qquad
\limsup_{X\to\infty}\frac{C(X)}X-\liminf_{X\to\infty}\frac{C(X)}X\geq\frac1{12}.
$$

The set has positive lower density and no natural density. For example, 23 integers from 81 through 121 are quotients. The next 41 integers contribute none. The same pattern recurs at every power of three.

![Number of quotients counted from 81 to each cutoff through 242. The count stays at 23 from 121 through 162.](count.svg)

**Problem 1.11.** Write $M_H(X)$ for the number of positive multipliers up to $X$ giving a 3-adic intersection of positive Hausdorff dimension. Then

$$
M_H(X)=\frac X2+o(X).
$$

**What connects them?** A finite witness gives a nontrivial return to zero in the graph of multiplication carries. Positive dimension requires two distinguishable return paths at some reachable state. The first test implies the second. For every $M=621\cdot81^k-20$ with $k\geq0$, beginning with 601, the second test succeeds and the first fails. See [the three tests](formalization/ZeroCut.lean).

## Formal verification in Lean 4

Start with [Lagarias.lean](formalization/Lagarias.lean). The statements use ordinary ternary digits and Mathlib’s Hausdorff dimension on the 3-adic integers. The [theorem index](formalization/Index.md) links 141 selected declarations to their source lines.

| Result | Lean declaration | Paper |
| --- | --- | --- |
| Linear bounds and oscillation | `problem_1_10` | Theorem 1.1 |
| Coincidence on the first interval | `first_interval` | §§1–4 |
| Density one half | `problem_1_11` | Theorem 7.5 |
| Gaps and relative oscillation | `comparison` | §7 |

The four declarations above are in `Cantor.Lagarias`. For the integer core alone, use Lean **4.19.0** with its standard library.

```sh
cd formalization
lean --trust=0 standalone/Lagarias110.lean
```

For the full proof, from `formalization/` with Lean **4.19.0** and the pinned Mathlib dependency, run

```sh
lake exe cache get
python3 verify.py -j 3
```

The verifier rebuilds 73 local modules in a clean directory, checks axiom dependencies of 1,931 theorem declarations including automatically generated lemmas, compares selected statements with the recorded output, and checks the standalone file. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.

[Build instructions](formalization/README.md) · [Standalone proof](formalization/standalone/Lagarias110.lean) · [Printed statements](formalization/Statements.txt) · [Verification log](verification.log) · [Release checksums](SHA256SUMS)

## Version history and scope

Version 5 proves the density used as an external input in [version 4](https://doi.org/10.5281/zenodo.25409432). The proof of the limit in Section 7 is qualitative. The earlier [Lean branch for version 4](https://github.com/ppadfoot/lagarias-ternary-quotients/tree/lean-formalization) assumes the density statement for its comparison. The [v5.0.0 formalization](https://github.com/ppadfoot/lagarias-ternary-quotients/tree/v5.0.0/formalization) proves it. The [Python checks](checks/README.md) and files marked v4 are retained for the earlier paper.

The exact lower and upper densities of the integer quotients remain open. The counting results here do not resolve Erdős problem 406.

## Citation

```bibtex
@unpublished{iuzhakov2026cantorquotients,
  author  = {Iuzhakov, Timofei},
  title   = {Integer quotients of ternary {Cantor} numbers: carry paths in {Lagarias}'s {Problems 1.10 and 1.11}},
  year    = {2026},
  month   = dec,
  note    = {Preprint, version 5.0.0, 20 December 2026},
  doi     = {10.5281/zenodo.25440483},
  url     = {https://doi.org/10.5281/zenodo.25440483},
  keywords = {Cantor integers, ternary expansions, natural density, 3-adic Cantor set, Lean 4}
}
```

[Zenodo](https://doi.org/10.5281/zenodo.25440483) · [Citation file](CITATION.cff) · [All versions](https://doi.org/10.5281/zenodo.25409431)

OpenAI ChatGPT and Codex assisted with the mathematical arguments, writing, Lean development and internal review. This is a preprint.
