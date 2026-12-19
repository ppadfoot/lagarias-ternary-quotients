# Integer quotients of ternary Cantor numbers: linear growth and oscillation in Lagarias's Problem 1.10

**Timofei Iuzhakov** · Research preprint · **v4.0.0** · 19 December 2026 · [Contact](mailto:yuzhakovtimofei@gmail.com)

[**Read the paper (PDF, 22 pages)**](ternary-cantor-quotients-v4.pdf) · [DOI 10.5281/zenodo.25409432](https://doi.org/10.5281/zenodo.25409432) · [Article and abstract](https://ppadfoot.github.io/lagarias-ternary-quotients/) · [LaTeX](ternary_cantor_quotients.tex) · [Python checks](checks/) · [Verification log](verification.txt) · [BibTeX](CITATION.bib) · [Author website](https://ppadfoot.github.io/)

**Which positive integers are quotients of two sums of distinct powers of three?** The number up to $X$ grows linearly. Their proportion has no limit. This gives the order of growth in [Problem 1.10 of Jeffrey C. Lagarias, *Ternary expansions of powers of 2*](https://doi.org/10.1112/jlms/jdn080), numbered Problem 1 in the [arXiv version](https://arxiv.org/abs/math/0512006).

## The counting theorem

Let $\mathcal D$ be the nonnegative integers with ternary digits in $\{0,1\}$. Define $M_C(X)$ to count positive integers $M\le X$ for which $N,MN\in\mathcal D$ for some positive integer $N$. Count each multiplier only once. Using digits $0$ and $2$ instead gives the same quotients, since the common factor of two cancels.

$$
\frac X8\le M_C(X)\le \frac{5X}{12}+O\!\left(\log^2(2X)\right).
$$

For $f(X)=M_C(X)/X$, Theorem 1.1 gives

$$
\limsup_{X\to\infty} f(X)-\liminf_{X\to\infty} f(X)\ge\frac{1}{12}.
$$

The set therefore has positive lower density and no natural density. The exact values of both limits remain open in this paper.

## Where the oscillation comes from

For $Q=3^k$ the interval from $Q$ to $3Q$ has three parts.

| Multiplier | Result |
| --- | --- |
| $Q\le M<3Q/2$ | A witness exists exactly when the least significant nonzero ternary digit of $M$ is 1. |
| $3Q/2\le M\le 2Q$ | There are no quotients. |
| $2Q<M<3Q$ | The same digit test is necessary. It misses exceptions, including 601. |

The criterion in the first interval follows from a balance between two partitions of reachable words in the ternary multiplication graph. The count in that interval is exactly $(Q+2k+3)/4$. Together with the gap, it forces the following identity regardless of what happens in the third part.

$$
f(3Q/2)-\frac{f(Q)+2f(2Q)}3=\frac{Q+2k-1}{12Q}.
$$

![Cumulative count beginning at 81, with a plateau at 23 across the gap from 121.5 to 162](count.svg)

For $Q=81$ the counter starts at zero just before 81 and reaches 63 by 242. The highlighted gap accounts for the flat segment at 23. The graph uses the carry search in [first_interval.py](checks/first_interval.py).

## Finite witnesses, 3-adic intersections and polynomial identities

- **Sections 4–5.** The integers $621\cdot3^{4k}-20$ for $k\ge0$ have no finite witness. Each lies outside the two elementary obstructions, and its 3-adic Cantor intersection $C(1,M)$ has positive Hausdorff dimension. See [Bai, Meleshko, Riasat and Shallit](https://arxiv.org/abs/2202.13694) and [OEIS A339636](https://oeis.org/A339636).
- **Section 6.** A representation $P(3)=M Q(3)$ by nonzero 0/1 polynomials is universal if $Q$ divides $P$ in $\mathbb Z[t]$. Otherwise it is local. For $M=3^n+3^k-2$ with $n>k\ge1$, only universal representations occur for $k=1$. For $k\ge2$ only local ones occur if $n<2k$, and both types occur if $n\ge2k$.
- **Section 7.** Every representation of 289 is universal, with common quotient $1-t^2-t^3+t^4+t^5$. This addresses the question for 289 in [Anders, Dawsey, Reznick and Sisneros-Thiry, arXiv v1](https://arxiv.org/abs/2308.07252v1).

The [related paper on 3-adic exceptional sets](https://github.com/ppadfoot/lagarias-zero-dimension) supplies the asymptotic used only in Section 3.4 for comparison with Lagarias's Problem 1.11. The main counting theorem is independent of it. [Erdős Problem 406](https://www.erdosproblems.com/406) asks about powers of two themselves. Allowing an arbitrary denominator leaves that question open.

## Reproduce the checks

Use Python 3.10 or later with its standard library. Run the following in the directory containing the source. The program runs each check in a temporary directory with assertions enabled.

~~~sh
python3 run_checks.py
~~~

The carry-only search tests 44,291 integers across ten first intervals. It checks the global counting identities through 6,560. The remaining scripts verify the reverse carry certificate, return cycles, polynomial constructions and the certificate for 289. The parameter tests include 6,972 pairs with both types and 83 boundary cases among them. Finite tests supplement the proofs for arbitrary parameters. The paper has no claim of formal verification.

Compile the self-contained source with a standard TeX Live installation including Latin Modern, the AMS packages, mathtools and microtype. Run pdfLaTeX twice to resolve cross-references, then repeat if requested.

~~~sh
pdflatex -halt-on-error ternary_cantor_quotients.tex
pdflatex -halt-on-error ternary_cantor_quotients.tex
~~~

[Source archive](https://ppadfoot.github.io/lagarias-ternary-quotients/ternary-cantor-quotients-v4-sources.zip) · [SHA-256 checksums](SHA256SUMS) · [Citation file](CITATION.cff)

## Lean formalization

The [`lean/`](lean/) directory contains a Lean 4 / Mathlib formalization of every numbered result of the paper. It includes the finite certificates, the Hausdorff dimension bounds in $\mathbb Z_3$, the counting asymptotics and the polynomial classification. The proofs contain no `sorry` and use only Lean's standard axioms. The only result taken from outside is the asymptotic $M_H(X)=X/2+o(X)$ used in Section 3.4. It enters as an explicit hypothesis of those comparison statements. [`lean/README.md`](lean/README.md) maps each statement of the paper to its Lean theorem.

~~~sh
cd lean
lake exe cache get
lake build
~~~

## Revision history and citation

[Version 3.0.0](https://github.com/ppadfoot/ternary-cantor-quotients/releases/tag/v3.0.0) proved a power lower bound with exponent about 0.69173. Version 4 proves linear growth, exhibits the oscillation and gives the two-parameter classification. It retains the exceptional family, its dimension estimate, the constructions for consecutive exponents and the result for 289. [Versions 1–3](https://github.com/ppadfoot/ternary-cantor-quotients/releases) remain available. Please cite this revision as follows.

~~~bibtex
@unpublished{iuzhakov2026cantorquotients,
  author  = {Iuzhakov, Timofei},
  title   = {Integer quotients of ternary {Cantor} numbers: linear growth and oscillation in {Lagarias}'s {Problem 1.10}},
  year    = {2026},
  month   = dec,
  note    = {Preprint, version 4.0.0, 19 December 2026},
  doi     = {10.5281/zenodo.25409432},
  url     = {https://doi.org/10.5281/zenodo.25409432},
  keywords = {Cantor integers, ternary expansions, natural density, 3-adic Cantor set}
}
~~~

The author used ChatGPT and Codex for mathematical exploration, proof development, editing, verification programs and internal review. This is a preprint. The AI reviews are internal and do not constitute independent external peer review.
