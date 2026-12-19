# Lean 4 formalization

This directory contains a Lean 4 / Mathlib formalization of the results of
*Integer quotients of ternary Cantor numbers: linear growth and oscillation in Lagarias's
Problem 1.10* (v4.0.0). Every numbered result of the paper is stated and proved here. The proofs
contain no `sorry` and use no axioms beyond Lean's standard three (`propext`,
`Classical.choice`, `Quot.sound`). `Audit.lean` prints the axioms of every main theorem.

One external input remains. Section 3.4 of the paper uses the asymptotic
$M_H(X)=X/2+o(X)$ from a separate paper, only for a comparison. That asymptotic is **not**
formalized here. It appears as an explicit hypothesis `hMH` of the Section 3.4 theorems. The
same holds for the conditional remark of Section 8, whose hypothesis $S(X)=o(X)$ is the
paper's own open question.

## Build

You need [elan](https://github.com/leanprover/elan). The toolchain is pinned in
`lean-toolchain` (Lean `v4.37.1`), and Mathlib is pinned to tag `v4.37.1` in `lake-manifest.json`.

~~~sh
cd lean
lake exe cache get      # download the prebuilt Mathlib
lake build              # check the whole formalization
lake env lean Audit.lean   # print the axioms of the main theorems
~~~

## Definitions

| Paper | Lean (`namespace TernaryQuotients`) |
| --- | --- |
| $\mathcal D$, integers with ternary digits in $\{0,1\}$ | `D : Set ℕ`, via the digit `tdig n i = n / 3^i % 3` |
| $\mathcal V$, multipliers $M>0$ with $N,MN\in\mathcal D$ for some $N>0$ | `V : Set ℕ` |
| $\ell(M)$, least significant nonzero ternary digit | `low3 : ℕ → ℕ` |
| $\mathcal O_3$, $\mathcal O_\infty$, $\mathcal F$ | `O3`, `Oinf`, `F` |
| $M_C(X)$, $S(X)$, $f(X)=M_C(X)/X$ | `MC X`, `SF X`, `ratio X` (counts over $[1,\lfloor X\rfloor]$) |
| $A(n)$, $u(n)$ | `A n`, `u n` |
| $\Sigma\subset\mathbb Z_3$, $C(1,M)$, $\mathcal H$ | `Sigma3`, `C1 M`, `Hset` (Hausdorff dimension `dimH` on `ℤ_[3]`) |
| $M_k=621\cdot3^{4k}-20$, $T_j$, $V$ | `Mk k`, `T j`, `Vr k` |
| the certificate $\mathcal S_m$ (Table 1) | `Cert k` (inductive predicate) and `certSet k` (explicit `Finset`) |
| Table 3 ($k=0$) | `cert0` |
| $(m_k,L_k)$ and $3^{-m d}+3^{-L d}$ | `mK k`, `LK k`, `rootFn m L d` |
| 0/1 polynomials, $P(3)=MQ(3)$, universal and local | `IsDigitPoly`, `IsRep M P Q`, `IsUniversal`, `IsLocal` |
| $M_{n,k}=3^n+3^k-2$, $G=1-t+t^k+t^n$ | `Mnk n k`, `Gpoly n k` |
| $M_H(X)$ | `MH X` |

`Sigma3` is defined through residues modulo $3^n$. `mem_Sigma3_iff_series` proves that it is
exactly the set of series $\sum a_j3^j$ with $a_j\in\{0,1\}$, as in the paper.

## Map of results

| Paper | Lean | File |
| --- | --- | --- |
| (1.3) range of a quotient, $\tfrac23\,3^e<M<\tfrac32\,3^e$ | `range_of_mem_V`, `not_mem_V_of_gap` | `Range.lean` |
| Theorem 1.1, lower bound $X/8\le M_C(X)$ | `MC_lower` | `Counting.lean` |
| Theorem 1.1, upper bound $5X/12+O(\log^2 2X)$ | `MC_upper` (explicit error $(\log_3X+2)^2$), `MC_upper_bigO` | `Counting.lean` |
| Theorem 1.1, oscillation (1.2) | `oscillation` | `Counting.lean` |
| Theorem 1.1, positive lower density, no density | `liminf_ratio_ge` ($\ge 1/8$), `no_density` | `Counting.lean` |
| Theorem 1.2, first interval | `mem_V_iff_low3_of_first_interval` | `FirstInterval.lean` |
| Theorem 1.2, short witness $N\equiv1$, $N<3^{2^k-1}$ | `exists_short_witness_of_first_interval` | `FirstInterval.lean` |
| Example $34\cdot31=1054$ | `example` at the end of the file | `FirstInterval.lean` |
| Theorem 1.3, $M_k\in\mathcal F$, infinitely many coprime to 3 | `Mk_mem_F`, `F_coprime_infinite` | `Family.lean` |
| Lemma 2.1, carry interval | `window` (with `word_mem`) | `FirstInterval.lean` |
| Lemma 2.2, balance | `balance`, `balance_eq` | `FirstInterval.lean` |
| Proposition 2.3, forcing a witness | `exists_state_carry_mem_D` | `FirstInterval.lean` |
| $2A(n)=n+u(n)$ | `two_mul_A` | `Counting.lean` |
| Proposition 3.1, count in a first interval | `cnt_first_interval`, `card_first_interval` | `Counting.lean` |
| Proposition 3.2, exact identity for $M_C+S$ | `cnt_V_add_F_eq` | `Counting.lean` |
| Proposition 3.2, envelope $G(t)$ | `MC_add_SF_envelope`, `envelope_le` | `Counting.lean` |
| Three-point identity | `three_point_identity` | `Counting.lean` |
| Section 3.4, a witness gives positive dimension $(\log_32)/r$ | `dimH_of_witness`, `V_subset_H` | `FamilyDimension.lean` |
| Section 3.4, comparison (hypothesis $M_H(X)=X/2+o(X)$) | `comparison_liminf`, `comparison_liminf_two_pow`, `ratioH_sub_tendsto`, `ratioH_oscillation` | `Comparison.lean` |
| Lemma 4.1, carry bounds | `carry_mem` | `Family.lean` |
| Lemma 4.2, predecessor-closed sets exclude witnesses | `not_mem_V_of_predClosed` | `Family.lean` |
| Inverse transitions (predecessors) | `predOf` | `Family.lean` |
| Proposition 4.3, closure, $(0,-1)\in\mathcal S$, $(0,0)\notin\mathcal S$ | `cert_closed`, `cert_mem`, `cert_not_mem` | `Family.lean` |
| Proposition 4.3, cardinality $38k+50$ | `card_certSet`, `cert_ncard` | `CertCard.lean` |
| Table 3, the 65-state certificate for $k=0$ | `cert0_closed`, `card_cert0` | `Family.lean` |
| Theorem 5.1, root $d_k$ exists and is unique | `exists_unique_root` | `FamilyDimension.lean` |
| Theorem 5.1, compact $K\subseteq C(1,M_k)$ with $\dim_H K=d_k$ | `family_subsystem` | `FamilyDimension.lean` |
| Theorem 5.1, $M_k\in\mathcal H\setminus\mathcal V$ | `Mk_mem_H_diff_V` | `FamilyDimension.lean` |
| Theorem 5.1, $d_k\ge\log_3\vartheta/m_k$, equality for $k=0$, strict for $k\ge1$ | `family_theta` | `FamilyDimension.lean` |
| Lemma 5.2, an integer identity certifies a path | `path_of_identity` | `Dimension.lean` |
| Sections 5.3–5.4, reachable carry and the two return cycles | `tw0`, `tw1`, `twk` (structures `TwoWord`) | `FamilyDimension.lean` |
| Section 5.5, dimension of a two-word return system | `TwoWord.exists_compact_dimH` (upper bound `dimH_le`, lower bound `le_dimH`) | `Dimension.lean` |
| Corollary 5.3, $3^rM_k\in\mathcal F\cap(\mathcal H\setminus\mathcal V)$, all distinct | `pow_mul_Mk_mem`, `pow_mul_Mk_injective`, `Lift_subset` | `FamilyDimension.lean`, `LiftCount.lean` |
| Corollary 5.3, count $(\log_3X)^2/8+O(\log 2X)$ | `LC_asymptotic` | `LiftCount.lean` |
| Theorem 6.1, classification of representation types | `types_classification` | `Polynomials.lean` |
| Lemma 6.2 | `X_pow_dvd_sub` (a), `universal_eq_G` (b) | `Polynomials.lean` |
| Theorem 6.3, explicit local witnesses for $4\cdot3^k-2$ | `local_family` | `LocalFamily.lean` |
| Theorem 7.1, every representation of 289 is universal | `rep_289`, `rep_289_universal`, `no_local_289` | `Q289.lean` |
| Lemma 7.2, polynomial potential certificate | `potential_certificate` | `Q289.lean` |
| Section 8, $G(2)=5/16$ bounds $\liminf f$, $\max G=5/12$ bounds $\limsup f$ | `liminf_ratio_le`, `limsup_ratio_le` | `Remaining.lean` |
| Section 8, if $S(X)=o(X)$ then the limits are $5/16$ and $5/12$ | `limits_of_S_small` | `Remaining.lean` |

## Notes on the formal statements

- Asymptotic statements are stated with explicit constants or as `liminf`/`limsup` over
  `Filter.atTop` on `ℝ`. For example, `MC_upper` gives $M_C(X)\le 5X/12+(\log_3X+2)^2$ for
  all $X\ge1$, and `LC_asymptotic` gives
  $|N(X)-(\log_3X)^2/8|\le C\log(2X)$ for all $X\ge1$.
- Theorem 5.1 is formalized for the explicit two-word return systems of Sections 5.3–5.4. They
  are built as instances of the structure `TwoWord M`. Each instance records the two return
  words and the carry identities, and Lean checks these identities. The Hausdorff dimension is
  Mathlib's `dimH` for the 3-adic metric on `ℤ_[3]`.
- Theorem 6.3 is stated for $M=4\cdot3^k-2$, which is $M_{k+1,k}$. Locality is proved for
  $k\ge2$, matching the theorem.
- The finite certificates (Tables 1–3, the 289 potentials) are checked by `decide` on finite
  data. The parts that depend on $k$ are proved symbolically.

## Files

| File | Content |
| --- | --- |
| `Basic.lean` | digits, $\mathcal D$, $\mathcal V$, $\ell$, the obstruction sets, counting function `cnt` |
| `Range.lean` | (1.2) and the gap |
| `FirstInterval.lean` | Section 2 and Theorem 1.2 |
| `Counting.lean` | Section 3 and Theorem 1.1 |
| `Comparison.lean` | Section 3.4 (conditional) |
| `Family.lean` | Section 4 and Theorem 1.3 |
| `CertCard.lean` | cardinality in Proposition 4.3 |
| `Dimension.lean` | Lemma 5.2 and the dimension of two-word return systems in $\mathbb Z_3$ |
| `SigmaSeries.lean` | $\Sigma$ as series with digits 0 and 1 |
| `FamilyDimension.lean` | Theorem 5.1, Corollary 5.3 (membership) and Section 3.4 (witness ⇒ $\mathcal H$) |
| `LiftCount.lean` | Corollary 5.3 (count) |
| `Polynomials.lean` | Theorem 6.1 and Lemma 6.2 |
| `LocalFamily.lean` | Theorem 6.3 |
| `Q289.lean` | Section 7 |
| `Remaining.lean` | Section 8 and the extreme values of $G$ |

The formalization was produced with Claude (Anthropic). Correctness rests on the Lean kernel
check. To review fidelity, read the statements in the table above against the paper.
