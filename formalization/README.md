# Integer quotients of ternary Cantor numbers

**Timofei Iuzhakov · Version 5.0.0, 20 December 2026 · Lean 4.19.0**

[Paper and DOI](https://doi.org/10.5281/zenodo.25440483) · [GitHub release](https://github.com/ppadfoot/lagarias-ternary-quotients/releases/tag/v5.0.0) · [Main theorems](Lagarias.lean) · [Theorem index](Index.md) · [Statements as printed by Lean](Statements.txt) · [Build log](Verification.txt)

This version gives a direct proof of positive-dimension density in addition to the integer results in [v4.0.0](https://doi.org/10.5281/zenodo.25409432). See the references in the PDF for the original questions, previous work on the exceptional family, digit forcing in the Left to Solve formalization, and the earlier density estimate. OpenAI ChatGPT and Codex assisted with the arguments, implementation and internal checks.

## Start with the statements

Open [Lagarias.lean](Lagarias.lean). The finite count `MC X` uses ordinary base-three digits of a **positive** integer and its product with the multiplier. The second count `MH X` uses `0 < dimH (padicSet m)` on Mathlib's 3-adic integers. Both count each positive multiplier up to the natural floor of X once.

* `Cantor.Lagarias.problem_1_10` proves the real bounds with explicit logarithmic error and an oscillation of at least 1/12.
* `Cantor.Lagarias.problem_1_11` proves that MH(X)/X tends to 1/2 without any density assumption.
* `Cantor.Lagarias.comparison` gives the lower gaps 1/12 and 3/16 and the oscillation of at least 1/6 for MC(X)/MH(X).
* `Cantor.Delay.three_tests` in [ZeroCut.lean](ZeroCut.lean) connects a zero block in some normalized real input, return paths at zero and return paths at an arbitrary reachable state. The latter characterize positive dimension. `family_three_tests` separates the tests for every multiplier 621 · 81^k − 20.

## Reproduce the checks

Use Lean 4.19.0 from `lean-toolchain`. Run commands from the directory containing this file.

### Integer core with just Std

```sh
lean --trust=0 standalone/Lagarias110.lean
```

This single file contains the eight modules of the integer proof plus checks of 13 declarations. Its final `Cantor.problem_1_10` gives integer tail estimates and separated ratios with denominators cleared. The real-variable formulation is in `Cantor.Lagarias.problem_1_10`. Keep the standalone copy separate from the modular version, since they declare the same constants.

### Full project

Use Lean with Lake and a Mathlib v4.19.0 cache. The manifest pins Mathlib to `c44e0c8ee63ca166450922a373c7409c5d26b00b`. A fresh setup with network access can use

```sh
lake exe cache get
python3 verify.py -j 3
```

With an existing checkout of Mathlib v4.19.0 containing its compiled dependencies, the direct command is

```sh
python3 verify.py --mathlib /absolute/path/to/mathlib4 -j 3
```

The direct command was tested on Linux with a local Mathlib v4.19.0 cache. Use `-j 1` on machines with less memory. The script uses the Python standard library. It checks SHA-256 digests if present, copies the Lean sources to an empty temporary directory and compiles every local dependency in order. It loads the full project with `--trust=0`, checks the declarations, compares the printed statements and axiom lists to the reference outputs, then checks the standalone file with no Mathlib search path. On a modified working copy, move `SHA256SUMS` aside first. The reference checks will still detect changes to the chosen statements.

For editor use, the conventional Lake workflow after fetching the cache is

```sh
lake build
lake env lean --trust=0 AuditAll.lean
lake env lean Audit.lean
lake env lean Statements.lean
```

[AuditAll.lean](AuditAll.lean) follows the axiom dependencies of all local theorem declarations in the 73 modules imported via [TernaryProof.lean](TernaryProof.lean), including private declarations and automatically generated lemmas. The only permitted axioms are `propext`, `Quot.sound` and `Classical.choice`. The raw count in [All-declarations.txt](All-declarations.txt) includes generated lemmas. [Audit.lean](Audit.lean) checks a hand-picked list of 141 named declarations. [Axioms.txt](Axioms.txt) and [Statements.txt](Statements.txt) are the corresponding Lean output. The 13 standalone checks duplicate the initial part of that list. See [Index.md](Index.md) for links to the sources.

## Where the proof lives

| Paper | Formal construction | Entry points |
| --- | --- | --- |
| §§1–2 | A label attached to a carry, the inequality 3d ≥ 2c, strict growth until label 1 is reached | [Cone](Cone.lean), [Balance](Balance.lean), [Band](Band.lean) |
| §3 | Exact envelope, scale bounds, three points, real limits and losses at both endpoints | [Main](Main.lean), [Upper](Upper.lean), [LimitsComplete](LimitsComplete.lean), [LimitsEnvelope](LimitsEnvelope.lean) |
| §4 | Return paths, symbolic coding, cylinder covers, intrinsic metric and 3-adic evaluation | [Dichotomy](Dichotomy.lean), [MetricCriterion](MetricCriterion.lean), [MetricPadic](MetricPadic.lean), [MetricExact](MetricExact.lean) |
| §§4–5 | Reverse carries, real pairs and the exceptional family | [RealTrace](RealTrace.lean), [ZeroCut](ZeroCut.lean), [Returns](Returns.lean), [LimitsShifts](LimitsShifts.lean), [ShiftFacts](ShiftFacts.lean), [FourCycle](FourCycle.lean) |
| §6 | Coefficients and finite convolution for the two-exponent problem, column carries for 289 | [TwoExponents](TwoExponents.lean), [Classification](Classification.lean), [Types](Types.lean), [Polynomial](Polynomial.lean), [PolyBridge](PolyBridge.lean) |
| §7.1 | Period bound, harmonic losses and separation of reduced fractions | [Order](Order.lean), [LossEffective](LossEffective.lean), [LossSeries](LossSeries.lean) |
| §§7.2–7.3 | Sign argument, finite sieve, forced cycles and density recurrence | [Residue](Residue.lean), [SieveLift](SieveLift.lean), [SieveSquarefree](SieveSquarefree.lean), [ClosedWalk](ClosedWalk.lean), [DensityUnit](DensityUnit.lean), [DensityLift](DensityLift.lean) |
| Examples | 34, 52, 289, 601 and the first cutoff | [Examples](Examples.lean) |

## Scope

The positive-dimensional compact subsystem has an exact dimension and critical measure. These give a lower bound for the full intersection. A real pair is specified by nonnegative numbers whose ternary truncations have only digits 0 and 1. Its zero block is defined by a truncation equality. The polynomial results use finite coefficient sequences with convolution and lists with zero padding. The equivalences in PolyBridge transfer them to actual integer polynomials in Mathlib.

Further explicit statements in the audited list include `Cantor.slope_sharp` (least possible slope for all the initial pairs), `Cantor.sporadic_shift` (invariance in both directions), `Cantor.Walk.padic_fixed_returns` (the measured set is the range of all concatenations for three given words), `CantorPoly.classification`, `CantorPoly.universal289` and `Cantor.Delay.family_reverse_cycle` (all four inaccessible carries for every member of the family).

The proof of density is qualitative. The explicit estimate for the reciprocal tail of exceptional denominators has a very large threshold. The project establishes neither zero density of all sporadic failures of the finite test nor Erdős problem 406. The paper can be built with pdfLaTeX by running it three times on the LaTeX source in the repository root.

