# YMLean: two Mathlib-only formalizations around 4D Yang–Mills

Lean 4 v4.35.0 · Mathlib v4.35.0 · no `sorry` · `#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound`.

Both files are self-contained and import only Mathlib. Neither proves a mass gap.

## 1. `YMLean/PhaseTomography.lean`: reading phases off local data

Namespace `PhaseTomography`. These are general measure and linear-algebra facts, written for the situation where a (possibly non-unique) infinite-volume limit is a mixture of phases with law μ.

| Theorem | Content |
|---|---|
| `covariance_rank_le` | A covariance built from a measure with finite support has rank < #support. Hence #supp μ ≥ 1 + rank K. |
| `hankel3_posSemidef`, `hankel3_det_nonneg` | The 3×3 moment (Hankel) matrix of a bounded observable is positive semidefinite. |
| `hankel3_det_eq_zero_iff`, `hankel3_det_eq_zero_iff_encard` | Under `IsOpenPosMeasure`: det H₃ = 0 iff the observable takes at most 2 values on the support. In other words, det H₃ > 0 iff there are at least 3 distinct readings. |
| `measure_eq_of_starSubalgebra` | Two finite measures on a compact metric space agreeing on a dense star-subalgebra of C(Ω, ℂ) are equal. |
| `measure_eq_of_mixed_moments` | If a family of continuous functions separates points, then the mixed moments of the family and its conjugates determine the measure (Stone–Weierstrass). |

This matches, in abstract form, the `Law` structure in an existing formal YM development: `separates` (the signature map is injective) plus `trains` (joint moments are reproduced as limits). The last theorem says those two properties pin down the phase measure.

## 2. `YMLean/MassGapTarget.lean`: a formal mass-gap target with negative controls

Namespace `YMGap`. A precise Lean statement of "has a mass gap" for an energy–momentum spectral measure, together with tests showing that the definition separates the right cases.

- **Definitions:** `GapAbove`, `HasMassGap`, `HasMassGapNT` (gap plus nontrivial spectrum), and per-phase vs. a.e. vs. uniform versions: `PerPhaseGap`, `AEPhaseGap`, `UniformGap`.
- **Controls:**
  - `massless_fails`, `masslessInvariant_fails`, `masslessTheory_fails`: massless spectra fail.
  - `massive_passes`, `massiveInvariant_passes`, `massiveTheory_passes`: massive spectra pass.
  - `vacuumOnly_hasMassGap` and `vacuumOnly_trivial`: a vacuum-only theory has a gap vacuously. This is why the `NT` variant is needed.
  - `phases_perPhase` and `phases_not_uniform`: a per-phase gap does not imply a uniform gap.
  - `uniform_imp_perPhase`: the converse direction.

Attribution: the basic geometric and Hilbert-space definitions (`Spacetime`, `time`, `spatial`, `forwardCone`, `minkowskiSquare`, `HilbertSpace`, `EnergyMomentumMeasure`) are adapted from the publicly released formal YM development's `Geometry.lean` and `Wightman.lean`. Check that project's license before redistributing.

## Build

```
lake exe cache get
lake build
```
