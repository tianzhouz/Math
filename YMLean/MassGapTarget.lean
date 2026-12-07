/-
Agent E: formal mass-gap target + negative controls.

Standalone, Mathlib-only (Lean/Mathlib 4.35).  The definitions `Spacetime`,
`time`, `spatial`, `forwardCone`, `minkowskiSquare`, `HilbertSpace` and
`EnergyMomentumMeasure` are copied verbatim (modulo namespace) from
`ym1104/lean/YangMills/{Geometry,Wightman}.lean`; nothing else of the repo is
used.  The phase index is abstracted to an arbitrary type `ι` carrying the
`T.Character`/`T.phaseMeasure` role of `Reconstruction.Phases`.
-/
import Mathlib

set_option autoImplicit false
noncomputable section
open Classical

namespace YMGap

open MeasureTheory Set Function
open scoped InnerProductSpace

/-! ## Copied from the repo (Geometry.lean / Wightman.lean) -/

abbrev Axis := Fin 4
abbrev SpaceAxis := Fin 3
abbrev timeAxis : Axis := Fin.last 3
abbrev Spacetime := EuclideanSpace ℝ Axis
abbrev Space := EuclideanSpace ℝ SpaceAxis

def time (x : Spacetime) : ℝ := x timeAxis

def spatial (x : Spacetime) : Space :=
  WithLp.toLp 2 fun i ↦ x i.castSucc

def forwardCone : Set Spacetime := {x | ‖spatial x‖ ≤ time x}

def minkowskiSquare (x : Spacetime) : ℝ := time x ^ 2 - ‖spatial x‖ ^ 2

structure HilbertSpace where
  carrier : Type
  [normedAddCommGroup : NormedAddCommGroup carrier]
  [innerProductSpace : InnerProductSpace ℂ carrier]
  [completeSpace : CompleteSpace carrier]

attribute [instance] HilbertSpace.normedAddCommGroup
attribute [instance] HilbertSpace.innerProductSpace
attribute [instance] HilbertSpace.completeSpace

abbrev HilbertSpace.Operator (H : HilbertSpace) := H.carrier →L[ℂ] H.carrier

/-- Verbatim copy of `YangMills.EnergyMomentumMeasure`. -/
structure EnergyMomentumMeasure (H : HilbertSpace) where
  projection : Set Spacetime → H.Operator
  empty : projection ∅ = 0
  univ : projection Set.univ = ContinuousLinearMap.id ℂ _
  intersection {left right : Set Spacetime} :
    MeasurableSet left → MeasurableSet right →
      (projection left).comp (projection right) = projection (left ∩ right)
  selfAdjoint {region : Set Spacetime} :
    MeasurableSet region →
      (projection region).adjoint = projection region
  countablyAdditive (regions : ℕ → Set Spacetime)
      (measurable : ∀ i, MeasurableSet (regions i))
      (disjoint : Pairwise (Disjoint on regions)) (state : H.carrier) :
    HasSum (fun i ↦ projection (regions i) state)
      (projection (⋃ i, regions i) state)
  diagonal : H.carrier → Measure Spacetime
  finite (state : H.carrier) : IsFiniteMeasure (diagonal state)
  diagonalIdentity {region : Set Spacetime} (measurable : MeasurableSet region)
      (state : H.carrier) :
    ↑((diagonal state).real region) =
      inner ℂ state (projection region state)

/-! ## Candidate targets -/

/-- Momenta strictly below mass `Δ`, the origin removed.  (Spacelike momenta
are included; W0.positiveEnergy already kills them.)  Lightlike `p ≠ 0` lie in
here for every `Δ > 0`. -/
def belowMass (Δ : ℝ) : Set Spacetime := {p | p ≠ 0 ∧ minkowskiSquare p < Δ ^ 2}

/-- (A) Projection form: `E(belowMass Δ) = 0`.  Says nothing about the
vacuum; equals "gap on the orthogonal complement of the vacuum" ONLY together
with `W0.uniqueVacuum` (then `E {0}` is the vacuum projection). -/
def GapAbove {H : HilbertSpace} (E : EnergyMomentumMeasure H) (Δ : ℝ) : Prop :=
  E.projection (belowMass Δ) = 0

/-- (B) Orthogonal-complement form, phrased with the diagonal measures:
every vector orthogonal to `Ω` has no spectral weight with `p² < Δ²`
(origin INCLUDED).  This one also detects a degenerate vacuum. -/
def GapOrth {H : HilbertSpace} (E : EnergyMomentumMeasure H) (Ω : H.carrier)
    (Δ : ℝ) : Prop :=
  ∀ ψ : H.carrier, inner ℂ Ω ψ = 0 → E.diagonal ψ {p | minkowskiSquare p < Δ ^ 2} = 0

/-- Non-triviality: some spectral weight away from the origin. Without it the
vacuum-only theory has "gap = +∞" and passes every gap predicate. -/
def NontrivialSpectrum {H : HilbertSpace} (E : EnergyMomentumMeasure H) : Prop :=
  E.projection ({0}ᶜ) ≠ 0

def HasMassGap {H : HilbertSpace} (E : EnergyMomentumMeasure H) : Prop :=
  ∃ Δ : ℝ, 0 < Δ ∧ GapAbove E Δ

/-- Recommended per-theory target. -/
def HasMassGapNT {H : HilbertSpace} (E : EnergyMomentumMeasure H) : Prop :=
  HasMassGap E ∧ NontrivialSpectrum E

/-! ### Phase / subsequence quantifier variants.
`E i` is the energy–momentum measure of phase `i` (in the repo:
`((P.phaseTheory i).2).energyMomentum` for `P : Reconstruction.Phases T`). -/

section Phases
variable {ι : Type} (H : ι → HilbertSpace) (E : ∀ i, EnergyMomentumMeasure (H i))

def PerPhaseGap : Prop := ∀ i, HasMassGap (E i)
def AEPhaseGap [MeasurableSpace ι] (μ : Measure ι) : Prop := ∀ᵐ i ∂μ, HasMassGap (E i)
def UniformGap : Prop := ∃ Δ : ℝ, 0 < Δ ∧ ∀ i, GapAbove (E i) Δ

theorem uniform_imp_perPhase : UniformGap H E → PerPhaseGap H E := by
  rintro ⟨Δ, hΔ, h⟩ i
  exact ⟨Δ, hΔ, h i⟩

end Phases

/-- Subsequence quantifier order (`Existence.Realizes` is `∀ p increasing, ...`,
the limit depends on `p`): weak `∀ s ∃ Δ` vs strong `∃ Δ ∀ s`. -/
def GapEverySubseq {S ι : Type} (H : S → ι → HilbertSpace)
    (E : ∀ s i, EnergyMomentumMeasure (H s i)) : Prop :=
  ∀ s, UniformGap (H s) (E s)

def GapUniformSubseq {S ι : Type} (H : S → ι → HilbertSpace)
    (E : ∀ s i, EnergyMomentumMeasure (H s i)) : Prop :=
  ∃ Δ : ℝ, 0 < Δ ∧ ∀ s i, GapAbove (E s i) Δ

/-! ## Kinematics -/

/-- Build a 4-vector from spatial part `k` and energy `e` (time is the last axis). -/
def embed (k : Space) (e : ℝ) : Spacetime :=
  WithLp.toLp 2 (Fin.lastCases e (fun i ↦ k i))

@[simp] lemma time_embed (k : Space) (e : ℝ) : time (embed k e) = e := by
  simp [time, embed]

@[simp] lemma spatial_embed (k : Space) (e : ℝ) : spatial (embed k e) = k := by
  ext i; simp [spatial, embed]

lemma spacetime_ext {x y : Spacetime} (h1 : time x = time y)
    (h2 : spatial x = spatial y) : x = y := by
  ext a
  refine Fin.lastCases ?_ (fun i ↦ ?_) a
  · exact h1
  · exact congrFun (congrArg WithLp.ofLp h2) i

@[simp] lemma time_zero : time 0 = 0 := rfl
@[simp] lemma spatial_zero : spatial 0 = 0 := rfl

lemma time_add (a b : Spacetime) : time (a + b) = time a + time b := rfl

lemma spatial_add (a b : Spacetime) : spatial (a + b) = spatial a + spatial b := rfl

/-- Mass shell `p⁰ = √(m² + |k|²)`; `m = 0` is the forward light cone. -/
def massShell (m : ℝ) (k : Space) : Spacetime := embed k (Real.sqrt (m ^ 2 + ‖k‖ ^ 2))

lemma massShell_zero_zero : massShell 0 0 = 0 :=
  spacetime_ext (by simp [massShell]) (by simp [massShell])

lemma minkowskiSquare_massShell (m : ℝ) (k : Space) :
    minkowskiSquare (massShell m k) = m ^ 2 := by
  simp only [minkowskiSquare, massShell, time_embed, spatial_embed]
  rw [Real.sq_sqrt (by positivity)]; ring

lemma massShell_mem_forwardCone (m : ℝ) (k : Space) : massShell m k ∈ forwardCone := by
  simp only [forwardCone, mem_setOf_eq, massShell, time_embed, spatial_embed]
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg m])

lemma embed_ne_zero_of_ne {k : Space} (hk : k ≠ 0) (e : ℝ) : embed k e ≠ 0 := by
  intro h; apply hk; rw [← spatial_embed k e, h]; rfl

lemma embed_ne_zero_of_time {k : Space} {e : ℝ} (he : e ≠ 0) : embed k e ≠ 0 := by
  intro h; apply he; rw [← time_embed k e, h]; rfl

/-- Multi-particle control: on the forward cone `p²` is superadditive, so sums of
momenta each of mass `≥ m` still have mass `≥ m` (indeed `≥ √2 m`). -/
theorem minkowskiSquare_add_ge {a b : Spacetime} (ha : a ∈ forwardCone)
    (hb : b ∈ forwardCone) :
    minkowskiSquare a + minkowskiSquare b ≤ minkowskiSquare (a + b) := by
  simp only [forwardCone, mem_setOf_eq] at ha hb
  simp only [minkowskiSquare, time_add, spatial_add]
  have h1 := norm_add_le (spatial a) (spatial b)
  have n1 := norm_nonneg (spatial a)
  have n2 := norm_nonneg (spatial b)
  have n3 := norm_nonneg (spatial a + spatial b)
  have hsq : ‖spatial a + spatial b‖ ^ 2 ≤ (‖spatial a‖ + ‖spatial b‖) ^ 2 :=
    pow_le_pow_left₀ n3 h1 2
  have hprod : ‖spatial a‖ * ‖spatial b‖ ≤ time a * time b :=
    mul_le_mul ha hb n2 (n1.trans ha)
  nlinarith

/-! ## Measure-level negative controls (genuine Lorentz-invariant shells) -/

lemma continuous_embed_fst (e : ℝ) : Continuous fun k : Space ↦ embed k e := by
  unfold embed
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun a ↦ ?_
  refine Fin.lastCases ?_ (fun i ↦ ?_) a
  · simp only [Fin.lastCases_last]; exact continuous_const
  · simpa using (PiLp.continuous_apply 2 _ i)

lemma continuous_massShell (m : ℝ) : Continuous (massShell m) := by
  have hs : Continuous fun k : Space ↦ Real.sqrt (m ^ 2 + ‖k‖ ^ 2) := by fun_prop
  unfold massShell embed
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun a ↦ ?_
  refine Fin.lastCases ?_ (fun i ↦ ?_) a
  · simp only [Fin.lastCases_last]; exact hs
  · simpa using (PiLp.continuous_apply 2 _ i)

lemma continuous_minkowskiSquare : Continuous minkowskiSquare := by
  have ht : Continuous time := PiLp.continuous_apply 2 _ timeAxis
  have hs : Continuous spatial := by
    unfold spatial
    exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i ↦ PiLp.continuous_apply 2 _ i.castSucc)
  unfold minkowskiSquare; fun_prop

lemma measurableSet_belowMass (Δ : ℝ) : MeasurableSet (belowMass Δ) := by
  have : belowMass Δ = {p : Spacetime | p ≠ 0} ∩ (minkowskiSquare ⁻¹' Iio (Δ ^ 2)) := rfl
  rw [this]
  exact (isOpen_ne.inter (isOpen_Iio.preimage continuous_minkowskiSquare)).measurableSet

/-- Measure-level gap predicate (`μ` = a diagonal measure `E.diagonal ψ`). -/
def MeasureGap (μ : Measure Spacetime) (Δ : ℝ) : Prop := μ (belowMass Δ) = 0

/-- MASSIVE shell PASSES: any momentum distribution `ν` on 3-space pushed to the
mass-`m` hyperboloid has no weight below `Δ ≤ m`. -/
theorem massive_passes (ν : Measure Space) {m Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ m) :
    MeasureGap (ν.map (massShell m)) Δ := by
  unfold MeasureGap
  rw [Measure.map_apply (continuous_massShell m).measurable (measurableSet_belowMass Δ)]
  have : massShell m ⁻¹' belowMass Δ = ∅ := by
    ext k
    simp only [belowMass, mem_preimage, mem_setOf_eq, minkowskiSquare_massShell,
      mem_empty_iff_false, iff_false, not_and, not_lt]
    intro _
    exact pow_le_pow_left₀ hΔ0 hΔ 2
  rw [this, measure_empty]

/-- MASSLESS cone FAILS for every Δ > 0, for any `ν` charging `k ≠ 0`. -/
theorem massless_fails (ν : Measure Space) (hν : ν ({0}ᶜ) ≠ 0) {Δ : ℝ} (hΔ : 0 < Δ) :
    ¬ MeasureGap (ν.map (massShell 0)) Δ := by
  unfold MeasureGap
  rw [Measure.map_apply (continuous_massShell 0).measurable (measurableSet_belowMass Δ)]
  have : massShell 0 ⁻¹' belowMass Δ = {0}ᶜ := by
    ext k
    simp only [belowMass, mem_preimage, mem_setOf_eq, minkowskiSquare_massShell,
      mem_compl_iff, mem_singleton_iff]
    constructor
    · rintro ⟨h, -⟩ rfl
      exact h massShell_zero_zero
    · intro hk
      exact ⟨embed_ne_zero_of_ne hk _, by nlinarith [pow_pos hΔ 2]⟩
  rw [this]; exact hν

/-- The Lorentz-invariant measure `d³k / (2|k|)` on the light cone (the
two-point spectral measure of the free massless scalar, before smearing). -/
def masslessInvariant : Measure Spacetime :=
  (volume.withDensity fun k : Space ↦ ENNReal.ofReal (‖k‖⁻¹ / 2)).map (massShell 0)

/-- Same for mass `m`: `d³k / (2√(m²+|k|²))` on the hyperboloid. -/
def massiveInvariant (m : ℝ) : Measure Spacetime :=
  (volume.withDensity fun k : Space ↦
    ENNReal.ofReal ((Real.sqrt (m ^ 2 + ‖k‖ ^ 2))⁻¹ / 2)).map (massShell m)

theorem masslessInvariant_fails {Δ : ℝ} (hΔ : 0 < Δ) : ¬ MeasureGap masslessInvariant Δ := by
  apply massless_fails _ _ hΔ
  rw [Ne, withDensity_apply_eq_zero' (by fun_prop)]
  have : {k : Space | ENNReal.ofReal (‖k‖⁻¹ / 2) ≠ 0} ∩ {0}ᶜ = {0}ᶜ := by
    ext k
    simp only [mem_inter_iff, mem_setOf_eq, mem_compl_iff, mem_singleton_iff, and_iff_right_iff_imp]
    intro hk
    have : 0 < ‖k‖ := norm_pos_iff.mpr hk
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  rw [this]
  intro h
  have h2 := measure_mono_null (show (univ : Set Space) ⊆ {0}ᶜ ∪ {0} from
    fun x _ ↦ by by_cases hx : x = 0 <;> simp [hx]) (measure_union_null h (measure_singleton 0))
  simp at h2

theorem massiveInvariant_passes {m Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ m) :
    MeasureGap (massiveInvariant m) Δ :=
  massive_passes _ hΔ0 hΔ

/-! ## Theory-level controls: finite diagonal energy–momentum measures

`H = ℂⁿ`, basis vector `j` has sharp 4-momentum `p j`.  These are honest
instances of the repo's `EnergyMomentumMeasure` (all fields proven). -/

section Diag
variable {n : ℕ} (p : Fin n → Spacetime)

abbrev CN (n : ℕ) : HilbertSpace := ⟨EuclideanSpace ℂ (Fin n)⟩

def diagLin (s : Set Spacetime) :
    EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun v := WithLp.toLp 2 fun j ↦ if p j ∈ s then v j else 0
  map_add' v w := by ext j; by_cases h : p j ∈ s <;> simp [h]
  map_smul' c v := by ext j; by_cases h : p j ∈ s <;> simp [h]

def diagProj (s : Set Spacetime) : (CN n).Operator :=
  LinearMap.toContinuousLinearMap (diagLin p s)

lemma diagProj_apply (s : Set Spacetime) (v : (CN n).carrier) (j : Fin n) :
    WithLp.ofLp (diagProj p s v) j = if p j ∈ s then WithLp.ofLp v j else 0 := rfl

def diagMeasure (v : EuclideanSpace ℂ (Fin n)) : Measure Spacetime :=
  ∑ j, ENNReal.ofReal (‖v j‖ ^ 2) • Measure.dirac (p j)

lemma hasSum_coord (regions : ℕ → Set Spacetime)
    (disjoint : Pairwise (Disjoint on regions)) (x : Spacetime) (c : ℂ) :
    HasSum (fun i ↦ if x ∈ regions i then c else 0) (if x ∈ ⋃ i, regions i then c else 0) := by
  by_cases h : x ∈ ⋃ i, regions i
  · obtain ⟨i0, hi0⟩ := mem_iUnion.mp h
    rw [if_pos h]
    convert hasSum_single (f := fun i ↦ if x ∈ regions i then c else 0) i0 _ using 1
    · simp [hi0]
    · intro b hb
      have : x ∉ regions b := fun hxb ↦
        Set.disjoint_left.mp (disjoint hb) hxb hi0
      simp [this]
  · rw [if_neg h]
    have : ∀ i, x ∉ regions i := fun i hi ↦ h (mem_iUnion.mpr ⟨i, hi⟩)
    simpa [this] using (hasSum_zero : HasSum (fun _ : ℕ ↦ (0 : ℂ)) 0)

def diagEM : EnergyMomentumMeasure (CN n) where
  projection := diagProj p
  empty := by ext v j; simp [diagProj, diagLin]
  univ := by ext v j; simp [diagProj, diagLin]
  intersection := by
    intro l r _ _
    ext v j
    by_cases hl : p j ∈ l <;> by_cases hr : p j ∈ r <;> simp [diagProj, diagLin, hl, hr]
  selfAdjoint := by
    intro s _
    symm
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    simp only [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : p j ∈ s <;> simp [diagProj, diagLin, h]
  countablyAdditive := by
    intro regions _ disjoint v
    have key : HasSum (fun i ↦ WithLp.ofLp (diagProj p (regions i) v))
        (WithLp.ofLp (diagProj p (⋃ i, regions i) v)) := by
      rw [Pi.hasSum]
      intro j
      simpa [diagProj, diagLin] using hasSum_coord regions disjoint (p j) (WithLp.ofLp v j)
    exact key.mapL (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ ℂ)).symm.toContinuousLinearMap
  diagonal := diagMeasure p
  finite v := by
    constructor
    simp only [diagMeasure, Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top
  diagonalIdentity := by
    intro s hs v
    have hval : (diagMeasure p v) s =
        ∑ j, ENNReal.ofReal (if p j ∈ s then ‖WithLp.ofLp v j‖ ^ 2 else 0) := by
      simp only [diagMeasure, Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply,
        Measure.dirac_apply' _ hs, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h : p j ∈ s <;> simp [h]
    rw [measureReal_def, hval,
      ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ by split_ifs <;> positivity),
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun j _ ↦ by split_ifs <;> positivity),
      PiLp.inner_apply]
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : p j ∈ s
    · simp [h, diagProj, diagLin, inner_self_eq_norm_sq_to_K]
    · simp [h, diagProj, diagLin]

lemma diagProj_eq_zero_iff (s : Set Spacetime) :
    diagProj p s = 0 ↔ ∀ j, p j ∉ s := by
  constructor
  · intro h j hj
    have := congrArg (fun T : (CN n).Operator ↦ WithLp.ofLp (T (EuclideanSpace.single j (1 : ℂ))) j) h
    simp [hj, diagProj, diagLin] at this
  · intro h; ext v j; simp [h j, diagProj, diagLin]

theorem diag_gap_iff (Δ : ℝ) : GapAbove (diagEM p) Δ ↔ ∀ j, p j ∉ belowMass Δ :=
  diagProj_eq_zero_iff p _

theorem diag_nontrivial_iff : NontrivialSpectrum (diagEM p) ↔ ∃ j, p j ≠ 0 := by
  unfold NontrivialSpectrum
  change diagProj p _ ≠ 0 ↔ _
  rw [Ne, diagProj_eq_zero_iff]; simp

end Diag

/-! ### Concrete controls -/

/-- A massless one-particle momentum: `(k, |k|)` with `|k| = 1`. -/
def lightlike : Spacetime := massShell 0 (EuclideanSpace.single 0 1)

lemma lightlike_ne : lightlike ≠ 0 :=
  embed_ne_zero_of_ne (by simp) _

/-- Rest momentum of mass `m`. -/
def rest (m : ℝ) : Spacetime := massShell m 0

lemma rest_ne {m : ℝ} (hm : 0 < m) : rest m ≠ 0 := by
  apply embed_ne_zero_of_time
  exact (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (pow_pos hm 2) (by positivity))).ne'

/-- vacuum + one massless particle: FAILS every Δ > 0. -/
theorem masslessTheory_fails :
    ¬ HasMassGap (diagEM ![(0 : Spacetime), lightlike]) := by
  rintro ⟨Δ, hΔ, h⟩
  rw [diag_gap_iff] at h
  refine h 1 ⟨lightlike_ne, ?_⟩
  show minkowskiSquare lightlike < Δ ^ 2
  rw [lightlike, minkowskiSquare_massShell]
  nlinarith [pow_pos hΔ 2]

/-- vacuum + one particle of mass m (at rest, and a boosted one): PASSES with Δ = m. -/
theorem massiveTheory_passes {m : ℝ} (hm : 0 < m) (k : Space) :
    HasMassGapNT (diagEM ![(0 : Spacetime), rest m, massShell m k]) := by
  refine ⟨⟨m, hm, ?_⟩, ?_⟩
  · rw [diag_gap_iff]
    intro j
    fin_cases j <;> simp [belowMass, rest, minkowskiSquare_massShell]
  · rw [diag_nontrivial_iff]; exact ⟨1, by simpa using rest_ne hm⟩

/-- Vacuum-only theory: passes `GapAbove` for EVERY Δ (gap = +∞), hence
`HasMassGap`; only the non-triviality clause excludes it. -/
theorem vacuumOnly_gap_all (Δ : ℝ) : GapAbove (diagEM ![(0 : Spacetime)]) Δ := by
  rw [diag_gap_iff]; intro j; fin_cases j; simp [belowMass]

theorem vacuumOnly_hasMassGap : HasMassGap (diagEM ![(0 : Spacetime)]) :=
  ⟨1, one_pos, vacuumOnly_gap_all 1⟩

theorem vacuumOnly_trivial : ¬ NontrivialSpectrum (diagEM ![(0 : Spacetime)]) := by
  rw [diag_nontrivial_iff]; simp

/-- Two vacua: form (A) passes, form (B) fails.  (A) is only correct together
with W0.uniqueVacuum. -/
theorem twoVacua_A : GapAbove (diagEM ![(0 : Spacetime), 0]) 1 := by
  rw [diag_gap_iff]; intro j; fin_cases j <;> simp [belowMass]

theorem twoVacua_not_B :
    ¬ GapOrth (diagEM ![(0 : Spacetime), 0]) (EuclideanSpace.single 0 1) 1 := by
  intro h
  have h1 := h (EuclideanSpace.single 1 1) (by rw [EuclideanSpace.inner_single_left]; simp)
  have hmem : (0 : Spacetime) ∈ {p : Spacetime | minkowskiSquare p < 1 ^ 2} := by
    show minkowskiSquare 0 < 1 ^ 2
    rw [minkowskiSquare, time_zero, spatial_zero]; norm_num
  have : (diagMeasure ![(0 : Spacetime), 0] (EuclideanSpace.single 1 1))
      {p | minkowskiSquare p < 1 ^ 2} ≠ 0 := by
    simp only [mem_setOf_eq] at hmem
    simp [diagMeasure, Fin.sum_univ_two]
    simpa using hmem
  exact this h1

/-! ### Per-phase does not imply uniform (Lean-proven separation) -/

def phaseMom (i : ℕ) : Fin 2 → Spacetime := ![0, rest (1 / ((i : ℝ) + 1))]

theorem phases_perPhase :
    PerPhaseGap (fun _ : ℕ ↦ CN 2) (fun i ↦ diagEM (phaseMom i)) := by
  intro i
  have hm : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
  refine ⟨1 / ((i : ℝ) + 1), hm, ?_⟩
  rw [diag_gap_iff]; intro j
  fin_cases j <;> simp [phaseMom, belowMass, rest, minkowskiSquare_massShell]

theorem phases_not_uniform :
    ¬ UniformGap (fun _ : ℕ ↦ CN 2) (fun i ↦ diagEM (phaseMom i)) := by
  rintro ⟨Δ, hΔ, h⟩
  obtain ⟨i, hi⟩ := exists_nat_one_div_lt hΔ
  have := (diag_gap_iff _ Δ).mp (h i) 1
  apply this
  have hm : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
  refine ⟨by simpa [phaseMom] using rest_ne hm, ?_⟩
  show minkowskiSquare (rest (1 / ((i : ℝ) + 1))) < Δ ^ 2
  rw [rest, minkowskiSquare_massShell]
  exact pow_lt_pow_left₀ hi hm.le two_ne_zero

end YMGap
