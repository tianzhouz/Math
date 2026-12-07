import Mathlib

/-!
# Phase tomography: abstract lemmas

* (T1) `PhaseTomography.covariance_rank_le` : covariance of `k` readings under a
  `q`-atom (weighted) measure has rank `≤ q - 1`.
* (T2) `PhaseTomography.hankel3_det_nonneg`, `PhaseTomography.hankel3_det_eq_zero_iff`,
  `PhaseTomography.hankel3_det_eq_zero_iff_encard` : 3×3 Hankel moment criterion
  for a bounded continuous real reading under a fully supported probability measure.
* (T3) `PhaseTomography.measure_eq_of_starSubalgebra`,
  `PhaseTomography.measure_eq_of_mixed_moments` : tomography (moments of a
  point-separating family determine the measure).
-/

open MeasureTheory Polynomial BoundedContinuousFunction Matrix

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PhaseTomography

/-! ## (T1) Rank bound -/

/-- Covariance matrix of readings `s i : ι → 𝕜` under weights `p` with `∑ p = 1`
(e.g. a probability measure with `q = card ι` atoms) has rank at most `q - 1`.
No positivity of the weights is needed; works over any field (ℝ or ℂ). -/
theorem covariance_rank_le {𝕜 ι κ : Type*} [Field 𝕜] [Fintype ι] [Fintype κ]
    (p : ι → 𝕜) (hp : ∑ a, p a = 1) (s : κ → ι → 𝕜) :
    (Matrix.of fun i j : κ => (∑ a, p a * (s i a * s j a)) -
        (∑ a, p a * s i a) * (∑ a, p a * s j a)).rank ≤ Fintype.card ι - 1 := by
  classical
  let A : Matrix κ ι 𝕜 := Matrix.of fun i a => s i a - ∑ b, p b * s i b
  let B : Matrix ι κ 𝕜 := Matrix.of fun a j => p a * (s j a - ∑ b, p b * s j b)
  have hK : (Matrix.of fun i j : κ => (∑ a, p a * (s i a * s j a)) -
        (∑ a, p a * s i a) * (∑ a, p a * s j a)) = A * B := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, A, B]
    have h : ∀ a, (s i a - ∑ b, p b * s i b) * (p a * (s j a - ∑ b, p b * s j b)) =
        p a * (s i a * s j a) - (∑ b, p b * s j b) * (p a * s i a)
          - (∑ b, p b * s i b) * (p a * s j a)
          + (∑ b, p b * s i b) * (∑ b, p b * s j b) * p a := fun a => by ring
    rw [Finset.sum_congr rfl (fun a _ => h a)]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp]
    ring
  rw [hK]
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  have hAp : A *ᵥ p = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, Pi.zero_apply]
    have h : ∀ a, (s i a - ∑ b, p b * s i b) * p a =
        p a * s i a - (∑ b, p b * s i b) * p a := fun a => by ring
    rw [Finset.sum_congr rfl (fun a _ => h a), Finset.sum_sub_distrib, ← Finset.mul_sum, hp]
    ring
  have hp0 : p ≠ 0 := by
    intro h; rw [h] at hp; simp at hp
  have hpker : p ∈ LinearMap.ker A.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hAp
  have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have h2 : 0 < Module.finrank 𝕜 (LinearMap.ker A.mulVecLin) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨p, hpker⟩, fun h => hp0 (by simpa using h)⟩
  rw [Module.finrank_fintype_fun_eq_card] at h1
  unfold Matrix.rank
  omega

/-! ## (T2) Hankel criterion -/

section Hankel

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]

/-- `m_j = ∫ f^j dμ`. -/
noncomputable def moment (μ : Measure Ω) (f : Ω →ᵇ ℝ) (j : ℕ) : ℝ := ∫ x, f x ^ j ∂μ

/-- The 3×3 Hankel matrix `[[1,m1,m2],[m1,m2,m3],[m2,m3,m4]]`. -/
noncomputable def hankel3 (μ : Measure Ω) (f : Ω →ᵇ ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, moment μ f 1, moment μ f 2;
     moment μ f 1, moment μ f 2, moment μ f 3;
     moment μ f 2, moment μ f 3, moment μ f 4]

variable (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω →ᵇ ℝ)

lemma integrable_comp (g : ℝ → ℝ) (hg : Continuous g) : Integrable (fun x => g (f x)) μ := by
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : ℝ) ‖f‖).exists_bound_of_continuousOn hg.continuousOn
  refine (integrable_const C).mono' (hg.comp f.continuous).aestronglyMeasurable
    (ae_of_all _ fun x => hC _ ?_)
  simpa [Metric.mem_closedBall, dist_zero_right] using f.norm_coe_le_norm x

lemma integrable_pow (j : ℕ) : Integrable (fun x => f x ^ j) μ :=
  integrable_comp μ f (fun t => t ^ j) (continuous_pow j)

lemma hankel3_eq : hankel3 μ f = Matrix.of fun i j : Fin 3 => moment μ f (i.val + j.val) := by
  have h0 : moment μ f 0 = 1 := by simp [moment]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hankel3, h0]

lemma hankel3_mulVec (v : Fin 3 → ℝ) (i : Fin 3) :
    (hankel3 μ f *ᵥ v) i = ∫ x, f x ^ (i : ℕ) * ∑ j : Fin 3, v j * f x ^ (j : ℕ) ∂μ := by
  rw [hankel3_eq]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
  rw [integral_finsetSum _ (fun j _ => ?_)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [moment, ← integral_mul_const]
    congr 1; funext x; ring
  · exact ((integrable_pow μ f (i + j)).const_mul (v j)).congr
      (ae_of_all _ fun x => by simp only; ring)

lemma hankel3_quadForm (v : Fin 3 → ℝ) :
    star v ⬝ᵥ (hankel3 μ f *ᵥ v) = ∫ x, (∑ j : Fin 3, v j * f x ^ (j : ℕ)) ^ 2 ∂μ := by
  simp only [dotProduct, hankel3_mulVec, star_trivial]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum]
  · congr 1; funext x
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro i _
    exact integrable_comp μ f
      (fun t => v i * (t ^ (i : ℕ) * ∑ j : Fin 3, v j * t ^ (j : ℕ)))
      (continuous_const.mul ((continuous_pow _).mul
        (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_pow _))))

theorem hankel3_posSemidef : (hankel3 μ f).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · rw [hankel3_eq]
    exact Matrix.IsHermitian.ext fun i j => by simp [add_comm]
  · rw [hankel3_quadForm]
    exact integral_nonneg fun x => sq_nonneg _

/-- (T2a) The Hankel determinant is nonnegative. -/
theorem hankel3_det_nonneg : 0 ≤ (hankel3 μ f).det :=
  (hankel3_posSemidef μ f).det_nonneg

/-- (T2b) Under full support, the Hankel determinant vanishes iff `f` takes at most two
values. -/
theorem hankel3_det_eq_zero_iff [μ.IsOpenPosMeasure] :
    (hankel3 μ f).det = 0 ↔ ∃ s : Finset ℝ, s.card ≤ 2 ∧ ∀ x, f x ∈ s := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨v, hv0, hv⟩
    set P : ℝ[X] := ∑ j : Fin 3, Polynomial.C (v j) * X ^ (j : ℕ) with hP
    have hPeval : ∀ t, P.eval t = ∑ j : Fin 3, v j * t ^ (j : ℕ) := by
      intro t; simp [hP, eval_finsetSum]
    have hPne : P ≠ 0 := by
      intro h; apply hv0; funext k
      have hk : P.coeff k = v k := by
        simp only [hP, finsetSum_coeff, coeff_C_mul_X_pow]
        fin_cases k <;> simp [Fin.sum_univ_three]
      rw [← hk, h]; simp
    have hdeg : P.natDegree ≤ 2 := by
      apply natDegree_sum_le_of_forall_le
      intro j _
      exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    have hq : star v ⬝ᵥ (hankel3 μ f *ᵥ v) = 0 := by rw [hv]; simp
    rw [hankel3_quadForm] at hq
    have hint : Integrable (fun x => (∑ j : Fin 3, v j * f x ^ (j : ℕ)) ^ 2) μ :=
      integrable_comp μ f (fun t => (∑ j : Fin 3, v j * t ^ (j : ℕ)) ^ 2)
        ((continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_pow _)).pow 2)
    rw [integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hint] at hq
    have hcont : Continuous (fun x => (∑ j : Fin 3, v j * f x ^ (j : ℕ)) ^ 2) :=
      (continuous_finsetSum _ fun j _ => continuous_const.mul (f.continuous.pow _)).pow 2
    have hall := (hcont.ae_eq_iff_eq μ continuous_zero).mp hq
    refine ⟨P.roots.toFinset,
      (Multiset.toFinset_card_le _).trans ((card_roots' P).trans hdeg), fun x => ?_⟩
    rw [Multiset.mem_toFinset, mem_roots hPne, IsRoot.def, hPeval]
    have := congrFun hall x
    simpa using this
  · rintro ⟨s, hs, hfs⟩
    set R : ℝ[X] := ∏ a ∈ s, (X - Polynomial.C a) with hR
    have hRm : R.Monic := monic_prod_of_monic _ _ fun a _ => monic_X_sub_C a
    have hRdeg : R.natDegree ≤ 2 := by
      rw [hR, natDegree_prod_of_monic (s := s) (f := fun a => X - Polynomial.C a)
        (fun a _ => monic_X_sub_C a)]
      simpa using hs
    refine ⟨fun j => R.coeff j, ?_, ?_⟩
    · intro h
      have := congrFun h ⟨R.natDegree, by omega⟩
      simp [hRm.coeff_natDegree] at this
    · funext i
      rw [hankel3_mulVec]
      have hz : ∀ x, ∑ j : Fin 3, R.coeff j * f x ^ (j : ℕ) = 0 := by
        intro x
        rw [Fin.sum_univ_eq_sum_range (fun j => R.coeff j * f x ^ j) 3,
          ← eval_eq_sum_range' (by omega), hR, eval_prod]
        exact Finset.prod_eq_zero (hfs x) (by simp)
      simp only [hz, mul_zero, integral_zero, Pi.zero_apply]

/-- (T2b') Same criterion phrased with the cardinality of the range. -/
theorem hankel3_det_eq_zero_iff_encard [μ.IsOpenPosMeasure] :
    (hankel3 μ f).det = 0 ↔ (Set.range f).encard ≤ 2 := by
  rw [hankel3_det_eq_zero_iff]
  constructor
  · rintro ⟨s, hs, hfs⟩
    calc (Set.range f).encard ≤ (s : Set ℝ).encard :=
          Set.encard_le_encard (by rintro _ ⟨x, rfl⟩; exact hfs x)
      _ = s.card := Set.encard_coe_eq_coe_finsetCard s
      _ ≤ 2 := by exact_mod_cast hs
  · intro h
    have hfin : (Set.range f).Finite := Set.finite_of_encard_le_coe (k := 2) h
    refine ⟨hfin.toFinset, ?_, fun x => by simp⟩
    rw [hfin.encard_eq_coe_toFinset_card] at h
    exact_mod_cast h

end Hankel

/-! ## (T3) Tomography -/

section Tomography

variable {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]

/-- (T3) Two finite measures on a compact metric space giving equal integrals to every element
of a point-separating star-subalgebra of `C(Ω, ℂ)` are equal. -/
theorem measure_eq_of_starSubalgebra (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (A : StarSubalgebra ℂ C(Ω, ℂ)) (hA : A.SeparatesPoints)
    (heq : ∀ g ∈ A, ∫ x, g x ∂μ = ∫ x, g x ∂ν) : μ = ν := by
  let A' : StarSubalgebra ℂ (Ω →ᵇ ℂ) := A.comap (toContinuousMapStarₐ ℂ)
  refine ext_of_forall_mem_subalgebra_integral_eq_of_pseudoEMetric_complete_countable
    (A := A') ?_ ?_
  · intro x y hxy
    obtain ⟨_, ⟨g, hg, rfl⟩, hne⟩ := hA hxy
    exact ⟨g, ⟨g, StarSubalgebra.mem_map.mpr
      ⟨mkOfCompact g, (StarSubalgebra.mem_comap _ _ _).mpr hg, rfl⟩, rfl⟩, hne⟩
  · intro g hg
    exact heq (toContinuousMapStarₐ ℂ g) hg

/-- (T3') Mixed-moment form: if readings `s w ∈ C(Ω, ℂ)` separate points and all mixed moments
`∫ ∏ (s_{w_i} or conj s_{w_i})` agree, then the measures are equal. -/
theorem measure_eq_of_mixed_moments {W : Type*} (s : W → C(Ω, ℂ))
    (hs : ∀ ⦃x y : Ω⦄, x ≠ y → ∃ w, s w x ≠ s w y)
    (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmom : ∀ l : List C(Ω, ℂ), (∀ g ∈ l, g ∈ Set.range s ∨ star g ∈ Set.range s) →
      ∫ x, l.prod x ∂μ = ∫ x, l.prod x ∂ν) : μ = ν := by
  have hint : ∀ (g : C(Ω, ℂ)) (m : Measure Ω) [IsFiniteMeasure m], Integrable g m :=
    fun g m _ => (mkOfCompact g).integrable m
  refine measure_eq_of_starSubalgebra μ ν (StarAlgebra.adjoin ℂ (Set.range s)) ?_ ?_
  · intro x y hxy
    obtain ⟨w, hw⟩ := hs hxy
    exact ⟨s w, ⟨s w, StarAlgebra.subset_adjoin ℂ _ ⟨w, rfl⟩, rfl⟩, hw⟩
  · intro g hg
    have hg' : g ∈ Subalgebra.toSubmodule
        (Algebra.adjoin ℂ (Set.range s ∪ star (Set.range s))) := by
      rw [← StarAlgebra.adjoin_toSubalgebra]; exact hg
    rw [Algebra.adjoin_eq_span] at hg'
    clear hg
    induction hg' using Submodule.span_induction with
    | mem h hh =>
      obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hh
      refine hmom l fun g hg => ?_
      rcases hl g hg with h | h
      · exact Or.inl h
      · exact Or.inr (Set.mem_star.mp h)
    | zero => simp
    | add a b _ _ ha hb =>
      simp only [ContinuousMap.add_apply]
      rw [integral_add (hint a μ) (hint b μ), integral_add (hint a ν) (hint b ν), ha, hb]
    | smul c a _ ha =>
      simp only [ContinuousMap.smul_apply, smul_eq_mul]
      rw [integral_const_mul, integral_const_mul, ha]

end Tomography

end PhaseTomography
