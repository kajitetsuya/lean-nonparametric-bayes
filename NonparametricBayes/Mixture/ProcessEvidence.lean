/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.InverseEvidence
public import NonparametricBayes.Mixture.StickNeighborhood
public import NonparametricBayes.Contraction.GroupedPosterior

/-! # A lower bound for the evidence in Dirichlet process mixtures
Used for Ascolani (2026), arXiv:2606.29109v1, Theorem 1, PDF p. 6. The true density is a finite location mixture, and the prior is a Dirichlet process mixture with the same kernel. For every positive `δ`, the evidence is at least a multiple of `n^(-(KD+K-1+m)/2)` with probability at least `1-δ`, for every positive sample size. The theorems below write `K+1` for the number of atoms, and the exponent is then `-(K+m+(K+1)D)/2`.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes.ProcessEvidence
open AtomicMixture StickMixture StickNeighborhood

section Model
variable {E : Type*} [AddMonoid E] [MeasurableSpace E] [MeasurableAdd₂ E] (μ : Measure E) [IsProbabilityMeasure μ]

/-- The law of one observation: a location from the mixing measure and independent noise. -/
def observe (P : ProbabilityMeasure E) : ProbabilityMeasure E := ⟨(P : Measure E) ∗ μ,inferInstance⟩

theorem measurable_observe : Measurable (observe μ) := by
  refine Measurable.subtype_mk ?_
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have h (P : ProbabilityMeasure E) : ((P : Measure E) ∗ μ) s = ∫⁻ x, μ ((fun y => x+y) ⁻¹' s) ∂(P : Measure E) := by
    rw [Measure.conv,Measure.map_apply measurable_add hs,Measure.prod_apply (measurable_add hs)]
    rfl
  simp only [h]
  exact (Measure.measurable_lintegral (measurable_measure_prodMk_left (measurable_add hs))).comp measurable_subtypeVal

/-- The law of `n` independent observations, given the breaks and the locations. -/
def model (n : ℕ) : Kernel (ℕ → ℝ × E) (Fin n → E) := (GroupedPosterior.sampling (Fin n) E).comap (observe μ ∘ mixing) ((measurable_observe μ).comp measurable_mixing)

instance (n : ℕ) : IsMarkovKernel (model μ n) := by unfold model; infer_instance

theorem model_apply (n : ℕ) (z : ℕ → ℝ × E) : model μ n z = Measure.pi fun _ : Fin n => (mixing z : Measure E) ∗ μ := rfl
end Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A mixing measure with the atoms `a 0`, …, `a K` and positive masses. -/
structure Truth (Q : Measure E) (K : ℕ) (w : ℕ → ℝ) (a : ℕ → E) : Prop where
  pos : ∀ k ≤ K, 0 < w k
  total : ∑ k ∈ Finset.range (K+1), w k = 1
  eq : Q = ∑ k ∈ Finset.range (K+1), ENNReal.ofReal (w k) • Measure.dirac (a k)

variable {Q : Measure E} {K : ℕ} {w : ℕ → ℝ} {a : ℕ → E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem Truth.series (h : Truth Q K w a) : Series Q (fun k : Fin (K+1) => w k) fun k => a k := by
  refine ⟨fun k => (h.pos k (Nat.lt_succ_iff.mp k.2)).le,?_,?_⟩
  · have h₁ := hasSum_fintype fun k : Fin (K+1) => w k
    rwa [← Finset.sum_range,h.total] at h₁
  · rw [h.eq,Finset.sum_range,atomicSeries,Measure.sum_fintype]

variable {ρ : Measure E} [ρ.IsAddHaarMeasure] {f : E → ℝ} {Θ : Set E} {l u L : E → ℝ}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [ρ.IsAddHaarMeasure] in
theorem isProbabilityMeasure_law (h : Envelope ρ f Θ l u L) (hi : Integrable f ρ) :
    IsProbabilityMeasure (DensityRatio.law ρ f) := ⟨by
  unfold DensityRatio.law
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h.nonneg),h.mass,ENNReal.ofReal_one]⟩

/-- **A neighborhood of the true mixing measure.** Its prior mass is at least of the order `n^(-(K+m+(K+1)D)/2)`, and the mean of the inverse likelihood ratio is bounded on it. Here `K+1` is the number of atoms. -/
theorem exists_neighborhood (h : Envelope ρ f Θ l u L) {μ : Measure E} [IsProbabilityMeasure μ] (hμ : μ = DensityRatio.law ρ f) (hQ : Truth Q K w a) (ha : ∀ k ≤ K, a k ∈ Θ) {m : ℝ≥0} (hm : 0 < m) {G : Measure E} [IsProbabilityMeasure G] (hΘ : ∀ᵐ x ∂G, x ∈ Θ)
    {D : ℕ} (hG : ∀ k ≤ K, ∃ c > 0, ∃ s₀ > 0, ∀ s ∈ Ioc 0 s₀, ENNReal.ofReal (c*s^D) ≤ G (Metric.closedBall (a k) s)) :
    ∃ B : ℝ, 0 < B ∧ ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → ∃ W : Set (ℕ → ℝ × E), MeasurableSet W ∧ ENNReal.ofReal (c*(n : ℝ)^(-(((K : ℝ)+m+(K+1)*D)/2))) ≤ sticks m G W ∧
      ∀ z ∈ W, (Measure.pi fun _ : Fin n => Q ∗ μ) ≪ model μ n z ∧ ∫⁻ x, (Measure.pi fun _ : Fin n => Q ∗ μ).rnDeriv (model μ n z) x ∂(Measure.pi fun _ : Fin n => Q ∗ μ) ≤ ENNReal.ofReal B := by
  obtain ⟨v,hv,hv₁,hw⟩ := exists_breaks K w hQ.pos hQ.total
  obtain ⟨c,hc,s₀,hs₀,h₁⟩ := exists_near_mass hm hv hG
  set H := ((K+1 : ℕ)+1 : ℝ)^2*∫ x, (u x+L x)^2/l x ∂ρ with hH
  have hH₀ : 0 ≤ H := mul_nonneg (sq_nonneg _) (integral_nonneg fun x => div_nonneg (sq_nonneg _) (h.pos x).le)
  set C := ((K+1)*s₀)^2*H with hC
  have hC₀ : 0 ≤ C := mul_nonneg (sq_nonneg _) hH₀
  set e := (K : ℝ)+m+(K+1)*D with he
  refine ⟨Real.exp C,Real.exp_pos _,c*s₀^e,by positivity,fun n hn => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set s := s₀*(n : ℝ)^(-(1/2) : ℝ) with hs
  have hs₁ : 0 < s := by positivity
  have hs₂ : s ≤ s₀ := mul_le_of_le_one_right hs₀.le (Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num))
  set N := toMeasurable (sticks m G) {z | ¬Good Θ z}
  have hN : sticks m G N = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp (ae_good G hm hΘ)
  refine ⟨near v a K s \ N,(measurableSet_near v a K s).diff (measurableSet_toMeasurable _ _),?_,fun z hz => ?_⟩
  · rw [measure_sdiff_null hN]
    refine (ENNReal.ofReal_le_ofReal (le_of_eq ?_)).trans (h₁ s ⟨hs₁,hs₂⟩)
    rw [hs,Real.mul_rpow hs₀.le (by positivity),← Real.rpow_mul hn'.le,mul_assoc]
    congr 3
    ring
  · have hz₁ : Good Θ z := by
      by_contra h₂
      exact hz.2 (subset_toMeasurable _ _ h₂)
    obtain ⟨h₂,h₃,h₄⟩ := near_close hv hv₁ hw hs₁.le hz₁ hz.1
    have hK : s ≤ (K+1)*s := le_mul_of_one_le_left hs₁.le (by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)])
    have h₅ := ratio_bound h hz₁.series hQ.series hz₁.location (fun k => ha k (Nat.lt_succ_iff.mp k.2)) (s := (K+1)*s) (by positivity) (fun k => (h₃ k (Nat.lt_succ_iff.mp k.2)).trans hK) (fun k => h₂ k (Nat.lt_succ_iff.mp k.2))
      (by rw [← Finset.sum_range (f := weight z),sum_weight,sub_sub_cancel]; exact h₄.trans hK)
    have := hQ.series.isProbabilityMeasure_probability
    rw [← hμ] at h₅
    have h₆ : ((K+1)*s)^2 = ((K+1)*s₀)^2/n := by
      have h₇ : ((n : ℝ)^(-(1/2) : ℝ))^2 = (n : ℝ)⁻¹ := by
        rw [← Real.rpow_natCast,← Real.rpow_mul hn'.le]
        norm_num [Real.rpow_neg_one]
      rw [hs,← mul_assoc,mul_pow,h₇,div_eq_mul_inv]
    rw [model_apply]
    refine ⟨absolutelyContinuous_pi fun _ => h₅.1,
        InverseEvidence.inverse_pi_le h₅.1 hn hC₀
          (h₅.2.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))⟩
    rw [← hH,h₆,hC]
    ring

/-- **Theorem 1.** For every positive `δ` there is a positive `c` such that, for every positive `n`, the evidence is less than `c*n^(-(K+m+(K+1)D)/2)` with probability at most `δ`. The number of atoms is `K+1`. The evidence is the prior mean of the density `ratio` of the model with respect to the true law. -/
theorem exists_evidence_lt_rpow (h : Envelope ρ f Θ l u L) {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : μ = DensityRatio.law ρ f) (hQ : Truth Q K w a) (ha : ∀ k ≤ K, a k ∈ Θ) {m : ℝ≥0}
      (hm : 0 < m) {G : Measure E} [IsProbabilityMeasure G] (hΘ : ∀ᵐ x ∂G, x ∈ Θ)
    {D : ℕ} (hG : ∀ k ≤ K, ∃ c > 0, ∃ s₀ > 0, ∀ s ∈ Ioc 0 s₀, ENNReal.ofReal (c*s^D) ≤ G (Metric.closedBall (a k) s)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n →
      (Measure.pi fun _ : Fin n => Q ∗ μ) {x | ∫⁻ z, ratio (Measure.pi fun _ : Fin n => Q ∗ μ) (model μ n) x z ∂sticks m G < ENNReal.ofReal (c*(n : ℝ)^(-(((K : ℝ)+m+(K+1)*D)/2)))} ≤ ENNReal.ofReal δ := by
  obtain ⟨B,hB,c,hc,h₁⟩ := exists_neighborhood h hμ hQ ha hm hΘ hG
  have := hQ.series.isProbabilityMeasure_probability
  have := isProbabilityMeasure_sticks G hm
  refine ⟨δ/(2*B)*(c/2),by positivity,fun n hn => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨W,hW,h₂,h₃⟩ := h₁ n hn
  have h₄ : sticks m G W ≠ 0 := ((ENNReal.ofReal_pos.mpr (by positivity)).trans_le h₂).ne'
  have h₅ :=
      InverseEvidence.evidence_half_le (c := ENNReal.ofReal (δ/(2*B))) hW h₄ ENNReal.ofReal_ne_top
        h₃
  refine (measure_mono fun x hx => ?_).trans (h₅.trans (le_of_eq ?_))
  · change ∫⁻ z, _ ∂_ < _ at hx
    refine hx.trans_le ?_
    rw [mul_assoc,ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_right ?_ _
    rw [ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
    refine le_trans (le_of_eq ?_) h₂
    rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  · rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    field_simp

end NonparametricBayes.ProcessEvidence
end
