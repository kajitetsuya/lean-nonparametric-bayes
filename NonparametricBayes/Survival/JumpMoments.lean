/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.HazardMoments
public import NonparametricBayes.Survival.CoxFormulas

/-! # Moments of the posterior jumps at failure times
GV (2017), Theorem 13.23, p. 417. The prior intensity is s⁻¹q(x,s) ds. With y observations at risk and one failure, the posterior jump has a density proportional to (1-s)^{y-1}q(x,s).
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes.JumpMoments
open HazardMoments hiding moment
open CoxFormulas

/-- The density s⁻¹q(s) on the unit interval. -/
def sizeDensity (q : ℝ → ℝ) (s : ℝ) : ℝ≥0∞ := (Ioo (0 : ℝ) 1).indicator (fun s => ENNReal.ofReal (s⁻¹*q s)) s

theorem measurable_sizeDensity {q : ℝ → ℝ} (hq : Measurable q) : Measurable (sizeDensity q) := ((measurable_id.inv.mul hq).ennreal_ofReal).indicator measurableSet_Ioo

/-- The posterior law of a jump with one failure and y observations at risk. -/
def jumpLaw (q : ℝ → ℝ) (y₀ : ℝ) (y : ℕ) : Measure ℝ := proportional (volume.withDensity (sizeDensity q)) (fun s => ENNReal.ofReal (s^1*(1-s)^(y-1))) y₀

instance (q : ℝ → ℝ) (y₀ : ℝ) (y : ℕ) : IsProbabilityMeasure (jumpLaw q y₀ y) := by unfold jumpLaw; infer_instance

theorem integrableOn_pow_mul_one {q : ℝ → ℝ} {q₀ C α κ : ℝ} (h : Near q q₀ C α κ) (hα : 0 < α)
    (hκ : 0 ≤ κ) (k : ℕ) {y : ℝ} (hy : κ < y) :
      IntegrableOn (fun s => s^k*(1-s)^(y-1)*q s) (Ioo 0 1) := by
  have h₀ := integrableOn_rpow_mul_one (show 0 < (k : ℝ)+1 by positivity) (show 0 < y by linarith)
  have h₁ := integrableOn_rpow_mul_one (show 0 < (k : ℝ)+1+α by positivity) (sub_pos.mpr hy)
  refine Integrable.mono' ((h₁.const_mul C).add (h₀.const_mul |q₀|)) (((measurable_id.pow_const _).mul ((measurable_const.sub measurable_id).pow_const _)).mul h.measurable).aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs => ?_))
  have p₁ := sub_pos.mpr hs.2
  have p₂ : 0 ≤ s^k*(1-s)^(y-1) := mul_nonneg (pow_nonneg hs.1.le _) (Real.rpow_nonneg p₁.le _)
  have e₁ : |q s| ≤ C*s^α*(1-s)^(-κ)+|q₀| := by
    calc |q s| = |(q s-q₀)+q₀| := by rw [sub_add_cancel]
      _ ≤ |q s-q₀|+|q₀| := abs_add_le _ _
      _ ≤ _ := by linarith [h.bound s hs]
  change ‖s^k*(1-s)^(y-1)*q s‖ ≤ C*(s^((k : ℝ)+1+α-1)*(1-s)^(y-κ-1))+abs q₀*(s^((k : ℝ)+1-1)*(1-s)^(y-1))
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg p₂,← kernel_eq]
  calc _ ≤ s^k*(1-s)^(y-1)*(C*s^α*(1-s)^(-κ)+|q₀|) := mul_le_mul_of_nonneg_left e₁ p₂
    _ = C*((s^k*s^α)*((1-s)^(y-1)*(1-s)^(-κ)))+abs q₀*(s^k*(1-s)^(y-1)) := by ring
    _ = _ := by
      rw [← Real.rpow_natCast s k,← Real.rpow_add hs.1,← Real.rpow_add p₁]
      ring_nf

variable {q : ℝ → ℝ} {q₀ C α κ : ℝ}

/-- The weighted density. -/
def weighted (q : ℝ → ℝ) (y : ℝ) (s : ℝ) : ℝ≥0∞ := (Ioo (0 : ℝ) 1).indicator (fun s => ENNReal.ofReal ((1-s)^(y-1)*q s)) s

theorem measurable_weighted (hq : Measurable q) (y : ℝ) : Measurable (weighted q y) := ((((measurable_const.sub measurable_id).pow_const _).mul hq).ennreal_ofReal).indicator measurableSet_Ioo

theorem sizeDensity_mul (hq : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ q s) {y : ℕ} (hy : 1 ≤ y) (s : ℝ) : sizeDensity q s*ENNReal.ofReal (s^1*(1-s)^(y-1)) = weighted q y s := by
  by_cases hs : s ∈ Ioo (0 : ℝ) 1
  · rw [sizeDensity,weighted,indicator_of_mem hs,indicator_of_mem hs,← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hs.1.le) (hq s hs))]
    have h₁ : (1-s)^((y : ℝ)-1) = (1-s)^(y-1) := by rw [← Real.rpow_natCast,Nat.cast_sub hy,Nat.cast_one]
    have h₂ := hs.1.ne'
    rw [h₁]
    congr 1
    field_simp
  · rw [sizeDensity,weighted,indicator_of_notMem hs,indicator_of_notMem hs,zero_mul]

theorem lintegral_weighted (h : Near q q₀ C α κ) (hα : 0 < α) (hκ : 0 ≤ κ) (hq : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ q s) (k : ℕ) {y : ℝ} (hy : κ < y) : ∫⁻ s, ENNReal.ofReal (s^k)*weighted q y s = ENNReal.ofReal (HazardMoments.moment q k y) := by
  have h₁ : (fun s => ENNReal.ofReal (s^k)*weighted q y s) = (Ioo (0 : ℝ) 1).indicator fun s => ENNReal.ofReal (s^k*(1-s)^(y-1)*q s) := by
    funext s
    by_cases hs : s ∈ Ioo (0 : ℝ) 1
    · rw [weighted,indicator_of_mem hs,indicator_of_mem hs,← ENNReal.ofReal_mul (pow_nonneg hs.1.le _),mul_assoc]
    · rw [weighted,indicator_of_notMem hs,indicator_of_notMem hs,mul_zero]
  rw [h₁,lintegral_indicator measurableSet_Ioo,HazardMoments.moment,
      ofReal_integral_eq_lintegral_ofReal (integrableOn_pow_mul_one h hα hκ k hy)]
  exact (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs => mul_nonneg (mul_nonneg (pow_nonneg hs.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)) (hq s hs))

/-- The posterior law of a jump has the weighted density. -/
theorem jumpLaw_eq (h : Near q q₀ C α κ) (hα : 0 < α) (hκ : 0 ≤ κ) (hq : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ q s) (y₀ : ℝ) {y : ℕ} (hy : κ < y) (hy' : 1 ≤ y) (hm : 0 < HazardMoments.moment q 0 y) : jumpLaw q y₀ y = (ENNReal.ofReal (HazardMoments.moment q 0 y))⁻¹ • volume.withDensity (weighted q y) := by
  have mw : Measurable fun s : ℝ => ENNReal.ofReal (s^1*(1-s)^(y-1)) := ((measurable_id.pow_const _).mul ((measurable_const.sub measurable_id).pow_const _)).ennreal_ofReal
  have h₁ : ∫⁻ s, ENNReal.ofReal (s^1*(1-s)^(y-1)) ∂volume.withDensity (sizeDensity q) = ENNReal.ofReal (HazardMoments.moment q 0 y) := by
    rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_sizeDensity h.measurable) mw,← lintegral_weighted h hα hκ hq 0 hy]
    refine lintegral_congr fun s => ?_
    rw [pow_zero,ENNReal.ofReal_one,one_mul]
    exact sizeDensity_mul hq hy' s
  have h₂ : (volume.withDensity (sizeDensity q)).withDensity (fun s => ENNReal.ofReal (s^1*(1-s)^(y-1))) = volume.withDensity (weighted q y) := by
    rw [← withDensity_mul _ (measurable_sizeDensity h.measurable) mw]
    exact congrArg _ (funext fun s => sizeDensity_mul hq hy' s)
  unfold jumpLaw proportional
  rw [h₁,h₂,ite_eq_left ⟨(ENNReal.ofReal_pos.mpr hm).ne',ENNReal.ofReal_ne_top⟩]

/-- The moments of a posterior jump, as extended integrals. -/
theorem lintegral_jump (h : Near q q₀ C α κ) (hα : 0 < α) (hκ : 0 ≤ κ) (hq : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ q s) (y₀ : ℝ) (k : ℕ) {y : ℕ} (hy : κ < y) (hy' : 1 ≤ y) (hm : 0 < HazardMoments.moment q 0 y) : ∫⁻ s, ENNReal.ofReal (s^k) ∂jumpLaw q y₀ y = ENNReal.ofReal (HazardMoments.moment q k y/HazardMoments.moment q 0 y) := by
  have mk : Measurable fun s : ℝ => ENNReal.ofReal (s^k) := (measurable_id.pow_const k).ennreal_ofReal
  rw [jumpLaw_eq h hα hκ hq y₀ hy hy' hm,lintegral_smul_measure,lintegral_withDensity_eq_lintegral_mul _ (measurable_weighted h.measurable _) mk,smul_eq_mul,div_eq_inv_mul,ENNReal.ofReal_mul (inv_nonneg.mpr hm.le),ENNReal.ofReal_inv_of_pos hm,← lintegral_weighted h hα hκ hq k hy]
  exact congrArg _ (lintegral_congr fun s => mul_comm _ _)

theorem ae_jump_unit_mem_Ioo (h : Near q q₀ C α κ) (hα : 0 < α) (hκ : 0 ≤ κ)
    (hq : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ q s) (y₀ : ℝ) {y : ℕ} (hy : κ < y) (hy' : 1 ≤ y)
      (hm : 0 < HazardMoments.moment q 0 y) : ∀ᵐ s ∂jumpLaw q y₀ y, s ∈ Ioo (0 : ℝ) 1 := by
  rw [jumpLaw_eq h hα hκ hq y₀ hy hy' hm]
  refine Measure.ae_smul_measure ?_ _
  refine (ae_withDensity_iff (measurable_weighted h.measurable _)).mpr (ae_of_all _ fun s hs => ?_)
  by_contra h'
  exact hs (indicator_of_notMem h' _)

theorem jump_integrable (h : Near q q₀ C α κ) (hα : 0 < α) (hκ : 0 ≤ κ) (hq : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ q s) (y₀ : ℝ) (k : ℕ) {y : ℕ} (hy : κ < y) (hy' : 1 ≤ y) (hm : 0 < HazardMoments.moment q 0 y) : Integrable (fun s => s^k) (jumpLaw q y₀ y) :=
  Integrable.of_bound (measurable_id.pow_const k).aestronglyMeasurable 1
      ((ae_jump_unit_mem_Ioo h hα hκ hq y₀ hy hy' hm).mono fun s hs => by
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hs.1.le _)]
    exact pow_le_one₀ hs.1.le hs.2.le)

/-- The moments of a posterior jump. -/
theorem integral_jumpLaw_eq_moment (h : Near q q₀ C α κ) (hα : 0 < α) (hκ : 0 ≤ κ)
    (hq : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ q s) (y₀ : ℝ) (k : ℕ) {y : ℕ} (hy : κ < y) (hy' : 1 ≤ y)
      (hm : 0 < HazardMoments.moment q 0 y) : ∫ s, s^k ∂jumpLaw q y₀ y =
        HazardMoments.moment q k y/HazardMoments.moment q 0 y := by
  have h₁ : 0 ≤ HazardMoments.moment q k y := setIntegral_nonneg measurableSet_Ioo fun s hs => mul_nonneg (mul_nonneg (pow_nonneg hs.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)) (hq s hs)
  rw [integral_eq_lintegral_of_nonneg_ae
      ((ae_jump_unit_mem_Ioo h hα hκ hq y₀ hy hy' hm).mono fun s hs => pow_nonneg hs.1.le _)
        (measurable_id.pow_const k).aestronglyMeasurable,lintegral_jump h hα hκ hq y₀ k hy hy'
          hm,ENNReal.toReal_ofReal (div_nonneg h₁ hm.le)]

end NonparametricBayes.JumpMoments
