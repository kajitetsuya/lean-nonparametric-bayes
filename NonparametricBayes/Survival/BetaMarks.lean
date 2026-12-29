/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.CoxFormulas
public import Mathlib.Probability.Distributions.Beta

/-! # Beta laws of the jumps
GV (2017), Definition 13.3, p. 399, and Theorem 13.5, p. 400. The beta law with parameters a and b is a point mass at zero if a is not positive, and a point mass at one if a is positive and b is not. The likelihood s^k (1-s)^m changes the beta parameters (a,b) to (a+k,b+m).
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes.BetaMarks
open CoxFormulas

open Classical in
/-- The beta law with the degenerate cases. -/
def betaMark (a b : ℝ) : Measure ℝ := if 0 < a then (if 0 < b then betaMeasure a b else Measure.dirac 1) else Measure.dirac 0

theorem betaMark_eq_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : betaMark a b =
    betaMeasure a b := by rw [betaMark,ite_eq_left ha,ite_eq_left hb]

theorem betaMark_one {a b : ℝ} (ha : 0 < a) (hb : ¬0 < b) : betaMark a b = Measure.dirac 1 := by rw [betaMark,ite_eq_left ha,ite_eq_right hb]

instance (a b : ℝ) : IsProbabilityMeasure (betaMark a b) := by
  unfold betaMark
  split_ifs with ha hb
  · exact isProbabilityMeasureBeta ha hb
  · infer_instance
  · infer_instance

theorem ae_betaMark_unit_mem_Icc (a b : ℝ) : ∀ᵐ s ∂betaMark a b, s ∈ Icc (0 : ℝ) 1 := by
  unfold betaMark
  split_ifs with ha hb
  · refine (ae_withDensity_iff (measurable_betaPDFReal a b).ennreal_ofReal).mpr (ae_of_all _ fun s hs => ?_)
    by_contra h
    refine hs ?_
    rw [betaPDFReal,ite_eq_right fun h' => h ⟨h'.1.le,h'.2.le⟩,ENNReal.ofReal_zero]
  · exact (ae_dirac_iff (p := fun s : ℝ => s ∈ Icc (0 : ℝ) 1) measurableSet_Icc).mpr (by simp)
  · exact (ae_dirac_iff (p := fun s : ℝ => s ∈ Icc (0 : ℝ) 1) measurableSet_Icc).mpr (by simp)

/-- The unnormalized beta density. -/
def kernelDensity (a b s : ℝ) : ℝ≥0∞ := (Ioo (0 : ℝ) 1).indicator (fun s => ENNReal.ofReal (s^(a-1)*(1-s)^(b-1))) s

theorem measurable_kernelDensity (a b : ℝ) : Measurable (kernelDensity a b) := by
  have h₁ : Measurable fun s : ℝ => ENNReal.ofReal (s^(a-1)*(1-s)^(b-1)) := ((measurable_id.pow_const _).mul ((measurable_const.sub measurable_id).pow_const _)).ennreal_ofReal
  exact h₁.indicator measurableSet_Ioo

theorem kernelDensity_mul (a b : ℝ) (k m : ℕ) (s : ℝ) : kernelDensity a b s*ENNReal.ofReal (s^k*(1-s)^m) = kernelDensity (a+k) (b+m) s := by
  unfold kernelDensity
  by_cases hs : s ∈ Ioo (0 : ℝ) 1
  · have h₁ : 0 < 1-s := sub_pos.mpr hs.2
    rw [indicator_of_mem hs,indicator_of_mem hs,← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hs.1.le _) (Real.rpow_nonneg h₁.le _))]
    congr 1
    rw [show a+k-1 = a-1+k by ring,show b+m-1 = b-1+m by ring,Real.rpow_add hs.1,Real.rpow_add h₁,Real.rpow_natCast,Real.rpow_natCast]
    ring
  · rw [indicator_of_notMem hs,indicator_of_notMem hs,zero_mul]

theorem betaMeasure_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : betaMeasure a b = ENNReal.ofReal (1/beta a b) • volume.withDensity (kernelDensity a b) := by
  have hm : Measurable (kernelDensity a b) := measurable_kernelDensity a b
  rw [← withDensity_smul _ hm]
  refine withDensity_congr_ae (ae_of_all _ fun s => ?_)
  change ENNReal.ofReal (betaPDFReal a b s) = ENNReal.ofReal (1/beta a b)*kernelDensity a b s
  unfold kernelDensity betaPDFReal
  by_cases hs : s ∈ Ioo (0 : ℝ) 1
  · rw [indicator_of_mem hs,ite_eq_left (show 0 < s ∧ s < 1 from hs),← ENNReal.ofReal_mul (one_div_nonneg.mpr (beta_pos ha hb).le),mul_assoc]
  · rw [indicator_of_notMem hs,ite_eq_right (show ¬(0 < s ∧ s < 1) from hs),ENNReal.ofReal_zero,mul_zero]

/-- A law that is proportional to a multiple of a probability law. -/
theorem proportional_eq {Y : Type*} [MeasurableSpace Y] {μ P : Measure Y} [IsProbabilityMeasure P] {w : Y → ℝ≥0∞} {r : ℝ≥0∞} (hr : r ≠ 0) (hr' : r ≠ ⊤) (h : μ.withDensity w = r • P) (y₀ : Y) : proportional μ w y₀ = P := by
  classical
  have h₁ : ∫⁻ y, w y ∂μ = r := by
    have h₂ := congrArg (fun M : Measure Y => M univ) h
    simpa only [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,smul_apply,measure_univ,smul_eq_mul,mul_one] using h₂
  rw [proportional,h₁,ite_eq_left ⟨hr,hr'⟩,h,smul_smul,ENNReal.inv_mul_cancel hr hr',one_smul]

/-- The law proportional to the unnormalized beta density times the likelihood. -/
theorem proportional_kernel_eq {a b : ℝ} {k m : ℕ} (ha : 0 < a+k) (hb : 0 < b+m) {r : ℝ≥0∞}
    (hr : r ≠ 0) (hr' : r ≠ ⊤) (y₀ : ℝ) :
    proportional (r • volume.withDensity (kernelDensity a b)) (fun s => ENNReal.ofReal (s^k*(1-s)^m)) y₀ = betaMark (a+k) (b+m) := by
  have := isProbabilityMeasureBeta ha hb
  have hc : 0 < 1/beta (a+k) (b+m) := one_div_pos.mpr (beta_pos ha hb)
  have h₀ : ENNReal.ofReal (1/beta (a+k) (b+m)) ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hm : Measurable (kernelDensity a b) := measurable_kernelDensity a b
  have hw : Measurable fun s : ℝ => ENNReal.ofReal (s^k*(1-s)^m) := ((measurable_id.pow_const k).mul ((measurable_const.sub measurable_id).pow_const m)).ennreal_ofReal
  rw [betaMark_eq_betaMeasure ha hb]
  refine proportional_eq (r := r*(ENNReal.ofReal (1/beta (a+k) (b+m)))⁻¹) (mul_ne_zero hr (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)) (ENNReal.mul_ne_top hr' (ENNReal.inv_ne_top.mpr h₀)) ?_ y₀
  rw [withDensity_smul_measure,← withDensity_mul _ hm hw,betaMeasure_eq ha hb,smul_smul,mul_assoc,ENNReal.inv_mul_cancel h₀ ENNReal.ofReal_ne_top,mul_one]
  congr 2
  funext s
  exact kernelDensity_mul a b k m s

/-- The update of the beta parameters. -/
theorem proportional_beta_eq {a b : ℝ} (ha : 0 < a) {k m : ℕ} (hm : 0 < b ∨ m = 0) (y₀ : ℝ) :
    proportional (betaMark a b) (fun s => ENNReal.ofReal (s^k*(1-s)^m)) y₀ =
      betaMark (a+k) (b+m) := by
  have ha' : 0 < a+k := add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg k)
  by_cases hb : 0 < b
  · rw [betaMark_eq_betaMeasure ha hb,betaMeasure_eq ha hb]
    exact proportional_kernel_eq ha' (add_pos_of_pos_of_nonneg hb (Nat.cast_nonneg m))
        (ENNReal.ofReal_pos.mpr (one_div_pos.mpr (beta_pos ha hb))).ne' ENNReal.ofReal_ne_top y₀
  · obtain rfl := hm.resolve_left hb
    rw [betaMark_one ha hb,Nat.cast_zero,add_zero,betaMark_one ha' hb]
    refine proportional_eq (r := 1) one_ne_zero ENNReal.one_ne_top ?_ y₀
    rw [one_smul]
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf,lintegral_dirac' _ hf,lintegral_dirac' _ (by fun_prop)]
    simp

/-- The density c(x)s⁻¹(1-s)^(c(x)-1) of the beta process on the unit interval. -/
def betaDensity (c : ℝ → ℝ) (p : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal (c p.1)*kernelDensity 0 (c p.1) p.2

theorem measurable_betaDensity {c : ℝ → ℝ} (hc : Measurable c) : Measurable (betaDensity c) := by
  have h₁ : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (p.2^((0 : ℝ)-1)*(1-p.2)^(c p.1-1)) :=
    ((measurable_snd.pow_const _).mul ((measurable_const.sub measurable_snd).pow ((hc.comp measurable_fst).sub_const 1))).ennreal_ofReal
  have h₂ : Measurable ((Prod.snd ⁻¹' Ioo (0 : ℝ) 1 : Set (ℝ × ℝ)).indicator fun p => ENNReal.ofReal (p.2^((0 : ℝ)-1)*(1-p.2)^(c p.1-1))) := h₁.indicator (measurable_snd measurableSet_Ioo)
  exact (hc.comp measurable_fst).ennreal_ofReal.mul h₂

/-- The kernel c(x)s⁻¹(1-s)^(c(x)-1) ds of the beta process. -/
def betaKernel (c : ℝ → ℝ) : Kernel ℝ ℝ := (Kernel.const ℝ volume).withDensity fun x s => betaDensity c (x,s)

theorem kernelDensity_lt_top (a b s : ℝ) : kernelDensity a b s < ⊤ := by
  unfold kernelDensity
  by_cases hs : s ∈ Ioo (0 : ℝ) 1
  · rw [indicator_of_mem hs]
    exact ENNReal.ofReal_lt_top
  · rw [indicator_of_notMem hs]
    exact ENNReal.zero_lt_top

instance (c : ℝ → ℝ) : IsSFiniteKernel (betaKernel c) := Kernel.IsSFiniteKernel.withDensity _ fun _ _ => (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (kernelDensity_lt_top _ _ _)).ne

theorem betaKernel_apply {c : ℝ → ℝ} (hc : Measurable c) (x : ℝ) : betaKernel c x = ENNReal.ofReal (c x) • volume.withDensity (kernelDensity 0 (c x)) := by
  have hm : Measurable (Function.uncurry fun x s => betaDensity c (x,s)) := measurable_betaDensity hc
  rw [betaKernel,Kernel.withDensity_apply _ hm,Kernel.const_apply]
  have h : (fun s => betaDensity c (x,s)) = ENNReal.ofReal (c x) • kernelDensity 0 (c x) := rfl
  rw [h,withDensity_smul _ (measurable_kernelDensity 0 (c x))]

theorem ae_betaKernel_unit_mem_Icc {c : ℝ → ℝ} (hc : Measurable c) (x : ℝ) : ∀ᵐ s ∂betaKernel c x,
    s ∈ Icc (0 : ℝ) 1 := by
  rw [betaKernel_apply hc]
  refine Measure.ae_smul_measure ?_ _
  refine (ae_withDensity_iff (measurable_kernelDensity 0 (c x))).mpr (ae_of_all _ fun s hs => ?_)
  by_contra h
  exact hs (indicator_of_notMem (fun h' => h (Ioo_subset_Icc_self h')) _)

theorem sigmaFinite_betaKernel {c : ℝ → ℝ} (hc : Measurable c) (x : ℝ) : SigmaFinite (betaKernel c x) := by
  have hm : Measurable (Function.uncurry fun x s => betaDensity c (x,s)) := measurable_betaDensity hc
  rw [betaKernel,Kernel.withDensity_apply _ hm,Kernel.const_apply]
  exact SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun s => (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (kernelDensity_lt_top _ _ _)).ne)

/-- The mean of the jump sizes is one. -/
theorem lintegral_betaKernel_eq_one {c : ℝ → ℝ} (hc : Measurable c) {x : ℝ} (hx : 0 < c x) : ∫⁻ s,
    ENNReal.ofReal s ∂betaKernel c x = 1 := by
  have h₁ : (0 : ℝ) < 0+(1 : ℕ) := by simp
  have h₂ : 0 < c x+(0 : ℕ) := by simpa using hx
  have := isProbabilityMeasureBeta h₁ h₂
  have h₃ : beta (0+(1 : ℕ)) (c x+(0 : ℕ)) = 1/c x := by
    rw [beta]
    simp only [Nat.cast_one,Nat.cast_zero,zero_add,add_zero,Real.Gamma_one,one_mul]
    rw [add_comm,Real.Gamma_add_one hx.ne',div_eq_div_iff (mul_pos hx (Real.Gamma_pos_of_pos hx)).ne' hx.ne']
    ring
  have h₄ : ∀ s, kernelDensity 0 (c x) s*ENNReal.ofReal s = kernelDensity (0+(1 : ℕ)) (c x+(0 : ℕ)) s := fun s => by
    rw [← kernelDensity_mul 0 (c x) 1 0 s]
    simp only [pow_one,pow_zero,mul_one]
  have h₅ := betaMeasure_eq h₁ h₂
  have h₆ : (1 : ℝ≥0∞) = ENNReal.ofReal (c x)*∫⁻ s, kernelDensity (0+(1 : ℕ)) (c x+(0 : ℕ)) s := by
    have h₇ := congrArg (fun M : Measure ℝ => M univ) h₅
    rw [h₃,one_div_one_div] at h₇
    simpa only [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,smul_apply,measure_univ,smul_eq_mul] using h₇
  rw [betaKernel_apply hc,lintegral_smul_measure,lintegral_withDensity_eq_lintegral_mul _ (measurable_kernelDensity 0 (c x)) ENNReal.measurable_ofReal,smul_eq_mul,h₆]
  congr 1
  exact lintegral_congr h₄

/-- The new jump at a failure time. -/
theorem proportional_new_eq {c : ℝ → ℝ} (hc : Measurable c) {x : ℝ} (hx : 0 < c x) {k m : ℕ}
    (hk : 0 < k) (y₀ : ℝ) :
      proportional (betaKernel c x) (fun s => ENNReal.ofReal (s^k*(1-s)^m)) y₀ =
        betaMark k (c x+m) := by
  rw [betaKernel_apply hc,
      proportional_kernel_eq (by rw [zero_add]; exact Nat.cast_pos.mpr hk)
        (add_pos_of_pos_of_nonneg hx (Nat.cast_nonneg m)) (ENNReal.ofReal_pos.mpr hx).ne'
          ENNReal.ofReal_ne_top,zero_add]

end NonparametricBayes.BetaMarks
