/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.CenteredExample

/-! # Failure of the centered replacement at the stated constants
Bhattacharya, Pati, and Yang (2019), remark immediately preceding
Theorem 3.1, p. 47. On the first atom the remote component receives
at least half the posterior. Its affinity is below the printed cutoff.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes.CenteredExample
open NonparametricBayes.Hellinger NonparametricBayes.ResidualExample

theorem posterior_le :
    Real.exp (-72) * Real.exp (-80*a) ≤
      (1-Real.exp (-72)) * Real.exp (-150*a) := by
  have h : Real.exp (-72) ≤ 1/2 := by
    rw [Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 72])
  rw [← Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (show 2⁻¹ ≤ 1-Real.exp (-72) by linarith)
    (Real.exp_pos _).le)
  rw [← div_eq_inv_mul,le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  have hi : 2 ≤ Real.exp (-150*a - (-72 + -80*a)) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    norm_num [a]
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at hi
  rwa [mul_comm]

theorem le_posterior_half (F : Measure (Fin 3)) :
    ENNReal.ofReal (1/2) ≤ weightedUpdate prior (fun θ => powerWeight (density 0 θ) a) F tail := by
  have h0 : ref 0 ∈ Ioo (0:ℝ≥0∞) ∞ := by
    rw [ref,trueLaw_zero]
    exact ⟨ENNReal.ofReal_pos.mpr (by norm_num),ENNReal.ofReal_lt_top⟩
  rw [← weightedUpdate_power_div prior F (density 0) a h0]
  let w := relativePower density ref a 0
  change _ ≤ weightedUpdate prior w F tail
  have h1 : w 1 = ENNReal.ofReal (Real.exp (-80*a)) := by
    apply weight_eq trueLaw_zero
    change alternative 8 {0} = _
    rw [alternative_zero]
    norm_num [info]
  have h2 : w 2 = ENNReal.ofReal (Real.exp (-150*a)) := remote_weight_eq trueLaw_zero (by decide)
  let u := Real.exp (-72) * Real.exp (-80*a)
  let v := (1-Real.exp (-72)) * Real.exp (-150*a)
  have hu : 0 < u := by unfold u;positivity
  have huv : u ≤ v := posterior_le
  have hv := hu.trans_le huv
  have hn : 0 ≤ 1-Real.exp (-72) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
  have he : (∫⁻ θ, w θ ∂prior) = ENNReal.ofReal (u+v) := by
    rw [prior,lintegral_add_measure,lintegral_smul_measure,lintegral_smul_measure,
      lintegral_dirac,lintegral_dirac,smul_eq_mul,smul_eq_mul,h1,h2,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_mul hn,
      ENNReal.ofReal_add hu.le hv.le]
  have hd : (∫⁻ θ, w θ ∂prior) ∈ Ioo (0:ℝ≥0∞) ∞ := by
    rw [he]
    exact ⟨ENNReal.ofReal_pos.mpr (add_pos hu hv), ENNReal.ofReal_lt_top⟩
  refine le_trans ?_ (measure_mono (singleton_subset_iff.mpr two_mem_tail))
  rw [weightedUpdate_apply hd (measurableSet_singleton _)]
  apply (ENNReal.le_div_iff_mul_le (.inl hd.1.ne') (.inl hd.2.ne)).mpr
  have hπ : prior {2} = ENNReal.ofReal (1-Real.exp (-72)) := by simp [prior]
  rw [he,Measure.restrict_singleton,hπ,lintegral_smul_measure,lintegral_dirac,smul_eq_mul,h2,
    ← ENNReal.ofReal_mul hn,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2)]
  apply ENNReal.ofReal_le_ofReal
  change 1/2 * (u+v) ≤ v
  linarith

theorem centered_counterexample (F : Kernel (Fin 3) (Fin 3)) [IsMarkovKernel F] :
    (∀ θ, kl trueLaw (model 0) ≤ kl trueLaw (model θ)) ∧
    ENNReal.ofReal (Real.exp (-72)) ≤ prior centeredBall ∧
    ENNReal.ofReal (2/((2-1+1/72)^2*72)) <
      trueLaw {z | ENNReal.ofReal (Real.exp (-(1/72*72))) <
        updateKernel prior (poweredWeights density a)
          (measurable_poweredWeights (measurable_of_finite _) a) F z tail} := by
  refine ⟨fun θ => ?_,le_centered_mass,?_⟩
  · change kl trueLaw trueLaw ≤ _
    simp [kl,InformationTheory.klDiv_self]
  have hx : Real.exp (-(1/72*72)) < 1/2 := by
    rw [Real.exp_neg,inv_eq_one_div]
    apply one_div_lt_one_div_of_lt (by norm_num)
    have h := Real.add_one_lt_exp (by norm_num : (1:ℝ) ≠ 0)
    norm_num at h ⊢
    exact h
  refine lt_of_lt_of_le (b := trueLaw {0}) ?_ (measure_mono (singleton_subset_iff.mpr ?_))
  · rw [trueLaw_zero,ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<1/2)]
    norm_num
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<1/2)).mpr hx)
    (le_posterior_half (F 0))

end NonparametricBayes.CenteredExample
