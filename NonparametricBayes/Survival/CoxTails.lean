/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.CoxNorming
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # An upper bound for the norming constants of the jumps
GV (2017), Theorem 13.36, p. 427. For every relative risk w ≤ exp(m), the norming constant of a jump is at most a constant times m w/R. This controls the posterior density of the regression coefficient far away from the true value.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonparametricBayes.CoxTails
open HazardMoments hiding moment
open CoxFactors CoxNorming

theorem power_gap_le {w R s : ℝ} (hw : 0 < w) (hR : w ≤ R) (hs : s ∈ Ioo (0 : ℝ) 1) :
    (1-s)^(R-w)*(1-(1-s)^w) ≤ w/R := by
  have p := sub_pos.mpr hs.2
  have hR₀ := hw.trans_le hR
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := (R-w)/R) (w₂ := w/R) (p₁ := (1-s)^R) (p₂ := 1) (div_nonneg (sub_nonneg.mpr hR) hR₀.le) (by positivity) (Real.rpow_nonneg p.le _) zero_le_one (by field_simp; ring)
  rw [← Real.rpow_mul p.le,mul_div_cancel₀ _ hR₀.ne',Real.one_rpow,mul_one,mul_one] at h
  have e : (1-s)^(R-w)*(1-(1-s)^w) = (1-s)^(R-w)-(1-s)^R := by rw [mul_sub,mul_one,← Real.rpow_add p,sub_add_cancel]
  have h₁ : (R-w)/R*(1-s)^R ≤ (1-s)^R := mul_le_of_le_one_left (Real.rpow_nonneg p.le _) ((div_le_one hR₀).mpr (by linarith))
  rw [e]
  linarith

theorem failure_le {w s : ℝ} (hw : 0 < w) (hs : 0 < s) (hs' : s ≤ 1/2) : 1-(1-s)^w ≤ 2*w*s := by
  have p : 0 < 1-s := by linarith
  have h₁ := Real.add_one_le_exp (Real.log (1-s)*w)
  rw [← Real.rpow_def_of_pos p] at h₁
  have h₂ := Real.one_sub_inv_le_log_of_pos p
  have h₃ : (1-s)⁻¹ ≤ 1+2*s := by
    rw [inv_le_iff_one_le_mul₀ p]
    nlinarith
  have h₄ : -(2*s) ≤ Real.log (1-s) := by linarith
  have h₅ := mul_le_mul_of_nonneg_right h₄ hw.le
  linarith

theorem integral_power {y : ℝ} (hy : 0 < y+1) : IntegrableOn (fun s : ℝ => (1-s)^y) (Ioo 0 1) ∧ ∫ s in Ioo (0 : ℝ) 1, (1-s)^y = 1/(y+1) := by
  have h₁ := integrableOn_rpow_mul_one one_pos hy
  have h₂ := integral_beta one_pos hy
  simp only [sub_self,Real.rpow_zero,one_mul,add_sub_cancel_right] at h₁ h₂
  exact ⟨h₁,h₂.trans (beta_one hy)⟩

theorem integral_root {θ : ℝ} (hθ : 0 < θ) : IntegrableOn (fun s : ℝ => s^(θ-1)) (Ioo 0 1) ∧ ∫ s in Ioo (0 : ℝ) 1, s^(θ-1) = 1/θ := by
  have h₁ := integrableOn_rpow_mul_one hθ one_pos
  have h₂ := integral_beta hθ one_pos
  simp only [sub_self,Real.rpow_zero,mul_one] at h₁ h₂
  refine ⟨h₁,h₂.trans ?_⟩
  rw [beta,Real.Gamma_one,mul_one,Real.Gamma_add_one hθ.ne']
  have := (Real.Gamma_pos_of_pos hθ).ne'
  field_simp

/-- An upper bound for the norming constant that holds for all relative risks. -/
theorem norming_le {q : ℝ → ℝ} {q₀ A B C α κ : ℝ} (h : Near q q₀ C α κ)
    (hq : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ q s) (hA : |q₀| ≤ A) (hC : 0 ≤ C) (hα : 0 < α) (hκ : 0 ≤ κ)
    (hi : IntegrableOn q (Ioo 0 1)) (hB : ∫ s in Ioo (0 : ℝ) 1, q s ≤ B) {w R m : ℝ} (hw : 0 < w) (hR : w ≤ R) (hm : 1 ≤ m) (hwm : w ≤ Real.exp m) :
    norming q w R ≤ (12*(A+C*2^κ)+2*B)*(m*(w/R)) := by
  have hR₀ := hw.trans_le hR
  have hA₀ : 0 ≤ A := (abs_nonneg _).trans hA
  have hm₀ : 0 < m := by linarith
  obtain ⟨A',hA'⟩ : ∃ A', A' = A+C*2^κ := ⟨_,rfl⟩
  have hA₁ : 0 ≤ A' := by rw [hA']; positivity
  have hwR : 0 < w/R := div_pos hw hR₀
  have hB₀ : 0 ≤ B := (setIntegral_nonneg measurableSet_Ioo hq).trans hB
  have hsmall (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) (hs' : s ≤ 1/2) : q s ≤ A' := by
    have p := sub_pos.mpr hs.2
    have h₁ := (abs_le.mp (h.bound s hs)).2
    have h₂ : s^α ≤ 1 := Real.rpow_le_one hs.1.le hs.2.le hα.le
    have h₃ : (1-s)^(-κ) ≤ 2^κ := by
      rw [Real.rpow_neg p.le,← Real.inv_rpow p.le]
      exact Real.rpow_le_rpow (inv_nonneg.mpr p.le) ((inv_le_comm₀ p two_pos).mpr (by linarith)) hκ
    have h₄ : C*s^α*(1-s)^(-κ) ≤ C*1*2^κ := mul_le_mul (mul_le_mul_of_nonneg_left h₂ hC) h₃ (Real.rpow_nonneg p.le _) (by linarith)
    have h₅ := (abs_le.mp hA).2
    linarith
  -- a common reduction to a bound for small jumps
  have key {G : ℝ → ℝ} (hG : IntegrableOn G (Ioo 0 1)) (hG₀ : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ G s) (hG₁ : ∀ s ∈ Ioo (0 : ℝ) 1, s ≤ 1/2 → weight w R s ≤ G s) (hG₂ : ∫ s in Ioo (0 : ℝ) 1, G s ≤ 12*(m*(w/R))) :
      norming q w R ≤ (12*A'+2*B)*(m*(w/R)) := by
    have hu : IntegrableOn (fun s => A'*G s+2*(w/R)*q s) (Ioo 0 1) := (hG.const_mul A').add (hi.const_mul (2*(w/R)))
    have hW (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : 0 ≤ weight w R s := mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) (ratio_nonneg hw.le hs)
    have h₁ : norming q w R ≤ ∫ s in Ioo (0 : ℝ) 1, A'*G s+2*(w/R)*q s := by
      rw [norming_eq]
      refine integral_mono_of_nonneg ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs => mul_nonneg (hW s hs) (hq s hs))) hu ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs => ?_))
      change weight w R s*q s ≤ A'*G s+2*(w/R)*q s
      rcases le_total s (1/2) with h₂ | h₂
      · have h₃ := mul_le_mul (hG₁ s hs h₂) (hsmall s hs h₂) (hq s hs) (hG₀ s hs)
        have h₄ : 0 ≤ 2*(w/R)*q s := mul_nonneg (by positivity) (hq s hs)
        linarith
      · have h₃ : weight w R s ≤ 2*(w/R) := by
          have e : weight w R s = (1-s)^(R-w)*(1-(1-s)^w)*s⁻¹ := by rw [weight,CoxFactors.ratio]; ring
          have h₄ : s⁻¹ ≤ 2 := (inv_le_comm₀ hs.1 two_pos).mpr (by linarith)
          rw [e,mul_comm 2]
          exact mul_le_mul (power_gap_le hw hR hs) h₄ (inv_nonneg.mpr hs.1.le) hwR.le
        have h₄ := mul_le_mul_of_nonneg_right h₃ (hq s hs)
        have h₅ := mul_nonneg hA₁ (hG₀ s hs)
        linarith
    rw [integral_add (hG.const_mul A') (hi.const_mul (2*(w/R))),integral_const_mul,integral_const_mul] at h₁
    have h₂ := mul_le_mul_of_nonneg_left hG₂ hA₁
    have h₃ := mul_le_mul_of_nonneg_left hB (show 0 ≤ 2*(w/R) by positivity)
    have h₄ : 2*(w/R)*B ≤ 2*(w/R)*B*m := le_mul_of_one_le_right (by positivity) hm
    linarith
  rw [← hA']
  rcases le_total w (R-w) with hy | hy
  · have hy₀ : 0 < R-w := hw.trans_le hy
    obtain ⟨i₁,i₂⟩ := integral_power (y := R-w) (by linarith)
    refine key (G := fun s => 2*w*(1-s)^(R-w)) (i₁.const_mul _) (fun s hs => mul_nonneg (by linarith) (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)) (fun s hs hs' => ?_) ?_
    · have h₁ : CoxFactors.ratio w s ≤ 2*w := (div_le_iff₀ hs.1).mpr (failure_le hw hs.1 hs')
      rw [weight,mul_comm]
      exact mul_le_mul_of_nonneg_right h₁ (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
    · rw [integral_const_mul,i₂]
      have h₁ : 1/(R-w+1) ≤ 2/R := by
        rw [div_le_div_iff₀ (by linarith) hR₀]
        linarith
      have h₂ : 4*(w/R) ≤ 12*(m*(w/R)) := by nlinarith
      calc _ ≤ 2*w*(2/R) := mul_le_mul_of_nonneg_left h₁ (by linarith)
        _ = 4*(w/R) := by ring
        _ ≤ _ := h₂
  · have hθ : 0 < 1/m := by positivity
    have hθ' : 1/m ≤ 1 := (div_le_one hm₀).mpr hm
    obtain ⟨i₁,i₂⟩ := integral_root hθ
    refine key (G := fun s => (2*w)^(1/m)*s^(1/m-1)) (i₁.const_mul _) (fun s hs => mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hs.1.le _)) (fun s hs hs' => ?_) ?_
    · have p := sub_pos.mpr hs.2
      have h₁ : (1-s)^(R-w) ≤ 1 := Real.rpow_le_one p.le (by linarith [hs.1]) (by linarith)
      have h₂ : 1-(1-s)^w ≤ (2*w*s)^(1/m) := by
        have h₃ := failure_le hw hs.1 hs'
        have h₄ : 1-(1-s)^w ≤ 1 := by linarith [Real.rpow_nonneg p.le w]
        rcases le_total (2*w*s) 1 with h₅ | h₅
        · have h₆ := Real.rpow_le_rpow_of_exponent_ge (mul_pos (by linarith) hs.1) h₅ hθ'
          rw [Real.rpow_one] at h₆
          exact h₃.trans h₆
        · exact h₄.trans (Real.one_le_rpow h₅ hθ.le)
      have h₃ : CoxFactors.ratio w s ≤ (2*w)^(1/m)*s^(1/m-1) := by
        rw [CoxFactors.ratio,div_le_iff₀ hs.1,mul_assoc,← Real.rpow_add_one hs.1.ne',sub_add_cancel,← Real.mul_rpow (by linarith) hs.1.le]
        exact h₂
      rw [weight]
      exact (mul_le_of_le_one_left (ratio_nonneg hw.le hs) h₁).trans h₃
    · rw [integral_const_mul,i₂,one_div_one_div]
      have h₁ : (2*w)^(1/m) ≤ 6 := by
        rw [Real.mul_rpow (by norm_num) hw.le]
        have h₂ : (2 : ℝ)^(1/m) ≤ 2 := by
          have := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) hθ'
          rwa [Real.rpow_one] at this
        have h₃ : w^(1/m) ≤ 3 := by
          have h₄ := Real.rpow_le_rpow hw.le hwm hθ.le
          rw [← Real.exp_mul,mul_one_div_cancel hm₀.ne'] at h₄
          linarith [Real.exp_one_lt_d9]
        exact (mul_le_mul h₂ h₃ (Real.rpow_nonneg hw.le _) (by norm_num)).trans (by norm_num)
      have h₂ : 1/2 ≤ w/R := by
        rw [div_le_div_iff₀ two_pos hR₀]
        linarith
      have h₃ := mul_le_mul_of_nonneg_right h₁ hm₀.le
      have h₄ := mul_le_mul_of_nonneg_left h₂ hm₀.le
      linarith

end NonparametricBayes.CoxTails
end
