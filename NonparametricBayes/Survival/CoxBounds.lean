/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.CoxTails

/-! # The Poisson factor of the posterior density, and a lower bound for the norming constants
GV (2017), Theorem 13.36, p. 427. The Poisson factor is exp(-ρ), where ρ is the integral over time of the function `cost` at the total relative risk R. This function grows at most like √R, and it changes by at most a constant times the relative change of R.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonparametricBayes.CoxBounds
open HazardMoments hiding moment
open CoxFactors CoxNorming CoxTails

theorem small_le {q : ℝ → ℝ} {q₀ A C α κ : ℝ} (h : Near q q₀ C α κ) (hA : |q₀| ≤ A) (hC : 0 ≤ C) (hα : 0 < α) (hκ : 0 ≤ κ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hs' : s ≤ 1/2) : q s ≤ A+C*2^κ := by
  have p := sub_pos.mpr hs.2
  have h₁ := (abs_le.mp (h.bound s hs)).2
  have h₂ : s^α ≤ 1 := Real.rpow_le_one hs.1.le hs.2.le hα.le
  have h₃ : (1-s)^(-κ) ≤ 2^κ := by
    rw [Real.rpow_neg p.le,← Real.inv_rpow p.le]
    exact Real.rpow_le_rpow (inv_nonneg.mpr p.le) ((inv_le_comm₀ p two_pos).mpr (by linarith)) hκ
  have h₄ : C*s^α*(1-s)^(-κ) ≤ C*1*2^κ := mul_le_mul (mul_le_mul_of_nonneg_left h₂ hC) h₃ (Real.rpow_nonneg p.le _) (by linarith)
  have h₅ := (abs_le.mp hA).2
  linarith

/-- The exponent of the Poisson factor at one time, for the total relative risk R. -/
def cost (q : ℝ → ℝ) (R : ℝ) : ℝ := ∫ s in Ioo (0 : ℝ) 1, CoxFactors.ratio R s*q s

variable {q : ℝ → ℝ} {q₀ A B C α κ : ℝ}

theorem integrableOn_ratio_mul (hi : IntegrableOn q (Ioo 0 1)) {R : ℝ} (hR : 0 ≤ R) :
    IntegrableOn (fun s => CoxFactors.ratio R s*q s) (Ioo 0 1) := by
  have hm : Measurable (CoxFactors.ratio R) := (measurable_const.sub ((measurable_const.sub measurable_id).pow_const R)).div measurable_id
  refine Integrable.bdd_mul (c := 1+R) hi hm.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs => ?_))
  rw [Real.norm_of_nonneg (ratio_nonneg hR hs)]
  exact ratio_le hR hs

theorem cost_nonneg (hq : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ q s) {R : ℝ} (hR : 0 ≤ R) : 0 ≤ cost q R :=
  setIntegral_nonneg measurableSet_Ioo fun s hs => mul_nonneg (ratio_nonneg hR hs) (hq s hs)

theorem cost_diff (hi : IntegrableOn q (Ioo 0 1)) {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) : cost q (R+δ)-cost q R = norming q δ (R+δ) := by
  rw [cost,cost,norming_eq,
      ← integral_sub (integrableOn_ratio_mul hi (add_nonneg hR hδ)) (integrableOn_ratio_mul hi hR)]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  have p := sub_pos.mpr hs.2
  change CoxFactors.ratio (R+δ) s*q s-CoxFactors.ratio R s*q s = weight δ (R+δ) s*q s
  rw [weight,CoxFactors.ratio,CoxFactors.ratio,CoxFactors.ratio,add_sub_cancel_right,Real.rpow_add p]
  ring

theorem norming_nonneg (hq : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ q s) {w : ℝ} (hw : 0 ≤ w) (R : ℝ) : 0 ≤ norming q w R := by
  rw [norming_eq]
  exact setIntegral_nonneg measurableSet_Ioo fun s hs => mul_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) (ratio_nonneg hw hs)) (hq s hs)

variable (h : Near q q₀ C α κ) (hq : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ q s) (hA : |q₀| ≤ A) (hC : 0 ≤ C) (hα : 0 < α) (hκ : 0 ≤ κ) (hi : IntegrableOn q (Ioo 0 1)) (hB : ∫ s in Ioo (0 : ℝ) 1, q s ≤ B)

include h hq hA hC hα hκ hi hB in
/-- The exponent changes by at most a constant times the relative change of R. -/
theorem cost_gap {R R' : ℝ} (hR : 0 < R) (hR' : R ≤ R') : 0 ≤ cost q R'-cost q R ∧ cost q R'-cost q R ≤ (2*(A+C*2^κ)+2*B)*((R'-R)/R) := by
  obtain ⟨δ,hδ⟩ : ∃ δ, δ = R'-R := ⟨_,rfl⟩
  have hδ₀ : 0 ≤ δ := by linarith
  have e : R' = R+δ := by linarith
  rw [e,add_sub_cancel_left,cost_diff hi hR.le hδ₀]
  refine ⟨norming_nonneg hq hδ₀ _,?_⟩
  rcases hδ₀.eq_or_lt with h₀ | hδ₁
  · rw [← h₀,norming_eq]
    have e₁ (s : ℝ) : weight 0 (R+0) s*q s = 0 := by rw [weight,CoxFactors.ratio,Real.rpow_zero,sub_self,zero_div,mul_zero,zero_mul]
    simp only [e₁,integral_zero,zero_div,mul_zero,le_refl]
  have hA₀ : 0 ≤ A+C*2^κ := by
    have := (abs_nonneg _).trans hA
    positivity
  have hB₀ : 0 ≤ B := (setIntegral_nonneg measurableSet_Ioo hq).trans hB
  obtain ⟨i₁,i₂⟩ := integral_power (y := R) (by linarith)
  have hu : IntegrableOn (fun s => 2*δ*(A+C*2^κ)*(1-s)^R+2*(δ/R)*q s) (Ioo 0 1) := (i₁.const_mul (2*δ*(A+C*2^κ))).add (hi.const_mul (2*(δ/R)))
  have h₁ : norming q δ (R+δ) ≤ ∫ s in Ioo (0 : ℝ) 1, 2*δ*(A+C*2^κ)*(1-s)^R+2*(δ/R)*q s := by
    rw [norming_eq]
    refine integral_mono_of_nonneg ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs => mul_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) (ratio_nonneg hδ₀ hs)) (hq s hs))) hu ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs => ?_))
    change weight δ (R+δ) s*q s ≤ 2*δ*(A+C*2^κ)*(1-s)^R+2*(δ/R)*q s
    have p := (sub_pos.mpr hs.2).le
    have hp := Real.rpow_nonneg p R
    rcases le_total s (1/2) with h₂ | h₂
    · have h₃ : CoxFactors.ratio δ s ≤ 2*δ := (div_le_iff₀ hs.1).mpr (failure_le hδ₁ hs.1 h₂)
      have h₄ := mul_le_mul h₃ (small_le h hA hC hα hκ hs h₂) (hq s hs) (by linarith)
      have h₅ := mul_le_mul_of_nonneg_left h₄ hp
      have h₆ : 0 ≤ 2*(δ/R)*q s := mul_nonneg (by positivity) (hq s hs)
      rw [weight,add_sub_cancel_right]
      linarith
    · have h₃ : weight δ (R+δ) s ≤ 2*(δ/R) := by
        have e₁ : weight δ (R+δ) s = (1-s)^(R+δ-δ)*(1-(1-s)^δ)*s⁻¹ := by rw [weight,CoxFactors.ratio]; ring
        have h₄ : s⁻¹ ≤ 2 := (inv_le_comm₀ hs.1 two_pos).mpr (by linarith)
        have h₅ : δ/(R+δ) ≤ δ/R := div_le_div_of_nonneg_left hδ₀ hR (by linarith)
        rw [e₁,mul_comm 2]
        exact mul_le_mul ((power_gap_le hδ₁ (by linarith) hs).trans h₅) h₄ (inv_nonneg.mpr hs.1.le)
            (by positivity)
      have h₄ := mul_le_mul_of_nonneg_right h₃ (hq s hs)
      have h₅ : 0 ≤ 2*δ*(A+C*2^κ)*(1-s)^R := by positivity
      linarith
  rw [integral_add (i₁.const_mul (2*δ*(A+C*2^κ))) (hi.const_mul (2*(δ/R))),integral_const_mul,integral_const_mul,i₂] at h₁
  have h₂ : 2*δ*(A+C*2^κ)*(1/(R+1)) ≤ 2*(A+C*2^κ)*(δ/R) := by
    have h₃ : 1/(R+1) ≤ 1/R := one_div_le_one_div_of_le hR (by linarith)
    calc _ ≤ 2*δ*(A+C*2^κ)*(1/R) := mul_le_mul_of_nonneg_left h₃ (by positivity)
      _ = _ := by ring
  have h₃ := mul_le_mul_of_nonneg_left hB (show 0 ≤ 2*(δ/R) by positivity)
  linarith

include h hq hA hC hα hκ hi hB in
/-- The exponent grows at most like the square root of R. -/
theorem cost_le {R : ℝ} (hR : 1 ≤ R) : cost q R ≤ (4*(A+C*2^κ)+2*B)*√R := by
  have hR₀ : 0 < R := by linarith
  have hA₀ : 0 ≤ A+C*2^κ := by
    have := (abs_nonneg _).trans hA
    positivity
  have hB₀ : 0 ≤ B := (setIntegral_nonneg measurableSet_Ioo hq).trans hB
  have hs₁ : 1 ≤ √R := Real.one_le_sqrt.mpr hR
  obtain ⟨i₁,i₂⟩ := integral_root (θ := 1/2) (by norm_num)
  have hu : IntegrableOn (fun s => 2*√R*(A+C*2^κ)*s^((1 : ℝ)/2-1)+2*q s) (Ioo 0 1) := (i₁.const_mul (2*√R*(A+C*2^κ))).add (hi.const_mul 2)
  have h₁ : cost q R ≤ ∫ s in Ioo (0 : ℝ) 1, 2*√R*(A+C*2^κ)*s^((1 : ℝ)/2-1)+2*q s := by
    refine integral_mono_of_nonneg ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs => mul_nonneg (ratio_nonneg hR₀.le hs) (hq s hs))) hu ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs => ?_))
    change CoxFactors.ratio R s*q s ≤ 2*√R*(A+C*2^κ)*s^((1 : ℝ)/2-1)+2*q s
    have p := (sub_pos.mpr hs.2).le
    have h₀ : 1-(1-s)^R ≤ 1 := by linarith [Real.rpow_nonneg p R]
    have hr := Real.rpow_nonneg hs.1.le ((1 : ℝ)/2-1)
    rcases le_total s (1/2) with h₂ | h₂
    · have h₃ : 1-(1-s)^R ≤ (2*R*s)^((1 : ℝ)/2) := by
        have h₄ := failure_le hR₀ hs.1 h₂
        have h₇ := hs.1
        rcases le_total (2*R*s) 1 with h₅ | h₅
        · have h₆ := Real.rpow_le_rpow_of_exponent_ge (by positivity) h₅ (show (1 : ℝ)/2 ≤ 1 by norm_num)
          rw [Real.rpow_one] at h₆
          exact h₄.trans h₆
        · exact h₀.trans (Real.one_le_rpow h₅ (by norm_num))
      have h₄ : (2*R*s)^((1 : ℝ)/2) ≤ 2*√R*s^((1 : ℝ)/2) := by
        rw [Real.mul_rpow (by linarith) hs.1.le,Real.mul_rpow (by norm_num) hR₀.le,← Real.sqrt_eq_rpow R]
        have h₅ : (2 : ℝ)^((1 : ℝ)/2) ≤ 2 := by
          have := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) (show (1 : ℝ)/2 ≤ 1 by norm_num)
          rwa [Real.rpow_one] at this
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₅ (Real.sqrt_nonneg _)) (Real.rpow_nonneg hs.1.le _)
      have h₅ : CoxFactors.ratio R s ≤ 2*√R*s^((1 : ℝ)/2-1) := by
        rw [CoxFactors.ratio,div_le_iff₀ hs.1,mul_assoc,← Real.rpow_add_one hs.1.ne',sub_add_cancel]
        exact h₃.trans h₄
      have h₆ := mul_le_mul h₅ (small_le h hA hC hα hκ hs h₂) (hq s hs) (by positivity)
      have h₇ := hq s hs
      linarith
    · have h₃ : CoxFactors.ratio R s ≤ 2 := by
        rw [CoxFactors.ratio,div_le_iff₀ hs.1]
        linarith
      have h₄ := mul_le_mul_of_nonneg_right h₃ (hq s hs)
      have h₅ : 0 ≤ 2*√R*(A+C*2^κ)*s^((1 : ℝ)/2-1) := by positivity
      linarith
  rw [integral_add (i₁.const_mul (2*√R*(A+C*2^κ))) (hi.const_mul 2),integral_const_mul,integral_const_mul,i₂] at h₁
  have h₂ : 2*B ≤ 2*B*√R := le_mul_of_one_le_right (by linarith) hs₁
  have e : 2*√R*(A+C*2^κ)*(1/(1/2)) = 4*(A+C*2^κ)*√R := by ring
  rw [e] at h₁
  linarith

/-- A lower bound for the norming constants over bounded relative risks. -/
theorem exists_norming_floor {l A C α κ W w₀ : ℝ} (hl : 0 < l) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hα : 0 < α) (hα' : α ≤ 1) (hκ : 0 ≤ κ) (hw₀ : 0 < w₀) (hW : w₀ ≤ W) :
    ∃ Y : ℝ, 1 ≤ Y ∧ ∀ q q₀, Near q q₀ C α κ → l ≤ q₀ → q₀ ≤ A → ∀ w ∈ Icc w₀ W, ∀ R, Y ≤ R → l/4*(w/R) ≤ norming q w R := by
  have hW₀ := hw₀.trans_le hW
  obtain ⟨C',hC'⟩ : ∃ C', C' = (1+W)*C+A*(W*(1+W)) := ⟨_,rfl⟩
  have hC₀ : 0 ≤ C' := by rw [hC']; positivity
  have hκ' : 0 ≤ κ+1 := by linarith
  obtain ⟨D₀,hD₀,h₀⟩ := exists_scaled_moment (a := w₀*l) (by positivity) hC₀ hα hα' hκ' 0
  have ht : Tendsto (fun y : ℝ => D₀*y^(-α)) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop hα).const_mul D₀
    rwa [mul_zero] at this
  obtain ⟨Y₂,hY₂⟩ := eventually_atTop.mp (ht.eventually (ge_mem_nhds (show (0 : ℝ) < 1/2 by norm_num)))
  refine ⟨max (max 1 (2*W)) (max (Y₂+W) (2*(κ+1+1)+W)),(le_max_left _ _).trans (le_max_left _ _),fun q q₀ h hlq hqA w hw R hR => ?_⟩
  simp only [max_le_iff] at hR
  obtain ⟨⟨r₁,r₂⟩,r₄,r₅⟩ := hR
  have hwp := hw₀.trans_le hw.1
  have hw₂ := hw.2
  have hl₀ := hl.trans_le hlq
  have hq₀ : |q₀| ≤ A := by rwa [abs_of_pos hl₀]
  have n₁ : Near (failed q w) (w*q₀) C' α (κ+1) := hC' ▸ failed_near h hq₀ hC hα' hκ hwp hw.2
  have ha : w₀*l ≤ w*q₀ := mul_le_mul hw.1 hlq hl.le hwp.le
  have hp₀ : 0 < w*q₀ := mul_pos hwp hl₀
  have m₀ := (h₀ (R-w+1) (by linarith) _ _ ha n₁).trans (hY₂ (R-w+1) (by linarith))
  have hy : 0 < R-w+1 := by linarith
  rw [zero_add,pow_one,Nat.factorial_zero,Nat.cast_one] at m₀
  change |(R-w+1)*norming q w R/(w*q₀)-1| ≤ 1/2 at m₀
  have m₁ : 1/2 ≤ (R-w+1)*norming q w R/(w*q₀) := by linarith [(abs_le.mp m₀).1]
  rw [le_div_iff₀ hp₀] at m₁
  have hN : 0 < norming q w R := by
    by_contra hn
    have := mul_nonpos_of_nonneg_of_nonpos hy.le (not_lt.mp hn)
    linarith
  have m₂ : (R-w+1)*norming q w R ≤ 2*R*norming q w R := mul_le_mul_of_nonneg_right (by linarith) hN.le
  have m₃ : w*l ≤ w*q₀ := mul_le_mul_of_nonneg_left hlq hwp.le
  have hR₀ : 0 < R := by linarith
  rw [← mul_div_assoc,div_le_iff₀ hR₀]
  linarith

end NonparametricBayes.CoxBounds
end
