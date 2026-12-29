/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.CoxNorming
public import NonparametricBayes.Survival.SmoothPrior

/-! # Moments of the posterior jumps in the proportional hazard model
GV (2017), Theorem 13.36, p. 427. At a failure with the relative risk w, the posterior jump has a density proportional to s⁻¹q(s)(1-(1-s)^w)(1-s)^(R-w), where R is the total relative risk of the observations at risk. Its moments are those of an exponential variable with mean 1/R, up to a relative error of order R^(-α).
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes.CoxJumps
open HazardMoments hiding moment
open CoxFormulas hiding norming
open JumpMoments CoxFactors CoxNorming

/-- The likelihood of a jump of size s. -/
def likelihood (w R s : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((1-(1-s)^w)*(1-s)^(R-w))

/-- The posterior law of a jump. -/
def riskJump (q : ℝ → ℝ) (y₀ w R : ℝ) : Measure ℝ := proportional (volume.withDensity (sizeDensity q)) (likelihood w R) y₀

instance (q : ℝ → ℝ) (y₀ w R : ℝ) : IsProbabilityMeasure (riskJump q y₀ w R) := by unfold riskJump; infer_instance

theorem measurable_likelihood (w R : ℝ) : Measurable (likelihood w R) :=
  ((measurable_const.sub ((measurable_const.sub measurable_id).pow_const w)).mul ((measurable_const.sub measurable_id).pow_const (R-w))).ennreal_ofReal

variable {q : ℝ → ℝ} {q₀ C α κ w R : ℝ}

theorem sizeDensity_mul_likelihood_eq_weighted (hq : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ q s) (s : ℝ) :
    sizeDensity q s*likelihood w R s = weighted (failed q w) (R-w+1) s := by
  by_cases hs : s ∈ Ioo (0 : ℝ) 1
  · rw [sizeDensity,weighted,likelihood,indicator_of_mem hs,indicator_of_mem hs,← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hs.1.le) (hq s hs)),failed,CoxFactors.ratio,add_sub_cancel_right]
    congr 1
    ring
  · rw [sizeDensity,weighted,indicator_of_notMem hs,indicator_of_notMem hs,zero_mul]

theorem failed_nonneg (hq : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ q s) (hw : 0 ≤ w) : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ failed q w s := fun s hs => mul_nonneg (ratio_nonneg hw hs) (hq s hs)

/-- The norming constant of the jump. -/
theorem lintegral_likelihood (h : Near (failed q w) q₀ C α κ) (hm : Measurable q) (hα : 0 < α) (hκ : 0 ≤ κ) (hq : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ q s) (hw : 0 ≤ w) (hy : κ < R-w+1) :
    ∫⁻ s, likelihood w R s ∂volume.withDensity (sizeDensity q) = ENNReal.ofReal (norming q w R) := by
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_sizeDensity hm) (measurable_likelihood w R),norming,← lintegral_weighted h hα hκ (failed_nonneg hq hw) 0 hy]
  refine lintegral_congr fun s => ?_
  rw [pow_zero,ENNReal.ofReal_one,one_mul]
  exact sizeDensity_mul_likelihood_eq_weighted hq s

theorem riskJump_eq (h : Near (failed q w) q₀ C α κ) (hm : Measurable q) (hα : 0 < α) (hκ : 0 ≤ κ) (hq : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ q s) (hw : 0 ≤ w) (y₀ : ℝ) (hy : κ < R-w+1) (hp : 0 < norming q w R) :
    riskJump q y₀ w R = (ENNReal.ofReal (norming q w R))⁻¹ • volume.withDensity (weighted (failed q w) (R-w+1)) := by
  have h₂ : (volume.withDensity (sizeDensity q)).withDensity (likelihood w R) = volume.withDensity (weighted (failed q w) (R-w+1)) := by
    rw [← withDensity_mul _ (measurable_sizeDensity hm) (measurable_likelihood w R)]
    exact congrArg _ (funext fun s => sizeDensity_mul_likelihood_eq_weighted hq s)
  unfold riskJump proportional
  rw [lintegral_likelihood h hm hα hκ hq hw hy,h₂,ite_eq_left ⟨(ENNReal.ofReal_pos.mpr hp).ne',ENNReal.ofReal_ne_top⟩]

theorem ae_risk_unit_mem_Ioo (h : Near (failed q w) q₀ C α κ) (hm : Measurable q) (hα : 0 < α)
    (hκ : 0 ≤ κ) (hq : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ q s) (hw : 0 ≤ w) (y₀ : ℝ) (hy : κ < R-w+1)
      (hp : 0 < norming q w R) : ∀ᵐ s ∂riskJump q y₀ w R, s ∈ Ioo (0 : ℝ) 1 := by
  rw [riskJump_eq h hm hα hκ hq hw y₀ hy hp]
  refine Measure.ae_smul_measure ?_ _
  refine (ae_withDensity_iff (measurable_weighted h.measurable _)).mpr (ae_of_all _ fun s hs => ?_)
  by_contra h'
  exact hs (indicator_of_notMem h' _)

theorem integral_riskJump_eq_moment (h : Near (failed q w) q₀ C α κ) (hm : Measurable q)
    (hα : 0 < α) (hκ : 0 ≤ κ) (hq : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ q s) (hw : 0 ≤ w) (y₀ : ℝ) (k : ℕ)
      (hy : κ < R-w+1) (hp : 0 < norming q w R) :
    ∫ s, s^k ∂riskJump q y₀ w R = HazardMoments.moment (failed q w) k (R-w+1)/norming q w R := by
  have h₁ : 0 ≤ HazardMoments.moment (failed q w) k (R-w+1) := setIntegral_nonneg measurableSet_Ioo fun s hs => mul_nonneg (mul_nonneg (pow_nonneg hs.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)) (failed_nonneg hq hw s hs)
  have mk : Measurable fun s : ℝ => ENNReal.ofReal (s^k) := (measurable_id.pow_const k).ennreal_ofReal
  have h₂ : ∫⁻ s, ENNReal.ofReal (s^k) ∂riskJump q y₀ w R = ENNReal.ofReal (HazardMoments.moment (failed q w) k (R-w+1)/norming q w R) := by
    rw [riskJump_eq h hm hα hκ hq hw y₀ hy hp,lintegral_smul_measure,lintegral_withDensity_eq_lintegral_mul _ (measurable_weighted h.measurable _) mk,smul_eq_mul,div_eq_inv_mul,ENNReal.ofReal_mul (inv_nonneg.mpr hp.le),ENNReal.ofReal_inv_of_pos hp,← lintegral_weighted h hα hκ (failed_nonneg hq hw) k hy]
    exact congrArg _ (lintegral_congr fun s => mul_comm _ _)
  rw [integral_eq_lintegral_of_nonneg_ae
      ((ae_risk_unit_mem_Ioo h hm hα hκ hq hw y₀ hy hp).mono fun s hs => pow_nonneg hs.1.le _)
        (measurable_id.pow_const k).aestronglyMeasurable,h₂,ENNReal.toReal_ofReal
          (div_nonneg h₁ hp.le)]

/-- Powers of nearly equal numbers. -/
theorem power_shift_le {R y W : ℝ} (hW : 0 ≤ W) (hy : 0 < y) (h₁ : y ≤ R+1) (h₂ : R ≤ y+W)
    (hR : 1 ≤ R) (hR' : 2*W ≤ R) (k : ℕ) : |R^k-y^k| ≤ k*2^k*(1+W)*(y^k/R) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hR₀ : 0 < R := by linarith
    have p₁ : R ≤ 2*y := by linarith
    have p₂ : |R-y| ≤ 1+W := abs_le.mpr ⟨by linarith,by linarith⟩
    have e : R^(k+1)-y^(k+1) = (R^k-y^k)*y+R^k*(R-y) := by ring
    have p₃ : R^k ≤ 2^k*y^k := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hR₀.le p₁ k
    have p₄ : 1 ≤ 2*y/R := (one_le_div hR₀).mpr p₁
    have yk : 0 < y^k := pow_pos hy k
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos hy,abs_of_pos (pow_pos hR₀ k)]
    have q₁ := mul_le_mul_of_nonneg_right ih hy.le
    have q₂ : R^k*|R-y| ≤ 2^k*y^k*(1+W)*(2*y/R) := (mul_le_mul p₃ p₂ (abs_nonneg _) (by positivity)).trans (le_mul_of_one_le_right (by positivity) p₄)
    have q₃ : (k : ℝ)*2^k*(1+W)*(y^k/R)*y ≤ k*2^(k+1)*(1+W)*(y^(k+1)/R) := by
      have : (k : ℝ)*2^k*(1+W)*(y^k/R)*y = k*2^k*(1+W)*(y^(k+1)/R) := by ring
      rw [this]
      have h₅ : (2 : ℝ)^k ≤ 2^(k+1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
      have h₆ : 0 ≤ (1+W)*(y^(k+1)/R) := by positivity
      have h₇ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₅ (Nat.cast_nonneg (α := ℝ) k)) h₆
      linarith
    have q₄ : 2^k*y^k*(1+W)*(2*y/R) = 2^(k+1)*(1+W)*(y^(k+1)/R) := by ring
    push_cast
    rw [q₄] at q₂
    linarith

/-- The moments of the posterior jumps, uniformly over bounded relative risks. -/
theorem exists_risk_moments {l A W w₀ : ℝ} (hl : 0 < l) (hA : 0 ≤ A) (hC : 0 ≤ C) (hα : 0 < α)
    (hα' : α ≤ 1) (hκ : 0 ≤ κ) (hw₀ : 0 < w₀) (hW : w₀ ≤ W) (k : ℕ) :
    ∃ D Y : ℝ, 0 ≤ D ∧ 1 ≤ Y ∧ ∀ q q₀, Near q q₀ C α κ → (∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ q s) → l ≤ q₀ → q₀ ≤ A → ∀ w ∈ Icc w₀ W, ∀ R, Y ≤ R → ∀ y₀,
      (∀ᵐ s ∂riskJump q y₀ w R, s ∈ Ioo (0 : ℝ) 1) ∧ |R^k*∫ s, s^k ∂riskJump q y₀ w R-k.factorial| ≤ D*R^(-α) := by
  have hW₀ := hw₀.trans_le hW
  obtain ⟨C',hC'⟩ : ∃ C', C' = (1+W)*C+A*(W*(1+W)) := ⟨_,rfl⟩
  have hC₀ : 0 ≤ C' := by rw [hC']; positivity
  have hκ' : 0 ≤ κ+1 := by linarith
  obtain ⟨D₁,Y₁,hD₁,hY₁,h₁⟩ := exists_moment_ratio (a := w₀*l) (by positivity) hC₀ hα hα' hκ' k
  obtain ⟨E,hE⟩ : ∃ E, E = (k : ℝ)*2^k*(1+W) := ⟨_,rfl⟩
  have hE₀ : 0 ≤ E := by rw [hE]; positivity
  refine ⟨D₁*2^α+E*(k.factorial+D₁),max (max 1 (2*W)) (max (Y₁+W) (κ+1+W)),by positivity,(le_max_left _ _).trans (le_max_left _ _),fun q q₀ h hq hlq hqA w hw R hR y₀ => ?_⟩
  simp only [max_le_iff] at hR
  obtain ⟨⟨r₁,r₂⟩,r₃,r₄⟩ := hR
  have hwp := hw₀.trans_le hw.1
  have hw₂ := hw.2
  have hl₀ := hl.trans_le hlq
  have hq₀ : |q₀| ≤ A := by rwa [abs_of_pos hl₀]
  have n₁ : Near (failed q w) (w*q₀) C' α (κ+1) := hC' ▸ failed_near h hq₀ hC hα' hκ hwp hw.2
  have ha : w₀*l ≤ w*q₀ := mul_le_mul hw.1 hlq hl.le hwp.le
  obtain ⟨hm,m₁⟩ := h₁ (R-w+1) (by linarith) _ _ ha n₁
  have hy : κ+1 < R-w+1 := by linarith
  refine ⟨ae_risk_unit_mem_Ioo n₁ h.measurable hα hκ' hq hwp.le y₀ hy hm,?_⟩
  rw [integral_riskJump_eq_moment n₁ h.measurable hα hκ' hq hwp.le y₀ k hy hm]
  change |(R-w+1)^k*(HazardMoments.moment (failed q w) k (R-w+1)/norming q w R)-k.factorial| ≤ D₁*(R-w+1)^(-α) at m₁
  obtain ⟨M,hM⟩ : ∃ M, M = HazardMoments.moment (failed q w) k (R-w+1)/norming q w R := ⟨_,rfl⟩
  obtain ⟨y,hy₁⟩ : ∃ y, y = R-w+1 := ⟨_,rfl⟩
  rw [← hM,← hy₁] at m₁
  rw [← hM]
  have hR₀ : 0 < R := by linarith
  have y₁ : R/2 ≤ y := by linarith
  have y₂ : 1 ≤ y := by linarith
  have hy₀ : 0 < y := by linarith
  have p₁ := power_shift_le hW₀.le hy₀ (by linarith) (by linarith) r₁ r₂ k
  rw [← hE] at p₁
  have p₂ : y^(-α) ≤ 2^α*R^(-α) := by
    have h₂ := Real.rpow_le_rpow_of_nonpos (by linarith) y₁ (show -α ≤ 0 by linarith)
    refine h₂.trans (le_of_eq ?_)
    rw [Real.div_rpow hR₀.le (by norm_num),Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),div_inv_eq_mul,mul_comm]
  have p₃ : y^(-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos y₂ (by linarith)
  have p₄ : |y^k*M| ≤ k.factorial+D₁ := by
    have h₂ := abs_sub_abs_le_abs_sub (y^k*M) (k.factorial : ℝ)
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k.factorial)] at h₂
    have h₃ := mul_le_mul_of_nonneg_left p₃ hD₁
    linarith
  have p₅ : R⁻¹ ≤ R^(-α) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le r₁ (by linarith)
  have p₆ : |(R^k-y^k)*M| ≤ E*(k.factorial+D₁)*R^(-α) := by
    rw [abs_mul]
    have h₂ := mul_le_mul_of_nonneg_right p₁ (abs_nonneg M)
    have h₃ : E*(y^k/R)*|M| = E*(abs (y^k*M)*R⁻¹) := by rw [abs_mul,abs_of_pos (pow_pos hy₀ k)]; ring
    rw [h₃] at h₂
    have h₄ := mul_le_mul p₄ p₅ (inv_nonneg.mpr hR₀.le) (by positivity)
    have h₅ := mul_le_mul_of_nonneg_left h₄ hE₀
    linarith
  have e : R^k*M-k.factorial = (y^k*M-k.factorial)+(R^k-y^k)*M := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have h₂ := mul_le_mul_of_nonneg_left p₂ hD₁
  linarith

end NonparametricBayes.CoxJumps
end
