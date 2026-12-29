/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Moments of posterior jumps of a cumulative hazard
GV (2017), proofs of Theorems 13.21 and 13.23, pp. 415 to 418. A posterior jump has a density proportional to (1-s)^{y-1}q(s), where y is the number at risk. If |q(s)-q₀| ≤ C s^α(1-s)^{-κ}, then its moments are those of an exponential variable with mean 1/y, up to a relative error of order y^{-α}. The constants depend on the bounds only, so the expansion is uniform over the function q.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes.HazardMoments

theorem beta_kernel_nonneg {a b s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : 0 ≤ s^(a-1)*(1-s)^(b-1) := mul_nonneg (Real.rpow_nonneg hs.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)

theorem lintegral_beta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (s^(a-1)*(1-s)^(b-1)) = ENNReal.ofReal (beta a b) := by
  have h₁ := lintegral_betaPDF_eq_one ha hb
  rw [lintegral_betaPDF] at h₁
  have h₂ : ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (1/beta a b*s^(a-1)*(1-s)^(b-1)) = ENNReal.ofReal (1/beta a b)*∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (s^(a-1)*(1-s)^(b-1)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun s => ?_
    rw [← ENNReal.ofReal_mul (one_div_pos.mpr (beta_pos ha hb)).le,mul_assoc]
  rw [h₂] at h₁
  calc _ = ENNReal.ofReal (beta a b)*(ENNReal.ofReal (1/beta a b)*∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (s^(a-1)*(1-s)^(b-1))) := by
        rw [← mul_assoc,← ENNReal.ofReal_mul (beta_pos ha hb).le,mul_one_div_cancel (beta_pos ha hb).ne',ENNReal.ofReal_one,one_mul]
    _ = _ := by rw [h₁,mul_one]

theorem measurable_beta (a b : ℝ) : Measurable fun s : ℝ => s^(a-1)*(1-s)^(b-1) := (measurable_id.pow_const _).mul ((measurable_const.sub measurable_id).pow_const _)

theorem integrableOn_rpow_mul_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun s : ℝ => s^(a-1)*(1-s)^(b-1)) (Ioo 0 1) := by
  refine ⟨(measurable_beta a b).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs => beta_kernel_nonneg hs)),lintegral_beta ha hb]
  exact ENNReal.ofReal_lt_top

theorem integral_beta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ∫ s in Ioo (0 : ℝ) 1, s^(a-1)*(1-s)^(b-1) = beta a b := by
  rw [integral_eq_lintegral_of_nonneg_ae ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs => beta_kernel_nonneg hs)) (measurable_beta a b).aestronglyMeasurable,lintegral_beta ha hb,ENNReal.toReal_ofReal (beta_pos ha hb).le]

/-- The Beta integral is at most the Gamma integral with the same rate. -/
theorem beta_le {a b : ℝ} (ha : 0 < a) (hb : 1 < b) : beta a b ≤ (1/(b-1))^a*Real.Gamma a := by
  have h₀ : 0 < b-1 := sub_pos.mpr hb
  rw [← integral_beta ha (by linarith),← Real.integral_rpow_mul_exp_neg_mul_Ioi ha h₀]
  have h₁ : IntegrableOn (fun s : ℝ => s^(a-1)*Real.exp (-((b-1)*s))) (Ioi 0) := by
    by_contra h
    have h₂ := Real.integral_rpow_mul_exp_neg_mul_Ioi ha h₀
    rw [integral_undef h] at h₂
    exact (mul_pos (Real.rpow_pos_of_pos (one_div_pos.mpr h₀) _) (Real.Gamma_pos_of_pos ha)).ne h₂
  have h₃ : ∫ s in Ioo (0 : ℝ) 1, s^(a-1)*(1-s)^(b-1) ≤ ∫ s in Ioo (0 : ℝ) 1, s^(a-1)*Real.exp (-((b-1)*s)) := by
    refine setIntegral_mono_on (integrableOn_rpow_mul_one ha (by linarith))
        (h₁.mono_set Ioo_subset_Ioi_self) measurableSet_Ioo fun s hs => ?_
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hs.1.le _)
    calc (1-s)^(b-1) ≤ Real.exp (-s)^(b-1) := Real.rpow_le_rpow (sub_nonneg.mpr hs.2.le) (Real.one_sub_le_exp_neg s) h₀.le
      _ = _ := by rw [← Real.exp_mul]; ring_nf
  refine h₃.trans (setIntegral_mono_set h₁ ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs => mul_nonneg (Real.rpow_nonneg (le_of_lt hs) _) (Real.exp_nonneg _))) (.of_subset Ioo_subset_Ioi_self))

/-- The recursion of the Beta function in its first argument. -/
theorem beta_succ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : beta (a+1) b = a/(a+b)*beta a b := by
  unfold beta
  rw [Real.Gamma_add_one ha.ne',show a+1+b = a+b+1 by ring,Real.Gamma_add_one (by positivity)]
  have := (Real.Gamma_pos_of_pos (by positivity : 0 < a+b)).ne'
  field_simp

theorem beta_one {b : ℝ} (hb : 0 < b) : beta 1 b = 1/b := by
  unfold beta
  rw [Real.Gamma_one,add_comm 1 b,Real.Gamma_add_one hb.ne',one_mul]
  have := (Real.Gamma_pos_of_pos hb).ne'
  field_simp

/-- The moment integrals of a jump with y at risk. -/
def moment (q : ℝ → ℝ) (k : ℕ) (y : ℝ) : ℝ := ∫ s in Ioo (0 : ℝ) 1, s^k*(1-s)^(y-1)*q s

/-- The condition on the intensity at a fixed time. -/
structure Near (q : ℝ → ℝ) (q₀ C α κ : ℝ) : Prop where
  measurable : Measurable q
  bound : ∀ s ∈ Ioo (0 : ℝ) 1, |q s-q₀| ≤ C*s^α*(1-s)^(-κ)

theorem kernel_eq (s : ℝ) (k : ℕ) (y : ℝ) : s^k*(1-s)^(y-1) = s^((k : ℝ)+1-1)*(1-s)^(y-1) := by rw [add_sub_cancel_right,Real.rpow_natCast]

theorem abs_moment_le_beta {q : ℝ → ℝ} {q₀ C α κ : ℝ} (h : Near q q₀ C α κ) (hα : 0 < α)
    (hκ : 0 ≤ κ) (k : ℕ) {y : ℝ} (hy : κ < y) : |moment q k y-q₀*beta (k+1) y| ≤
      C*beta (k+1+α) (y-κ) := by
  have hk : 0 < (k : ℝ)+1 := by positivity
  have h₀ := integrableOn_rpow_mul_one hk (show 0 < y by linarith)
  have h₁ := integrableOn_rpow_mul_one (show 0 < (k : ℝ)+1+α by positivity) (sub_pos.mpr hy)
  have e₁ (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : ‖s^k*(1-s)^(y-1)*(q s-q₀)‖ ≤ C*(s^((k : ℝ)+1+α-1)*(1-s)^(y-κ-1)) := by
    have p₁ := sub_pos.mpr hs.2
    have p₂ : 0 ≤ s^k*(1-s)^(y-1) := mul_nonneg (pow_nonneg hs.1.le _) (Real.rpow_nonneg p₁.le _)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg p₂]
    calc _ ≤ s^k*(1-s)^(y-1)*(C*s^α*(1-s)^(-κ)) := mul_le_mul_of_nonneg_left (h.bound s hs) p₂
      _ = C*((s^k*s^α)*((1-s)^(y-1)*(1-s)^(-κ))) := by ring
      _ = _ := by
        rw [← Real.rpow_natCast,← Real.rpow_add hs.1,← Real.rpow_add p₁]
        ring_nf
  have mk : Measurable fun s : ℝ => s^k*(1-s)^(y-1)*(q s-q₀) := ((measurable_id.pow_const _).mul ((measurable_const.sub measurable_id).pow_const _)).mul (h.measurable.sub measurable_const)
  have h₂ : IntegrableOn (fun s : ℝ => s^k*(1-s)^(y-1)*(q s-q₀)) (Ioo 0 1) := Integrable.mono' (h₁.const_mul C) mk.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ e₁))
  have h₃ : moment q k y = (∫ s in Ioo (0 : ℝ) 1, s^k*(1-s)^(y-1)*(q s-q₀))+q₀*beta (k+1) y := by
    rw [← integral_beta hk (by linarith),← integral_const_mul,← integral_add h₂ (h₀.const_mul q₀)]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
    rw [← kernel_eq]
    ring
  rw [h₃,add_sub_cancel_right,← integral_beta (show 0 < (k : ℝ)+1+α by positivity) (sub_pos.mpr hy),← integral_const_mul,← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (h₁.const_mul C) ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ e₁))

theorem exists_scaled_beta (k : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ y : ℝ, 0 < y → 0 ≤
    (k.factorial : ℝ)-y^(k+1)*beta (k+1) y ∧ (k.factorial : ℝ)-y^(k+1)*beta (k+1) y ≤ c/y := by
  induction k with
  | zero =>
    refine ⟨0,le_rfl,fun y hy => ?_⟩
    rw [Nat.factorial_zero,Nat.cast_one,Nat.cast_zero,zero_add,zero_add,pow_one,beta_one hy,mul_one_div_cancel hy.ne',sub_self,zero_div]
    exact ⟨le_rfl,le_rfl⟩
  | succ k ih =>
    obtain ⟨c,hc,h⟩ := ih
    refine ⟨(k+1)*c+(k+1)^2*k.factorial,by positivity,fun y hy => ?_⟩
    obtain ⟨h₁,h₂⟩ := h y hy
    have hk : 0 < (k : ℝ)+1 := by positivity
    have hb : 0 ≤ y^(k+1)*beta (k+1) y := mul_nonneg (by positivity) (beta_pos hk hy).le
    have e₁ : ((k+1).factorial : ℝ)-y^(k+1+1)*beta (((k+1 : ℕ) : ℝ)+1) y = (k+1)*((k.factorial : ℝ)-y^(k+1)*beta (k+1) y)+(k+1)^2*(y^(k+1)*beta (k+1) y)/(k+1+y) := by
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one,beta_succ hk hy]
      have : (k : ℝ)+1+y ≠ 0 := by positivity
      field_simp
      ring
    rw [e₁]
    refine ⟨by positivity,?_⟩
    have h₃ : (k+1)^2*(y^(k+1)*beta (k+1) y)/(k+1+y) ≤ (k+1)^2*(k.factorial : ℝ)/y := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hy (by linarith)
    calc _ ≤ (k+1)*(c/y)+(k+1)^2*(k.factorial : ℝ)/y := add_le_add (mul_le_mul_of_nonneg_left h₂ hk.le) h₃
      _ = _ := by ring

/-- The scaled moment integrals, uniformly over the functions q. -/
theorem exists_scaled_moment {a C α κ : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (hα : 0 < α) (hα' : α ≤ 1)
    (hκ : 0 ≤ κ) (k : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ y : ℝ, 2*(κ+1) ≤ y → ∀ q q₀, a ≤ q₀ → Near q q₀ C α κ → |y^(k+1)*moment q k y/q₀-k.factorial| ≤ D*y^(-α) := by
  obtain ⟨c,hc,h⟩ := exists_scaled_beta k
  have hk : 0 < (k : ℝ)+1+α := by positivity
  have hG := (Real.Gamma_pos_of_pos hk).le
  refine ⟨C/a*(2^((k : ℝ)+1+α)*Real.Gamma (k+1+α))+c,by positivity,fun y hy q q₀ hq hn => ?_⟩
  have hy₀ : 0 < y := by linarith
  have hq₀ : 0 < q₀ := ha.trans_le hq
  obtain ⟨h₁,h₂⟩ := h y hy₀
  have h₃ := abs_moment_le_beta hn hα hκ k (by linarith : κ < y)
  have h₄ : beta (k+1+α) (y-κ) ≤ 2^((k : ℝ)+1+α)*Real.Gamma (k+1+α)*(y^(-((k : ℝ)+1+α))) := by
    refine (beta_le hk (by linarith)).trans ?_
    have h₅ : 1/(y-κ-1) ≤ 2/y := by
      rw [div_le_div_iff₀ (by linarith) hy₀]
      linarith
    calc _ ≤ (2/y)^((k : ℝ)+1+α)*Real.Gamma (k+1+α) := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (one_div_nonneg.mpr (by linarith)) h₅ hk.le) hG
      _ = _ := by
        rw [Real.div_rpow zero_le_two hy₀.le,Real.rpow_neg hy₀.le]
        ring
  have h₆ : y^(k+1)*y^(-((k : ℝ)+1+α)) = y^(-α) := by
    rw [← Real.rpow_natCast,← Real.rpow_add hy₀]
    push_cast
    ring_nf
  have h₇ : |y^(k+1)*moment q k y/q₀-y^(k+1)*beta (k+1) y| ≤ C/a*(2^((k : ℝ)+1+α)*Real.Gamma (k+1+α))*y^(-α) := by
    have e₁ : y^(k+1)*moment q k y/q₀-y^(k+1)*beta (k+1) y = y^(k+1)/q₀*(moment q k y-q₀*beta (k+1) y) := by
      field_simp
    rw [e₁,abs_mul,abs_of_nonneg (by positivity : 0 ≤ y^(k+1)/q₀)]
    calc _ ≤ y^(k+1)/a*(C*(2^((k : ℝ)+1+α)*Real.Gamma (k+1+α)*(y^(-((k : ℝ)+1+α))))) := mul_le_mul (div_le_div_of_nonneg_left (by positivity) ha hq) (h₃.trans (mul_le_mul_of_nonneg_left h₄ hC)) (abs_nonneg _) (by positivity)
      _ = C/a*(2^((k : ℝ)+1+α)*Real.Gamma (k+1+α))*(y^(k+1)*y^(-((k : ℝ)+1+α))) := by ring
      _ = _ := by rw [h₆]
  have h₈ : c/y ≤ c*y^(-α) := by
    rw [div_eq_mul_inv,← Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) hc
  calc |y^(k+1)*moment q k y/q₀-k.factorial| ≤ |y^(k+1)*moment q k y/q₀-y^(k+1)*beta (k+1) y|+|y^(k+1)*beta (k+1) y-k.factorial| := abs_sub_le _ _ _
    _ ≤ C/a*(2^((k : ℝ)+1+α)*Real.Gamma (k+1+α))*y^(-α)+c*y^(-α) := add_le_add h₇ (by rw [abs_sub_comm,abs_of_nonneg h₁]; exact h₂.trans h₈)
    _ = _ := by ring

/-- The moments of a posterior jump are those of an exponential variable with mean 1/y, up to a relative error of order y^{-α}. -/
theorem exists_moment_ratio {a C α κ : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (hα : 0 < α) (hα' : α ≤ 1)
    (hκ : 0 ≤ κ) (k : ℕ) :
    ∃ D Y : ℝ, 0 ≤ D ∧ 1 ≤ Y ∧ ∀ y : ℝ, Y ≤ y → ∀ q q₀, a ≤ q₀ → Near q q₀ C α κ → 0 < moment q 0 y ∧ |y^k*(moment q k y/moment q 0 y)-k.factorial| ≤ D*y^(-α) := by
  obtain ⟨D₀,hD₀,h₀⟩ := exists_scaled_moment ha hC hα hα' hκ 0
  obtain ⟨D,hD,h⟩ := exists_scaled_moment ha hC hα hα' hκ k
  have h₁ : Tendsto (fun y : ℝ => D₀*y^(-α)) atTop (𝓝 0) := by simpa only [mul_zero] using (tendsto_rpow_neg_atTop hα).const_mul D₀
  obtain ⟨Y₀,hY₀⟩ := eventually_atTop.mp (h₁.eventually (gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num)))
  refine ⟨2*(D+k.factorial*D₀),max Y₀ (max 1 (2*(κ+1))),by positivity,(le_max_left _ _).trans (le_max_right _ _),fun y hy q q₀ hq hn => ?_⟩
  have hy₁ : 1 ≤ y := ((le_max_left _ _).trans (le_max_right _ _)).trans hy
  have hy₂ : 2*(κ+1) ≤ y := ((le_max_right _ _).trans (le_max_right _ _)).trans hy
  have hy₀ : 0 < y := by linarith
  have hq₀ : 0 < q₀ := ha.trans_le hq
  have h₂ := h₀ y hy₂ q q₀ hq hn
  have h₃ := h y hy₂ q q₀ hq hn
  have h₄ := hY₀ y ((le_max_left _ _).trans hy)
  rw [Nat.factorial_zero,Nat.cast_one,zero_add,pow_one] at h₂
  let w := y*moment q 0 y/q₀
  let v := y^(k+1)*moment q k y/q₀
  have hw : 1/2 < w := by
    have := (abs_le.mp h₂).1
    change -(D₀*y^(-α)) ≤ w-1 at this
    linarith
  have hw₀ : 0 < w := by linarith
  have hm : 0 < moment q 0 y := by
    have h₅ : moment q 0 y = w*q₀/y := by
      change _ = y*moment q 0 y/q₀*q₀/y
      field_simp
    rw [h₅]
    positivity
  refine ⟨hm,?_⟩
  have e₁ : y^k*(moment q k y/moment q 0 y) = v/w := by
    change _ = (y^(k+1)*moment q k y/q₀)/(y*moment q 0 y/q₀)
    field_simp
    ring
  have e₂ : v/w-k.factorial = ((v-k.factorial)-k.factorial*(w-1))/w := by
    field_simp
    ring
  have h₅ : |(v-k.factorial)-k.factorial*(w-1)| ≤ (D+k.factorial*D₀)*y^(-α) := by
    calc _ ≤ |v-k.factorial|+|k.factorial*(w-1)| := abs_sub _ _
      _ ≤ D*y^(-α)+k.factorial*(D₀*y^(-α)) := by
        rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k.factorial)]
        exact add_le_add h₃ (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _))
      _ = _ := by ring
  rw [e₁,e₂,abs_div,abs_of_pos hw₀,div_le_iff₀ hw₀]
  have h₆ : 0 ≤ (D+k.factorial*D₀)*y^(-α) := (abs_nonneg _).trans h₅
  nlinarith

end NonparametricBayes.HazardMoments
