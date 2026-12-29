/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.ExtraWeight
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Powers of the sample size up to smaller powers
Used for Ascolani (2026), arXiv:2606.29109v1, Theorem 2. A sequence has the order `s` if it is at most `n^(η-s)` for every positive `η` and every large `n`. Logarithmic factors do not change the order. These rules are used to compare the prior probability of a large extra weight with the lower bound for the evidence.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.LogRate

/-- A nonnegative sequence that is at most `n^(-s)` up to arbitrarily small powers of `n`. -/
structure Order (f : ℕ → ℝ) (s : ℝ) : Prop where
  nonneg : ∀ᶠ n in atTop, 0 ≤ f n
  bound : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, f n ≤ (n : ℝ)^(η-s)

variable {f g : ℕ → ℝ} {s t : ℝ}

theorem Order.of_le (h : Order f s) (hg : ∀ᶠ n in atTop, 0 ≤ g n) (hgf : ∀ᶠ n in atTop, g n ≤ f n) : Order g s :=
  ⟨hg,fun η hη => by filter_upwards [hgf,h.bound η hη] with n h₁ h₂ using h₁.trans h₂⟩

theorem Order.mono (h : Order f s) (hs : t ≤ s) : Order f t :=
  ⟨h.nonneg,fun η hη => by
    filter_upwards [h.bound η hη,eventually_ge_atTop 1] with n h₁ hn
    exact h₁.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith))⟩

theorem Order.mul (hf : Order f s) (hg : Order g t) : Order (fun n => f n*g n) (s+t) :=
  ⟨by filter_upwards [hf.nonneg,hg.nonneg] with n h₁ h₂ using mul_nonneg h₁ h₂,fun η hη => by
    filter_upwards [hf.bound (η/2) (by positivity),hg.bound (η/2) (by positivity),hg.nonneg,eventually_gt_atTop 0] with n h₁ h₂ h₃ hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    refine (mul_le_mul h₁ h₂ h₃ (by positivity)).trans (le_of_eq ?_)
    rw [← Real.rpow_add hn']
    congr 1
    ring⟩

theorem order_power (s : ℝ) : Order (fun n => (n : ℝ)^(-s)) s :=
  ⟨Eventually.of_forall fun n => by positivity,fun η hη => by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)⟩

theorem order_const {c : ℝ} (hc : 0 ≤ c) : Order (fun _ => c) 0 :=
  ⟨Eventually.of_forall fun _ => hc,fun η hη => by
    rw [sub_zero]
    exact ((tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop c⟩

theorem order_log : Order (fun n => Real.log n) 0 :=
  ⟨Eventually.of_forall fun n => Real.log_natCast_nonneg n,fun η hη => by
    rw [sub_zero]
    have h := ((isLittleO_log_rpow_atTop hη).comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))).bound one_pos
    filter_upwards [h] with n hn
    simp only [Function.comp_apply,one_mul] at hn
    rw [Real.norm_of_nonneg (Real.log_natCast_nonneg n),Real.norm_of_nonneg (by positivity)] at hn
    exact hn⟩

theorem Order.add (hf : Order f s) (hg : Order g s) : Order (fun n => f n+g n) s :=
  ⟨by filter_upwards [hf.nonneg,hg.nonneg] with n h₁ h₂ using add_nonneg h₁ h₂,fun η hη => by
    have h₀ := (order_const (c := 2) zero_le_two).bound (η/2) (by positivity)
    filter_upwards [hf.bound (η/2) (by positivity),hg.bound (η/2) (by positivity),h₀,eventually_gt_atTop 0] with n h₁ h₂ h₃ hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    calc f n+g n ≤ 2*(n : ℝ)^(η/2-s) := by linarith
      _ ≤ (n : ℝ)^(η/2-0)*(n : ℝ)^(η/2-s) := mul_le_mul_of_nonneg_right h₃ (by positivity)
      _ = _ := by
        rw [← Real.rpow_add hn']
        congr 1
        ring⟩

theorem Order.rpow (hf : Order f s) {r : ℝ} (hr : 0 ≤ r) : Order (fun n => f n^r) (r*s) :=
  ⟨by filter_upwards [hf.nonneg] with n h using Real.rpow_nonneg h r,fun η hη => by
    filter_upwards [hf.bound (η/(r+1)) (by positivity),hf.nonneg,eventually_ge_atTop 1] with n h₁ h₂ hn
    have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
    refine (Real.rpow_le_rpow h₂ h₁ hr).trans ?_
    rw [← Real.rpow_mul (by positivity)]
    refine Real.rpow_le_rpow_of_exponent_le hn₁ ?_
    have h₃ : η/(r+1)*r ≤ η := by
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      nlinarith
    linarith⟩

theorem Order.pow (hf : Order f s) (r : ℕ) : Order (fun n => f n^r) (r*s) := by
  have h := hf.rpow (Nat.cast_nonneg r)
  simpa only [Real.rpow_natCast] using h

theorem Order.sqrt (hf : Order f s) : Order (fun n => Real.sqrt (f n)) (s/2) := by
  have h := hf.rpow (r := 1/2) (by norm_num)
  have h₁ : 1/2*s = s/2 := by ring
  rw [h₁] at h
  have h₂ : (fun n => Real.sqrt (f n)) = fun n => f n^(1/2 : ℝ) := funext fun n => Real.sqrt_eq_rpow (f n)
  rw [h₂]
  exact h

/-- A sequence of a larger order is negligible in comparison with a power. -/
theorem Order.tendsto (hf : Order f s) (hs : t < s) : Tendsto (fun n : ℕ => ENNReal.ofReal ((n : ℝ)^t)*ENNReal.ofReal (f n)) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun n : ℕ => ENNReal.ofReal ((n : ℝ)^(-((s-t)/2)))) atTop (𝓝 0) := by
    have h₂ := ENNReal.tendsto_ofReal ((tendsto_rpow_neg_atTop (y := (s-t)/2) (by linarith)).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    rw [ENNReal.ofReal_zero] at h₂
    exact h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁ (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hf.bound ((s-t)/2) (by linarith),eventually_gt_atTop 0] with n h hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq ?_))
  rw [← Real.rpow_add hn']
  congr 1
  ring

/-- A sequence of a positive order is eventually below every positive number. -/
theorem Order.eventually_le (hf : Order f s) (hs : 0 < s) {c : ℝ} (hc : 0 < c) : ∀ᶠ n in atTop, f n ≤ c := by
  have h := (hf.tendsto hs).eventually_lt_const (ENNReal.ofReal_pos.mpr hc)
  filter_upwards [h] with n hn
  rw [Real.rpow_zero,ENNReal.ofReal_one,one_mul] at hn
  exact ((ENNReal.ofReal_lt_ofReal_iff hc).mp hn).le

/-- The scale `A (log n/n)^(1/2)`. -/
def scale (A : ℝ) (n : ℕ) : ℝ := A*Real.sqrt (Real.log n/n)

theorem scale_order {A : ℝ} (hA : 0 ≤ A) : Order (scale A) (1/2) := by
  have h₁ := order_log.mul (order_power 1)
  have h₂ := (order_const hA).mul h₁.sqrt
  have h₃ : (0 : ℝ)+(0+1)/2 = 1/2 := by norm_num
  rw [h₃] at h₂
  have h₄ : scale A = fun n : ℕ => A*Real.sqrt (Real.log n*(n : ℝ)^(-1 : ℝ)) := funext fun n => by rw [Real.rpow_neg_one]; rfl
  rw [h₄]
  exact h₂

theorem eventually_one_le_log : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1

theorem scale_inv_order {A : ℝ} (hA : 0 < A) : Order (fun n => (scale A n)⁻¹) (-(1/2)) := by
  have h₁ := (order_const (inv_nonneg.mpr hA.le)).mul (order_power (-(1/2)))
  rw [zero_add] at h₁
  refine h₁.of_le (Eventually.of_forall fun n => inv_nonneg.mpr (mul_nonneg hA.le (Real.sqrt_nonneg _))) ?_
  filter_upwards [eventually_one_le_log,eventually_gt_atTop 0] with n hl hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [scale,mul_inv,neg_neg]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hA.le)
  rw [← Real.sqrt_inv,inv_div,← Real.sqrt_eq_rpow]
  exact Real.sqrt_le_sqrt (div_le_self hn'.le hl)

end NonparametricBayes.LogRate
end
