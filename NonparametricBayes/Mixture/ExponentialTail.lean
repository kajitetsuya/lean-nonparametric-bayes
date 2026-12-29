/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.NormalizedEnergy
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Exponential moments from a density tail
GV (2017), the tail assumption following (9.10), p. 241,
used in Lemma 9.11, pp. 243–244. A pointwise envelope only
outside a bounded region suffices in any finite dimension.
-/
@[expose] public section
open MeasureTheory Module Filter Real
open scoped Topology
namespace NonparametricBayes

theorem eventually_exp_power_dominates_le {b τ r : ℝ} (hb : 0 < b) (ht : 0 < τ) (hr : 0 < r) :
    ∀ᶠ x in atTop, exp (-b*x^τ) ≤ (1+x)^(-r) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (r/τ) b hb).comp
    (tendsto_rpow_atTop ht)
  filter_upwards [eventually_ge_atTop (1:ℝ),h.eventually
    (gt_mem_nhds (by positivity : 0 < ((2:ℝ)^r)⁻¹))] with x hx he
  have hp := zero_lt_one.trans_le hx
  change (x^τ)^(r/τ)*exp (-b*x^τ) < _ at he
  rw [← rpow_mul hp.le,mul_div_cancel₀ _ ht.ne'] at he
  rw [rpow_neg (by positivity),← one_div,le_div_iff₀ (by positivity)]
  have h₁ : (1+x)^r ≤ 2^r*x^r := by
    rw [← mul_rpow (by norm_num : (0:ℝ) ≤ 2) hp.le]
    exact rpow_le_rpow (by positivity) (by linarith) hr.le
  have h₂ : 2^r*(x^r*exp (-b*x^τ)) ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left he.le (by positivity)).trans_eq (mul_inv_cancel₀ (by positivity))
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le).trans (by rw [mul_assoc];exact h₂)

theorem IsUnitDensity.integrable_exp_two_mul_norm {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsAddHaarMeasure] {p : X → ℝ} (hp : IsUnitDensity μ p)
    {a b c τ : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (ht : 0 < τ)
    (h : ∀ᵐ x ∂μ, a < ‖x‖ → p x ≤ c*exp (-b*‖x‖^τ)) :
    Integrable (fun x => exp (b/2*‖x‖^τ)*p x) μ := by
  let r := (finrank ℝ X:ℝ)+1
  have hr : (finrank ℝ X:ℝ) < r := by unfold r; linarith
  have hr' : 0 < r := (Nat.cast_nonneg _).trans_lt hr
  obtain ⟨R,hR⟩ := eventually_atTop.1 (eventually_exp_power_dominates_le (half_pos hb) ht hr')
  let C := max a R
  have hi := (hp.2.2.1.const_mul (exp (b/2*C^τ))).add
    ((integrable_one_add_norm (μ := μ) hr).const_mul c)
  have hm : Measurable (fun x => exp (b/2*‖x‖^τ)*p x) := by
    have := hp.1
    fun_prop
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards [h,hp.2.1] with x hx hx₀
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),Pi.add_apply]
  by_cases he : ‖x‖ ≤ C
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (rpow_le_rpow (norm_nonneg _) he ht.le)
        (by positivity))) hx₀) (by positivity)
  have he' := lt_of_not_ge he
  refine le_add_of_nonneg_of_le (by positivity) ?_
  calc
    _ ≤ exp (b/2*‖x‖^τ)*(c*exp (-b*‖x‖^τ)) :=
      mul_le_mul_of_nonneg_left (hx ((le_max_left _ _).trans_lt he')) (exp_pos _).le
    _ = c*exp (-(b/2)*‖x‖^τ) := by
      rw [mul_left_comm,← exp_add]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hR _ ((le_max_right _ _).trans he'.le)) hc

end NonparametricBayes
