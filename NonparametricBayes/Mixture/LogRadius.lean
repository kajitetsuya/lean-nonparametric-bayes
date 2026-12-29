/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.ExponentialTail

/-! # Logarithmic truncation from one exponential moment
GV (2017), Lemma 9.11, pp. 243–244. A ball suffices in every
dimension. On Euclidean space it is contained in the coordinate
box of the same radius, and the argument works for larger sets.
-/
@[expose] public section
open MeasureTheory Real Set
namespace NonparametricBayes
variable {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X]
    {μ : Measure X} {p : X → ℝ} {a b τ β s : ℝ}

theorem log_radius_exp_eq_one (hb : 0 < b) (ht : 0 < τ) (hβ : 0 < β) (hs : s ∈ Ioc (0:ℝ) 1) :
    s^(2*β)*exp (b*((2*β/b)^τ⁻¹*(-log s)^τ⁻¹)^τ) = 1 := by
  have hn : 0 ≤ -log s := neg_nonneg.mpr (log_nonpos hs.1.le hs.2)
  rw [mul_rpow (by positivity) (by positivity),rpow_inv_rpow (by positivity) ht.ne',
    rpow_inv_rpow hn ht.ne',rpow_def_of_pos hs.1,← exp_add,← mul_assoc b,
    mul_div_cancel₀ _ hb.ne',show log s*(2*β)+2*β*(-log s) = 0 by ring,exp_zero]

theorem log_radius_mass_le (hp : IsUnitDensity μ p) (hb : 0 < b)
    (ht : 0 < τ) (hβ : 0 < β)
    (hi : Integrable (fun x => exp (b*‖x‖^τ)*p x) μ)
    (hs : s ∈ Ioc (0:ℝ) 1) {E : Set X} (he : MeasurableSet E)
    (hE : Metric.closedBall 0 ((2*β/b)^τ⁻¹*(-log s)^τ⁻¹) ⊆ E) :
    (∫ x in Eᶜ, p x ∂μ) ≤ (∫ x, exp (b*‖x‖^τ)*p x ∂μ)*s^(2*β) := by
  have hn : 0 ≤ -log s := neg_nonneg.mpr (log_nonpos hs.1.le hs.2)
  have hs' := hs.1
  rw [← integral_indicator he.compl,mul_comm _ (s^(2*β)),← integral_const_mul]
  refine integral_mono_ae (hp.2.2.1.indicator he.compl) (hi.const_mul _) ?_
  filter_upwards [hp.2.1] with x hx
  by_cases h : x ∈ E
  · rw [indicator_of_notMem (notMem_compl_iff.mpr h)]
    positivity
  rw [indicator_of_mem (mem_compl h),← mul_assoc]
  have hw : x ∉ Metric.closedBall (0:X) ((2*β/b)^τ⁻¹*(-log s)^τ⁻¹) :=
    fun hz => h (hE hz)
  rw [Metric.mem_closedBall,dist_zero_right,not_le] at hw
  refine le_mul_of_one_le_left hx ?_
  calc
    1 = _ := (log_radius_exp_eq_one hb ht hβ hs).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (by positivity) hw.le ht.le) hb.le)) (by positivity)

end NonparametricBayes
