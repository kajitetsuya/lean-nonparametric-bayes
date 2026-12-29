/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.TraceMoment
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # From trace moments to a spectral tail probability
Rosa, arXiv:2512.20503v1, Theorem 2. It is enough to compare an arbitrary bad event
with the scalar trace pointwise. No measurable spectral basis
or measurability of the bad event is needed for the upper bound.
-/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.EmpiricalGram

open Matrix

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype ι] [DecidableEq ι] {Y : Ω → Matrix ι ι ℝ} {k : ℕ} {t : ℝ}

theorem two_mul_pow_le_high {A : Matrix ι ι ℝ} (ha : A.IsHermitian)
    (ht : 0 < t) (i : ι) (he : 2*t ≤ |ha.eigenvalues i|) (k : ℕ) :
    (2*t)^(2*k+2) ≤ high A k := by
  have hh := Finset.single_le_sum (f := fun j => ha.eigenvalues j ^ (2*(k+1)))
    (fun j _ => even_nonneg _ _) (Finset.mem_univ i)
  unfold high
  rw [trace_pow_eq_sum ha,show 2*k+2 = 2*(k+1) by omega]
  exact (pow_le_pow_left₀ (by positivity) he _).trans ((abs_even_eq _ _).trans_le hh)

omit [IsProbabilityMeasure μ] in
theorem trace_tail_le (ht : 0 < t)
    (hy : ∀ᵐ x ∂μ, (Y x).IsHermitian)
    (hi : Integrable (fun x => high (Y x) k) μ)
    (hm : (∫ x, high (Y x) k ∂μ) ≤ (Fintype.card ι:ℝ)*t^(2*k+2))
    {A : Set Ω} (h : ∀ᵐ x ∂μ, x ∈ A → (2*t)^(2*k+2) ≤ high (Y x) k) :
    μ A ≤ ENNReal.ofReal ((Fintype.card ι:ℝ)/4^(k+1)) := by
  have hn : ∀ᵐ x ∂μ, 0 ≤ high (Y x) k := by
    filter_upwards [hy] with x hx
    unfold high
    simpa only [mul_add,mul_one] using even_trace_sum_nonneg hx (k+1)
  have he : ENNReal.ofReal ((2*t)^(2*k+2)) * μ A ≤
      ENNReal.ofReal ((Fintype.card ι:ℝ)*t^(2*k+2)) := by
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal hm)
    rw [ofReal_integral_eq_lintegral_ofReal hi hn]
    refine le_trans (mul_le_mul' le_rfl (measure_mono_ae ?_))
      (mul_meas_ge_le_lintegral₀ hi.aemeasurable.ennreal_ofReal _)
    exact h.mono fun _ hx hA => ENNReal.ofReal_le_ofReal (hx hA)
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr
    (show 0 < (2*t)^(2*k+2) by positivity)).ne' ENNReal.ofReal_ne_top).mp
  refine he.trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_pow,show (2:ℝ)^(2*k+2) = 4^(k+1) by
    rw [show 2*k+2 = 2*(k+1) by omega,pow_mul];norm_num]
  field_simp

end NonparametricBayes.EmpiricalGram
