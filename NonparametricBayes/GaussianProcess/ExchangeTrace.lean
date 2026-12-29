/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.ReplacementTrace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Exchangeable trace moments under a replacement symmetry
Rosa, arXiv:2512.20503v1, Theorem 2. The probability space may carry additional
randomness. Only the sum difference, exchange symmetry, and
integrability of the two scalar traces are needed.
-/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.EmpiricalGram

open Matrix

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem exchange_integral_le {f g : Ω → ℝ} {a : ℝ} {e : Ω ≃ᵐ Ω}
    (he : MeasurePreserving e μ μ) (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ᵐ x ∂μ, f x+f (e x) ≤ a*(g x+g (e x))) :
    (∫ x, f x ∂μ) ≤ a*(∫ x, g x ∂μ) := by
  have hf' := he.integrable_comp_of_integrable hf
  have hg' := he.integrable_comp_of_integrable hg
  have hi := integral_mono_ae (hf.add hf') ((hg.add hg').const_mul a) h
  simp only [Pi.add_apply] at hi
  rw [integral_add hf hf',integral_const_mul,integral_add hg hg'] at hi
  simp only [Function.comp_apply,he.integral_comp' f,he.integral_comp' g] at hi
  linarith

variable {U V Y : Ω → Matrix ι ι ℝ} {k : ℕ} {R : ℝ}

def GoodRow (R : ℝ) (A : Matrix ι ι ℝ) := A.IsHermitian ∧ (R • A - A^2).PosSemidef

theorem integral_work_le_factor {e : Ω ≃ᵐ Ω} (he : MeasurePreserving e μ μ)
    (hrow : ∀ᵐ x ∂μ, GoodRow R (U x)) (hs : ∀ᵐ x ∂μ, (Y x).IsHermitian)
    (hu : ∀ x, U (e x) = V x) (hv : ∀ x, V (e x) = U x)
    (hd : ∀ x, Y x-Y (e x) = U x-V x)
    (hf : Integrable (fun x => work (U x) (V x) (Y x) k) μ)
    (hg : Integrable (fun x => charge (U x) (V x) (Y x) k) μ) :
    (∫ x, work (U x) (V x) (Y x) k ∂μ) ≤
      factor R k * (∫ x, charge (U x) (V x) (Y x) k ∂μ) := by
  refine exchange_integral_le he hf hg ?_
  filter_upwards [hrow,hs,he.quasiMeasurePreserving.ae hrow,
    he.quasiMeasurePreserving.ae hs] with x hx hy hv' hz
  rw [hu x] at hv'
  rw [hu x,hv x]
  exact work_add_work_le_factor hx.1 hv'.1 hx.2 hv'.2 hy hz (hd x) k

end NonparametricBayes.EmpiricalGram
