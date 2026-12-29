/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.TraceScale

/-! # Dimension-dependent concentration from a replacement estimate
Rosa, arXiv:2512.20503v1, Theorem 2. A population upper scale is enough. Only one
polynomial replacement inequality is used at each positive order.
-/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.EmpiricalGram

open Matrix

variable {Ω ι N : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype ι] [DecidableEq ι] [Fintype N]
    {U : N → Ω → Matrix ι ι ℝ} {Y : Ω → Matrix ι ι ℝ} {S : Matrix ι ι ℝ}
    {θ s R : ℝ}

theorem spectral_tail_le (ht : θ ∈ Ioc (0:ℝ) 1) (hs : 0 < s) (hr : 0 < R)
    (hn : 0 < Fintype.card N)
    (hS : (s • (1 : Matrix ι ι ℝ)-S).PosSemidef)
    (hy : ∀ᵐ x ∂μ, (Y x).IsHermitian)
    (he : ∀ x, Y x = ∑ i, (U i x-S))
    (hw : ∀ i k, Integrable (fun x => work (U i x) S (Y x) k) μ)
    (hc : ∀ i k, Integrable (fun x => charge (U i x) S (Y x) k) μ)
    (hb : ∀ i k, (∫ x, work (U i x) S (Y x) k ∂μ) ≤
        factor R k * (∫ x, charge (U i x) S (Y x) k ∂μ))
    (hj : (Fintype.card ι:ℝ) ≤ exp (exponent (Fintype.card N) θ s R / 800))
    {A : Set Ω} (ha : ∀ᵐ x ∂μ, x ∈ A → ∀ h : (Y x).IsHermitian,
      ∃ i, (Fintype.card N:ℝ)*θ*s/2 ≤ |h.eigenvalues i|) :
    μ A ≤ ENNReal.ofReal (exp (1-exponent (Fintype.card N) θ s R/800)) := by
  let n := (Fintype.card N:ℝ)
  let x := exponent n θ s R
  have hp := ht.1
  have hn' : 0 < n := by unfold n;exact_mod_cast hn
  have hx : 0 ≤ x / 400 := by unfold x exponent;positivity
  cases h : ⌊x/400⌋₊ with
  | zero =>
    have h₁ : x/400 < 1 := by simpa [h] using Nat.lt_floor_add_one (x/400)
    exact prob_le_one.trans (ENNReal.one_le_ofReal.mpr
      (Real.one_le_exp_iff.mpr (show 0 ≤ 1-x/800 by linarith)))
  | succ k =>
    have hk := Nat.floor_le hx
    rw [h] at hk
    have hu := two_mul_factor_le_sq hn'.le hs.le hr (show θ ∈ Icc (0:ℝ) 1 from ⟨hp.le,ht.2⟩) hk
    have ht' : 0 < n*θ*s/4 := by positivity
    obtain ⟨hi,hm⟩ := integrable_high_and_integral_high_le_card ht' hs.le hr.le hS hy he
      (fun i => hw i k) (fun i => hc i k) (fun i => hb i k) hu
    have hp' := order_price_le (x := x) hj
    rw [h] at hp'
    refine (trace_tail_le ht' hy hi hm ?_).trans (ENNReal.ofReal_le_ofReal hp')
    filter_upwards [hy,ha] with y hy' ha' hA
    obtain ⟨i,hi'⟩ := ha' hA hy'
    exact two_mul_pow_le_high hy' ht' i ((show 2*(n*θ*s/4) = n*θ*s/2 by ring).trans_le hi') k

end NonparametricBayes.EmpiricalGram
