/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.TraceEnvelope
public import NonparametricBayes.GaussianProcess.ExchangeTrace

/-! # From exchange of one observation to a trace moment bound
Rosa, arXiv:2512.20503v1, Theorem 2. The two replacement identities concern integrals
of scalar polynomials. They permit conditional centering and do
not require iid distributions for the original summands.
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
    {t s R : ℝ} {k : ℕ}

theorem integrable_high_and_integral_high_le_card (ht : 0 < t) (hs : 0 ≤ s) (hr : 0 ≤ R)
    (hS : (s • (1 : Matrix ι ι ℝ)-S).PosSemidef)
    (hy : ∀ᵐ x ∂μ, (Y x).IsHermitian)
    (he : ∀ x, Y x = ∑ i, (U i x-S))
    (hw : ∀ i, Integrable (fun x => work (U i x) S (Y x) k) μ)
    (hc : ∀ i, Integrable (fun x => charge (U i x) S (Y x) k) μ)
    (hb : ∀ i, (∫ x, work (U i x) S (Y x) k ∂μ) ≤
        factor R k * (∫ x, charge (U i x) S (Y x) k ∂μ))
    (ha : 2*(factor R k*(t+2*(Fintype.card N:ℝ)*s)) ≤ t^2) :
    Integrable (fun x => high (Y x) k) μ ∧
      (∫ x, high (Y x) k ∂μ) ≤ (Fintype.card ι:ℝ)*t^(2*k+2) := by
  let W := fun x => ∑ i, work (U i x) S (Y x) k
  let C := fun x => ∑ i, charge (U i x) S (Y x) k
  let T := (Fintype.card ι:ℝ)*t^(2*k+2)
  let a := t+2*(Fintype.card N:ℝ)*s
  have hW : Integrable W μ := integrable_finsetSum _ (fun i _ => hw i)
  have hC : Integrable C μ := integrable_finsetSum _ (fun i _ => hc i)
  have hW' (x) : W x = high (Y x) k := work_sum (fun i => U i x) S (he x) k
  have hh : Integrable (fun x => high (Y x) k) μ := hW.congr (.of_forall hW')
  have hp : 0 ≤ ∫ x, high (Y x) k ∂μ := by
    refine integral_nonneg_of_ae (hy.mono fun x hx => ?_)
    change 0 ≤ high (Y x) k
    unfold high
    simpa only [mul_add,mul_one] using even_trace_sum_nonneg hx (k+1)
  have h₁ : (∫ x, high (Y x) k ∂μ) ≤ factor R k * (∫ x, C x ∂μ) := by
    rw [← integral_congr_ae (show W =ᵐ[μ] (fun x => high (Y x) k) from .of_forall hW')]
    unfold W C
    rw [integral_finsetSum _ (fun i _ => hw i),integral_finsetSum _ (fun i _ => hc i),
      Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hb i
  have h₂ := integral_mono_ae (hC.const_mul (t^2))
    (((integrable_const T).add hh).const_mul a)
    (hy.mono fun x hx => trace_envelope_le (U := fun i => U i x) hx ht (he x) hs hS k)
  simp only [Pi.add_apply] at h₂
  rw [integral_const_mul,integral_const_mul,integral_add (integrable_const T) hh,
    integral_const,probReal_univ,one_smul] at h₂
  refine ⟨hh,close_moment_le hp (by positivity) (sq_pos_of_pos ht) ?_ ha⟩
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ factor R k by unfold factor;positivity)
  change t^2 * (∫ x, high (Y x) k ∂μ) ≤ factor R k * a * (T+(∫ x, high (Y x) k ∂μ))
  linarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg t)]

end NonparametricBayes.EmpiricalGram
