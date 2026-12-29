/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.FractionalRisk

/-! # An observable update for the dominated fractional theorem
GV (2017), (8.56) and Theorem 8.43, pp. 227–228. Multiplication by a
positive finite data-dependent constant leaves the update unchanged,
including the totalization on invalid normalizers.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
namespace NonparametricBayes
open Hellinger
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]

theorem weightedUpdate_scale (π F : Measure Θ) (w : Θ → ℝ≥0∞)
    {c : ℝ≥0∞} (hc : c ∈ Ioo (0:ℝ≥0∞) ∞) :
    weightedUpdate π (fun θ => c*w θ) F = weightedUpdate π w F := by
  have he : (∫⁻ θ, c*w θ ∂π) ∈ Ioo (0:ℝ≥0∞) ∞ ↔ (∫⁻ θ, w θ ∂π) ∈ Ioo (0:ℝ≥0∞) ∞ := by
    rw [lintegral_const_mul' _ _ hc.2.ne]
    simp [mem_Ioo, pos_iff_ne_zero, lt_top_iff_ne_top, ENNReal.mul_eq_top,hc.1.ne',hc.2.ne]
  by_cases hz : (∫⁻ θ, w θ ∂π) ∈ Ioo (0:ℝ≥0∞) ∞
  · ext s hs
    rw [weightedUpdate_apply (he.mpr hz) hs,weightedUpdate_apply hz hs,
      lintegral_const_mul' _ _ hc.2.ne,lintegral_const_mul' _ _ hc.2.ne,
      ENNReal.mul_div_mul_left _ _ hc.1.ne' hc.2.ne]
  rw [weightedUpdate,ite_eq_right (mt he.mp hz),weightedUpdate,ite_eq_right hz]

theorem weightedUpdate_power_div (π F : Measure Θ) (w : Θ → ℝ≥0∞) (a : ℝ)
    {p : ℝ≥0∞} (hp : p ∈ Ioo (0:ℝ≥0∞) ∞) :
    weightedUpdate π (fun θ => powerWeight (w θ/p) a) F = weightedUpdate π (fun θ => powerWeight (w θ) a) F := by
  have h := ENNReal.toReal_pos hp.1.ne' hp.2.ne
  let c := ENNReal.ofReal ((p.toReal^a)⁻¹)
  have hc : c ∈ Ioo (0:ℝ≥0∞) ∞ :=
    ⟨ENNReal.ofReal_pos.mpr (by positivity),ENNReal.ofReal_lt_top⟩
  have he : (fun θ => powerWeight (w θ/p) a) = fun θ => c * powerWeight (w θ) a := by
    funext θ
    unfold powerWeight c
    rw [ENNReal.toReal_div,Real.div_rpow ENNReal.toReal_nonneg h.le,
      ← ENNReal.ofReal_mul (by positivity),div_eq_mul_inv,mul_comm]
  rw [he,weightedUpdate_scale π F _ hc]

/-- The estimator uses only versions of the model densities. Neither the
external truth nor a density of it enters the posterior rule. -/
theorem density_fractional_loss {π : Measure Θ} [IsProbabilityMeasure π]
    {P μ : Measure X} [IsProbabilityMeasure P] [SigmaFinite μ]
    {q : Θ → Measure X} [∀ θ, IsProbabilityMeasure (q θ)]
    {w : X → Θ → ℝ≥0∞} (hm : Measurable (Function.uncurry w))
    (hP : P ≪ μ) (hq : ∀ θ, q θ ≪ μ)
    (he : ∀ θ, (fun x => w x θ) =ᵐ[μ] (q θ).rnDeriv μ)
    (F : Kernel X Θ) [IsMarkovKernel F]
    {γ β : ℝ} (hγ : 0 ≤ γ) (hb : β ∈ Ioo (0:ℝ) 1)
    {W : Set Θ} (hW : MeasurableSet W) (hp : 0 < π W)
    {t : ℝ} (ht : 0 ≤ t) (h : ∀ θ ∈ W, kl P (q θ) ≤ ENNReal.ofReal t) :
    let a := (γ+β)/(γ+1)
    let R := updateKernel π (poweredWeights w a) (measurable_poweredWeights hm a) F
    (∫⁻ x, ∫⁻ θ, negativeLogTransform (q θ) P β ∂R x ∂P) ≤
      ENNReal.ofReal ((γ+1)*(a*t-Real.log (π W).toReal)) := by
  intro a R
  let r := fun x θ => w x θ / P.rnDeriv μ x
  have hr : Measurable (Function.uncurry r) :=
    hm.div ((Measure.measurable_rnDeriv _ _).comp measurable_fst)
  have hratio (θ) : (fun x => r x θ) =ᵐ[P] (q θ).rnDeriv P := by
    filter_upwards [hP.ae_le (he θ),Measure.rnDeriv_eq_div (hq θ) hP] with x hx hd
    simp only [r,hx,hd]
  refine le_trans (le_of_eq (lintegral_congr_ae ?_))
    (fractional_posterior_loss_le hr hratio F hγ hb hW hp ht h)
  filter_upwards [Measure.rnDeriv_pos hP,hP.ae_le (Measure.rnDeriv_lt_top P μ)] with x hx hy
  have hu := weightedUpdate_power_div π (F x) (w x) a (p := P.rnDeriv μ x) ⟨hx,hy⟩
  exact congrArg (fun m : Measure Θ => ∫⁻ θ, negativeLogTransform (q θ) P β ∂m) hu.symm

end NonparametricBayes
