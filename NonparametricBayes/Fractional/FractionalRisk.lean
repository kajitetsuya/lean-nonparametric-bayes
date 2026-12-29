/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.FractionalWeight
public import NonparametricBayes.Contraction.Experiment

/-! # Expected fractional-posterior divergence
GV (2017), Theorem 8.43, pp. 227–228. The corrected order is
candidate first and truth second. The prior penalty and the KL term
both carry the factor γ+1.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
namespace NonparametricBayes
open Hellinger
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    {π : Measure Θ} [IsProbabilityMeasure π] {P : Measure X} [IsProbabilityMeasure P]
    {q : Θ → Measure X} [∀ θ, IsProbabilityMeasure (q θ)]
    {w : X → Θ → ℝ≥0∞}

/-- The likelihood weights raised to the power `a`. -/
def poweredWeights (w : X → Θ → ℝ≥0∞) (a : ℝ) (x : X) (θ : Θ) :=
  powerWeight (w x θ) a

theorem measurable_poweredWeights (hm : Measurable (Function.uncurry w)) (a : ℝ) :
    Measurable (Function.uncurry (poweredWeights w a)) :=
  (hm.ennreal_toReal.pow_const a).ennreal_ofReal

theorem fractional_posterior_scaled_le (hm : Measurable (Function.uncurry w))
    (he : ∀ θ, (fun x => w x θ) =ᵐ[P] (q θ).rnDeriv P)
    (F : Kernel X Θ) [IsMarkovKernel F]
    {s β : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (hb : β ∈ Ioo (0:ℝ) 1)
    {W : Set Θ} (hW : MeasurableSet W) (hp : 0 < π W)
    {t : ℝ} (ht : 0 ≤ t) (h : ∀ θ ∈ W, kl P (q θ) ≤ ENNReal.ofReal t) :
    let a := (1-s)+s*β
    let R := updateKernel π (poweredWeights w a) (measurable_poweredWeights hm a) F
    ENNReal.ofReal s * (∫⁻ x, ∫⁻ θ, negativeLogTransform (q θ) P β ∂R x ∂P) ≤
      ENNReal.ofReal (-Real.log (π W).toReal) + ENNReal.ofReal (a*t) := by
  intro a R
  let D := fun θ => ENNReal.ofReal s * negativeLogTransform (q θ) P β
  have hd : Measurable D := measurable_const.mul (measurable_negativeLogTransform hm he hb)
  have ha : 0 < a := add_pos_of_nonneg_of_pos (sub_nonneg.mpr hs') (mul_pos hs hb.1)
  have hD : (∫⁻ x, ∫⁻ θ, D θ ∂R x ∂P) =
      ENNReal.ofReal s * (∫⁻ x, ∫⁻ θ, negativeLogTransform (q θ) P β ∂R x ∂P) := by
    simp only [D,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [← hD]
  refine expected_calibrated_update_le (measurable_poweredWeights hm a) hd F hW hp
    (mul_nonneg ha.le ht) ?_ ?_
  · intro θ hθ
    have hf : FiniteKL P (q θ) := (h θ hθ).trans_lt ENNReal.ofReal_lt_top
    have hl := (ENNReal.toReal_mono ENNReal.ofReal_ne_top (h θ hθ)).trans_eq
      (ENNReal.toReal_ofReal ht)
    refine ⟨fun x => a * llr P (q θ) x,(finiteKL_integrable_llr hf).const_mul a,?_,?_⟩
    · rw [integral_const_mul,← kl_toReal_eq_integral_llr _ _ hf]
      exact mul_le_mul_of_nonneg_left hl ha.le
    filter_upwards [he θ,exp_neg_llr (absolutelyContinuous_finiteKL hf)] with x hx he'
    change Real.exp (-llr P (q θ) x) = _ at he'
    simp only [poweredWeights,powerWeight,hx,← he',← Real.exp_mul]
    rw [show -llr P (q θ) x * a = -(a * llr P (q θ) x) by ring]
  have hu : Measurable (Function.uncurry (fun x θ => poweredWeights w a x θ * expLoss (D θ))) :=
    (measurable_poweredWeights hm a).mul ((measurable_expLoss.comp hd).comp measurable_snd)
  rw [lintegral_lintegral_swap hu.aemeasurable]
  refine (lintegral_mono (g := fun _ => 1) ?_).trans (by simp)
  intro θ
  refine le_trans (le_of_eq (lintegral_congr_ae ?_))
      (lintegral_powerWeight_le_one (q θ) P hs hs' hb)
  filter_upwards [he θ] with x hx
  simp only [poweredWeights,hx,D,a]

theorem fractional_posterior_loss_le (hm : Measurable (Function.uncurry w))
    (he : ∀ θ, (fun x => w x θ) =ᵐ[P] (q θ).rnDeriv P)
    (F : Kernel X Θ) [IsMarkovKernel F]
    {γ β : ℝ} (hγ : 0 ≤ γ) (hb : β ∈ Ioo (0:ℝ) 1)
    {W : Set Θ} (hW : MeasurableSet W) (hp : 0 < π W)
    {t : ℝ} (ht : 0 ≤ t) (h : ∀ θ ∈ W, kl P (q θ) ≤ ENNReal.ofReal t) :
    let a := (γ+β)/(γ+1)
    let R := updateKernel π (poweredWeights w a) (measurable_poweredWeights hm a) F
    (∫⁻ x, ∫⁻ θ, negativeLogTransform (q θ) P β ∂R x ∂P) ≤
      ENNReal.ofReal ((γ+1)*(a*t-Real.log (π W).toReal)) := by
  have hu : 0 < γ+1 := by positivity
  have hs := inv_pos.mpr hu
  have hl : (γ+1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hh := fractional_posterior_scaled_le hm he F hs hl hb hW hp ht h
  have hk : (1-(γ+1)⁻¹)+(γ+1)⁻¹*β = (γ+β)/(γ+1) := by field_simp;ring
  dsimp only at hh ⊢
  rw [hk] at hh
  have hx := mul_le_mul_of_nonneg_left hh (zero_le : (0:ℝ≥0∞) ≤ ENNReal.ofReal (γ+1))
  rw [← mul_assoc,← ENNReal.ofReal_mul hu.le,mul_inv_cancel₀ hu.ne',ENNReal.ofReal_one,one_mul] at hx
  have hm' : (π W).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := π) (s := W))
  have hlog := neg_nonneg.mpr (Real.log_nonpos ENNReal.toReal_nonneg hm')
  have hb' := hb.1
  rw [← ENNReal.ofReal_add hlog (by positivity),← ENNReal.ofReal_mul hu.le] at hx
  exact hx.trans_eq (by rw [sub_eq_add_neg,add_comm (-Real.log (π W).toReal)])

end NonparametricBayes
