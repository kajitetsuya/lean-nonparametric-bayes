/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.DirichletLimit.OuterLayer

/-! # Conditional oscillation from the joint measurable majorant
GV (2017), Theorem 12.2, pp. 364–365. Combine the finite layer
comparison with the unrestricted multiplier limsup theorem of the
empirical-process library.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Real Set Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
namespace NonparametricBayes.OuterTest

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {R : Measure ℝ} [IsProbabilityMeasure R] {H F : Set (X → ℝ)}
    {G : X → ℝ} {n : ℕ}

def jointMean (P : Measure X) (R : Measure ℝ) (H : Set (X → ℝ)) (n : ℕ) :=
  (∫⁻ x, multiplierJointStarAvg P R H x ∂Measure.pi (fun _ : Fin n => P)) /
    ENNReal.ofReal √n

def maximumMean (R : Measure ℝ) (n : ℕ) :=
  (ENNReal.ofReal √n)⁻¹ * ∫⁻ w : Fin n → ℝ, ⨆ i, ‖w i‖ₑ ∂Measure.pi (fun _ : Fin n => R)

theorem jointMean_le {C M : ℝ≥0∞}
    (h : ∀ k, blockMean P (evals H) k ≤ envelopePrice C M k) (hn : 0 < n) :
    jointMean P R H n ≤ 2*C*maximumMean R n + 2*lorentzNorm R 2*M := by
  let μ := Measure.pi fun _ : Fin n => P
  let ν := Measure.pi fun _ : Fin n => R
  let T := fun p : (Fin n → X) × (Fin n → ℝ) => ⨆ f ∈ H, ‖∑ i, p.2 i * f (p.1 i)‖ₑ
  have he : jointMean P R H n = outerLIntegral (μ.prod ν) T / ENNReal.ofReal √n := by
    rw [outerLIntegral_eq_lintegral_measurableCover,
      lintegral_prod _ (measurable_measurableCover _ _).aemeasurable]
    rfl
  have hh := outerLIntegral_prod_pi_le P (evals H) h ν
  simp only [iSup_subtype,evals] at hh
  rw [he,ENNReal.div_eq_inv_mul]
  have hL := lintegral_layerWeight_le R n
  have hs : 0 < ENNReal.ofReal √(n:ℝ) := by positivity
  have he' := ENNReal.inv_mul_cancel hs.ne' ENNReal.ofReal_ne_top
  refine (mul_le_mul_right (hh.trans (mul_le_mul_right
    (add_le_add le_rfl (mul_le_mul_left hL M)) _)) _).trans_eq ?_
  rw [mul_add,mul_add]
  congr 1
  · unfold maximumMean ν
    ac_rfl
  · calc
      _ = (ENNReal.ofReal √(n:ℝ))⁻¹ * ENNReal.ofReal √(n:ℝ) *
          (2*lorentzNorm R 2*M) := by ac_rfl
      _ = _ := by rw [he',one_mul]

theorem limsup_jointMean_le {C M : ℝ≥0∞} (hC : C ≠ ⊤) (hL : lorentzNorm R 2 ≠ ⊤)
    (h : ∀ k, blockMean P (evals H) k ≤ envelopePrice C M k) :
    limsup (jointMean P R H) atTop ≤ 2*lorentzNorm R 2*M := by
  have ht : Tendsto (fun n => 2*C*maximumMean R n) atTop (𝓝 0) := by
    simpa [maximumMean] using ENNReal.Tendsto.const_mul
      (tendsto_lintegral_iSup_enorm_div_sqrt R hL)
      (Or.inr (ENNReal.mul_ne_top (by norm_num) hC)) (a := 2*C)
  have hu := ht.add_const (2*lorentzNorm R 2*M)
  rw [zero_add] at hu
  exact (limsup_le_limsup ((eventually_gt_atTop 0).mono fun _ hn =>
    jointMean_le h hn) (by isBoundedDefault) (by isBoundedDefault)).trans_eq
      hu.limsup_eq

def guardCost (P : Measure X) (R : Measure ℝ) (H : Set (X → ℝ)) (n : ℕ) (x : ℕ → X) :=
  multiplierJointStarAvg P R H (fun i : Fin n => x i) / ENNReal.ofReal √n

theorem guard_measurable (P : Measure X) (R : Measure ℝ) [IsProbabilityMeasure R]
    (H : Set (X → ℝ)) (n : ℕ) : Measurable (guardCost P R H n) :=
  ((measurable_jointStarAverage _ _ _).comp
    (Measurable.of_eval fun _ => measurable_pi_apply _)).div_const _

theorem outerLIntegral_sq_envSup_lt_top {H : Set (X → ℝ)} (hG : MemLp G 2 P)
    (hn : ∀ x, 0 ≤ G x) (hg : ∀ f ∈ H, ∀ z, |f z| ≤ G z) :
    outerLIntegral P (fun x => envSup H x^2) < ⊤ := by
  refine lt_of_le_of_lt (outer_le hG.integrable_sq.aemeasurable.ennreal_ofReal ?_)
    hG.integrable_sq.lintegral_lt_top
  intro x
  rw [ENNReal.ofReal_pow (hn x)]
  apply pow_le_pow_left₀ bot_le _ 2
  refine iSup₂_le fun f hf => ?_
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (hg f hf x)

theorem ae_limsup_guardCost_le (hm : AEMeasurable G P) (hG : MemLp G 2 P)
    (hn : ∀ x, 0 ≤ G x) (hg : ∀ f ∈ H, ∀ z, |f z| ≤ G z)
    (hi : Integrable (fun t => t) R) (hz : ∫ t, t ∂R = 0) (hL : lorentzNorm R 2 ≠ ⊤)
    {M : ℝ≥0∞} (h : ∀ᶠ k : ℕ in atTop,
      outerLIntegral (Measure.pi fun _ : Fin k => P) (rowNorm (evals H) k) ≤ M) :
    ∀ᵐ ω ∂canonLaw P, limsup (fun n => guardCost P R H n ω) atTop ≤
      ENNReal.ofReal (6*√2) * (2*lorentzNorm R 2*M) := by
  obtain ⟨C,hC,hb⟩ := exists_blockMean_le_envelopePrice P (evals H) hm (hG.integrable one_le_two)
    (fun h => hg h h.2) h
  filter_upwards
      [ae_limsup_multiplierJointStarAvg_le P R H hi hz (outerLIntegral_sq_envSup_lt_top hG hn hg)]
    with ω hω
  exact hω.trans (mul_le_mul_right (limsup_jointMean_le hC hL hb) _)

end NonparametricBayes.OuterTest
end
