/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayesExamples.Parametric
public import NonparametricBayes.Contraction.LowerRate

/-! # Matching lower and upper rates for the uniform-prior Bernoulli example
GV (2017), Definition 8.34, pp. 218–219. Use the small-prior-mass argument
separately for each vanishing multiplier. Information at the witness stays
bounded, and the chosen version may be any reverse disintegration.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes.Examples
open Hellinger

theorem coin_small_interval (p m r : ℝ) (hr : 0 < r) :
    uniformPrior {θ | ENNReal.ofReal |p-θ| ≤ ENNReal.ofReal m * ENNReal.ofReal r} ≤
      ENNReal.ofReal (2*|m| * r) := by
  have he : ENNReal.ofReal m * ENNReal.ofReal r ≤ ENNReal.ofReal (|m| * r) := by
    rw [ENNReal.ofReal_mul (abs_nonneg _)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_abs_self m)) le_rfl
  refine le_trans (b := uniformPrior (Icc (p - |m| * r) (p + |m| * r))) (measure_mono ?_) ?_
  · intro x hx
    have h := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ |m| * r)).mp (le_trans hx he)
    exact ⟨by linarith [(abs_le.mp h).2],by linarith [(abs_le.mp h).1]⟩
  refine (Measure.restrict_le_self (μ := (volume : Measure ℝ)) (s := Icc 0 1) _).trans ?_
  rw [Real.volume_Icc, show p + |m| * r-(p - |m| * r)=2*|m| * r by ring]

theorem coin_lower_of_posterior {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
    {R : ∀ n : ℕ, Kernel (Fin n → Bool) ℝ} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior uniformPrior (flips n) (R n)) :
    LowerRate atTop (fun n => flips n p) R (fun _ θ => ENNReal.ofReal |p-θ|)
      (fun n => ENNReal.ofReal (coinRadius n)) := by
  let a := min (p/2) ((1-p)/2)
  have ha : 0 < a := lt_min (half_pos hp.1) (half_pos (sub_pos.mpr hp.2))
  have h₁ : 2*a ≤ p := by linarith [show a ≤ p/2 from min_le_left _ _]
  have h₂ : 2*a ≤ 1-p := by linarith [show a ≤ (1-p)/2 from min_le_right _ _]
  obtain ⟨v,hv⟩ := exists_gt (max 0 (max (klUpperCoeff a⁻¹ * (2/a))
    (variationUpperCoeff a⁻¹ 2 * (2/a))))
  simp only [max_lt_iff] at hv
  intro m hm
  let δ := fun n => ENNReal.ofReal (Real.exp (2*v)*(2*|m n|))
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using ENNReal.tendsto_ofReal ((hm.abs.const_mul 2).const_mul (Real.exp (2*v)))
  refine rejects_of_moment_ratio hR hδ (k := fun _ => 2) (t := fun _ => v)
    (W := fun n => Icc p (p+coinRadius n)) ?_
  filter_upwards [eventually_gt_atTop 0,coinRadius_tendsto.eventually (gt_mem_nhds ha)]
    with n hn hr
  have hpos := coinRadius_pos hn
  have hw := coin_witness_mass hp.1.le (show p+coinRadius n ≤ 1 by linarith)
  refine ⟨hv.1.le,by norm_num,measurableSet_Icc,?_,?_,?_⟩
  · rw [hw]; exact ENNReal.ofReal_pos.mpr hpos
  · intro θ hθ
    rw [Real.rpow_two,Real.sq_sqrt hv.1.le]
    exact coin_local_witness ha h₁ h₂ hv.2.1 hv.2.2 hn hr.le hθ
  · refine (coin_small_interval p (m n) _ hpos).trans_eq ?_
    unfold δ
    rw [hw,← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.exp_neg]
    field_simp

theorem coin_parametric_annulus {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
    {R : ∀ n : ℕ, Kernel (Fin n → Bool) ℝ} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior uniformPrior (flips n) (R n))
    {m M : ℕ → ℝ} (hm : Tendsto m atTop (𝓝 0)) (hM : Tendsto M atTop atTop) :
    Rejects atTop (fun n => flips n p) R
      (fun n => {θ | ENNReal.ofReal (m n) * ENNReal.ofReal (coinRadius n) <
        ENNReal.ofReal |p-θ| ∧ ENNReal.ofReal |p-θ| <
        ENNReal.ofReal (M n) * ENNReal.ofReal (coinRadius n)}ᶜ) :=
  (coin_lower_of_posterior hp hR).rejects_compl_setOf_and_lt (coin_parametric_of_posterior hp hR) hm
      hM

end NonparametricBayes.Examples
