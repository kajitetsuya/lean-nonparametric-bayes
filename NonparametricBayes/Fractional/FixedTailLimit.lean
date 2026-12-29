/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.FixedTailLaw

/-! # Closed-ball concentration with different upper and lower powers
Agapiou, Castillo, and Egels, arXiv:2606.20480v2, Theorem 1, PDF p. 6. Every sufficiently large fixed
multiplier works. The upper-tail exponent may be arbitrarily
small and positive.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.TemperedPosterior

open HeavyTailedSeries
open scoped Topology
attribute [local instance] isProbabilityMeasure_polynomialPrior isMarkovKernel_posterior
    isMarkovKernel_directData

theorem tendsto_inside_of_outside {P : ℕ → Measure (ℕ → ℝ)} [∀ n, IsProbabilityMeasure (P n)]
    {R : ℕ → Kernel (ℕ → ℝ) (ℕ → ℝ)} [∀ n, IsMarkovKernel (R n)]
    {g : ℕ → ℝ} {r : ℕ → ℝ}
    (h : Tendsto (fun n => ∫⁻ y, R n y {f | ENNReal.ofReal (r n) < sequenceDistance g f}
      ∂P n) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ y, R n y {f | sequenceDistance g f ≤ ENNReal.ofReal (r n)}
      ∂P n) atTop (𝓝 1) := by
  let A (n) := {f | ENNReal.ofReal (r n) < sequenceDistance g f}
  have ha (n) : MeasurableSet (A n) := measurableSet_lt measurable_const (measurable_sequenceDistance g)
  have he (n) : (∫⁻ y, R n y {f | sequenceDistance g f ≤ ENNReal.ofReal (r n)} ∂P n) =
      1 - (∫⁻ y, R n y (A n) ∂P n) := by
    have h₁ : (A n)ᶜ = {f | sequenceDistance g f ≤ ENNReal.ofReal (r n)} := by ext; simp [A]
    rw [← h₁,← Measure.bind_apply (ha n).compl (R n).aemeasurable,
      ← Measure.bind_apply (ha n) (R n).aemeasurable,prob_compl_eq_one_sub (ha n)]
  simp_rw [he]
  have ht := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1:ℝ≥0∞))) h (Or.inr ENNReal.zero_ne_top)
  rw [tsub_zero] at ht
  exact ht

theorem contraction_fixed_power {α β L ρ p q c d A B m : ℝ} {H : Measure ℝ} [IsProbabilityMeasure H]
    {h : ℝ → ℝ} {f : ℕ → ℝ}
    (ha : 0 < α) (hb : 0 < β) (hl : 0 ≤ L) (hg : Hyper f β L)
    (hr : 0 < ρ) (hu : ρ < 1) (hp : 0 < p) (hq : 0 < q)
    (hh : H = volume.withDensity (fun x => ENNReal.ofReal (h x))) (hm : Measurable h)
    (hs : ∀ x, h (-x) = h x) (hc : 0 < c) (hd : 0 ≤ d)
    (hlo : ∀ x, 0 ≤ x → c*exp (-(d*x^p)) ≤ h x)
    (hA : 0 ≤ A) (hB : 0 < B) (hhi : ∀ x, m ≤ x → H (Ici x) ≤ ENNReal.ofReal (A*exp (-(B*x^q)))) :
    ∀ᶠ K : ℝ in atTop, Tendsto (fun n =>
      ∫⁻ y, posterior (polynomialPrior H α) ρ n y
        {u | sequenceDistance f u ≤ ENNReal.ofReal (K*fixedRate p α β n)} ∂directData n f)
      atTop (𝓝 1) := by
  have he : moment H 2 ≠ ∞ :=
    moment_ne_top hA hB hq (symmetric_density_eq hh hm hs) hhi
  have hf := lowerDensity_abs_log_add hh hc hd hp (fun x => by
    have hi : h |x| = h x := by
      rcases le_total 0 x with hx|hx
      · rw [abs_of_nonneg hx]
      rw [abs_of_nonpos hx,hs]
    exact (hlo _ (abs_nonneg _)).trans_eq hi)
  have hv : moment H 2 ≤ ENNReal.ofReal (moment H 2).toReal := (ENNReal.ofReal_toReal he).symm.le
  have ht := (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).const_mul_atTop (benefit_pos hr hu)
  filter_upwards [eventually_gt_atTop (0:ℝ),ht.eventually (eventually_gt_atTop
    (2*costBound (|log c|+d) p L α (min α β) ρ (moment H 2).toReal))] with K hK hprice
  apply tendsto_inside_of_outside
  refine (tendsto_polynomial hf (by positivity) hp hl (lt_min ha hb) (min_le_left _ _)
    hr hu ENNReal.toReal_nonneg hv (hg.weaken hl (min_le_right _ _)) hK hprice).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [rate_eq _ _ _ hn]

end NonparametricBayes.TemperedPosterior
