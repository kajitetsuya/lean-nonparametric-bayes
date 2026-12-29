/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.SharpSeries

/-! # Sharp adaptation uniformly over Sobolev balls
Agapiou, Castillo, and Egels, arXiv:2505.15543v2, Theorem 1, PDF pp. 6–7, with the supremum over the truths in a Sobolev
ball inside the limit. A generalization of `tendsto_sharp_series`. The error bounds depend on the
truth through the ball only.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

open scoped Topology
attribute [local instance] isProbabilityMeasure_scaleLaw isMarkovKernel_observe
    isMarkovKernel_reverseLaw isProbabilityMeasure_productPrior
  isMarkovKernel_productUpdate isMarkovKernel_dataLaw isMarkovKernel_directData
      isMarkovKernel_directUpdate

variable {β C p D d A G E : ℝ} {H : Measure ℝ} [IsProbabilityMeasure H] {s : ℕ → ℕ → ℝ}

/-- The low frequency error for all truths with a common bound on the coefficients. -/
theorem eventually_lintegral_directData_le_ofReal_rpow (hb : 0 < β) (hf : IntervalFloor H C p)
    (hc : 0 ≤ C)
    (hp : 1 ≤ p) (hD : 0 ≤ D) (hd : 1 ≤ d) (hs : HeadFloor s D d) (G : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ g : ℕ → ℝ, (∀ i, |g i| ≤ G) →
      (∫⁻ y, directUpdate H s n y (lowBad β C p D d n g) ∂directData n g) ≤ ENNReal.ofReal (3*(n:ℝ)^(-(1/4:ℝ))) := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hs,ht.eventually (eventually_ge_atTop 1),ht.eventually (eventually_ge_atTop (G+2)),
    sobWindow_bounds hb (by positivity : 0 < d*p),eventually_gt_atTop (0:ℕ)] with n hn hl he hu h g hg
  have hi : 1 ≤ (n:ℝ) := by exact_mod_cast show 1 ≤ n from h
  have hj := hu.2.1
  refine le_trans (lintegral_dataLaw_le_card (H := H) (s := s n) (t := fun _ => √(n:ℝ)) (g := g)
    (R := sharpRadius C p D d n) hi (Finset.range (sobWindow β (d*p) n)) ?_) ?_
  · intro i hh
    have hk := hn i ((Finset.mem_range.mp hh).trans_le hj)
    refine sharp_resolves hf hc hp hD hd hi hl ((add_le_add (hg i) le_rfl).trans he) hk.1 ?_
    rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact (mul_le_of_le_one_right (sqrt_nonneg _) hk.2).trans (sqrt_le_self_iff.mpr (Or.inr hi))
  rw [Finset.card_range]
  refine (mul_le_mul' (Nat.cast_le.mpr hj) le_rfl).trans_eq ?_
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),mul_left_comm,weakPrice,
    show -(1+1/4:ℝ) = -(1/4)-1 by ring,rpow_sub_one (by positivity : (n:ℝ) ≠ 0),
    mul_div_cancel₀ _ (by positivity)]

/-- The high frequency error for all truths. -/
theorem eventually_weak_high_uniform_le (hb : 0 < β) (hh : WeakTail H A) (hs : TailWindow s β d) :
    ∀ᶠ n : ℕ in atTop, ∀ g : ℕ → ℝ,
      (∫⁻ y, productUpdate (productPrior H (s n)) (fun _ => √(n:ℝ)) y (highBad β d n g)
        ∂dataLaw (fun _ => √(n:ℝ)) g) ≤
      highError H A * ∑' i, ENNReal.ofReal (weakPrice (slack β) (max n (freq i))) := by
  filter_upwards [hs,eventually_gt_atTop (0:ℕ)] with n hn hu g
  let v := fun i => highError H A * ENNReal.ofReal (weakPrice (slack β) (max n (freq i)))
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast show 1 ≤ n from hu
  have hδ := slack_pos hb
  refine le_trans (lintegral_dataLaw_le_tsum_indicator _ _ (fun _ => measurableSet_exceed _) v ?_)
      ?_
  · intro i hi
    have hx := hp.trans (le_max_left (n:ℝ) (freq i))
    refine lintegral_observe_le_highError hδ hx (tolerance_pos β n i) hh (hn i hi) ?_ (g i)
    have hz := zero_lt_one.trans_le hx
    have he : |s n i| ≤ (max (n:ℝ) (freq i))⁻¹ := by
      refine (hn i hi).trans ((mul_le_of_le_one_left (by positivity) (tolerance_le hb hu i)).trans ?_)
      rw [← rpow_neg_one]
      exact rpow_le_rpow_of_exponent_le hx (by linarith)
    rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    refine (mul_le_mul_of_nonneg_left he (sqrt_nonneg _)).trans ?_
    rw [← div_eq_mul_inv,div_le_one hz]
    exact (sqrt_le_self_iff.mpr (Or.inr hp)).trans (le_max_left _ _)
  rw [← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun i => by
    by_cases h : i ∈ Ici (sobWindow β d n) <;> simp [h,v]

/-- Adaptation with a sharp logarithmic factor, uniformly over a Sobolev ball. -/
theorem tendsto_iSup_lintegral_directData (hb : 0 < β) (hf : IntervalFloor H C p) (hc : 0 ≤ C)
    (hp : 1 ≤ p) (hD : 0 ≤ D) (hd : 1 ≤ d) (hs : HeadFloor s D d)
    (hh : WeakTail H A) (hu : TailWindow s β (d*p)) (hE : 0 ≤ E)
    {R : ℕ → Kernel (ℕ → ℝ) (ℕ → ℝ)} [∀ n, IsMarkovKernel (R n)]
    (hr : ∀ᶠ n in atTop, IsPosterior (Measure.infinitePi (productPrior H (s n))) (directData n) (R n))
    {B : ℕ → ℝ} (hB : ∀ᶠ n in atTop, sharpFactor β C p D E ≤ B n) :
    Tendsto (fun n => ⨆ g ∈ {g : ℕ → ℝ | (∑' i, ENNReal.ofReal (frequencyWeight β i*(g i)^2)) ≤ ENNReal.ofReal E},
      ∫⁻ y, R n y {f | ENNReal.ofReal (B n*sharpRate β (d*p) n) < sequenceLoss g f} ∂directData n g) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun n : ℕ => ENNReal.ofReal (3*(n:ℝ)^(-(1/4:ℝ)))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (((tendsto_rpow_neg_atTop
      (by norm_num : (0:ℝ) < 1/4)).comp tendsto_natCast_atTop_atTop).const_mul 3)
  have he : highError H A ≠ ∞ := ENNReal.add_ne_top.mpr ⟨by norm_num,
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (hf.reserve_pos _).ne') ENNReal.ofReal_ne_top⟩
  have h₂ := ENNReal.Tendsto.const_mul (tendsto_tsum_ofReal_weakPrice (slack_pos hb) freq
    freq_ge (summable_weakPrice (slack_pos hb))) (Or.inr he)
  rw [mul_zero] at h₂
  have hz := h₁.add h₂
  rw [zero_add] at hz
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hdp : 0 < d*p := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [weak_support hb hh hu,hr,hB,eventually_gt_atTop (0:ℕ),
    ht.eventually (eventually_ge_atTop 1),logDimension_bounds hb hdp,
    sobWindow_bounds hb hdp,eventually_lintegral_directData_le_ofReal_rpow hb hf hc hp hD hd hs
      (|E|+1),eventually_weak_high_uniform_le hb hh hu]
    with n hn₁ hp₁ hB' hn hl hx hw hlo hhi
  refine iSup₂_le fun g hg => ?_
  have hv (i : ℕ) : |(fun _ : ℕ => √(n:ℝ)) i| ≤ √(n:ℝ) := (abs_of_nonneg (sqrt_nonneg _)).le
  have hy₁ : R n =ᵐ[directData n g] directUpdate H s n :=
    product_versions_ae_eq _ _ hp₁ (hn₁.mono fun _ h => energy_ne_top (by norm_num) le_rfl h hv)
      (energy_ne_top (by norm_num) le_rfl (seriesPower_ne_top_and_abs_le hb hg).1 hv)
  have hm : MeasurableSet (lowBad β C p D d n g) :=
      measurableSet_exceptions _ (fun _ => measurableSet_miss _ _ _)
  refine le_trans ?_ (add_le_add (hlo g (seriesPower_ne_top_and_abs_le hb hg).2) (hhi g))
  change _ ≤ (∫⁻ y, directUpdate H s n y (lowBad β C p D d n g) ∂directData n g)+
    ∫⁻ y, directUpdate H s n y (highBad β (d*p) n g) ∂directData n g
  rw [← lintegral_add_left ((directUpdate H s n).measurable_coe hm)]
  refine lintegral_mono_ae ?_
  filter_upwards [hy₁] with y hy
  rw [hy]
  refine le_trans (measure_mono ?_) (measure_union_le _ _)
  intro f h
  by_contra hf'
  have hL : 1 ≤ log n := hl
  have hq : 0 ≤ sharpRate β (d*p) n := by
    have := zero_le_one.trans hL
    unfold sharpRate;positivity
  exact (not_le_of_gt h) ((sharp_loss_le hb hc hD hE hg hn hL hdp hx.1 hw.2.2.2 hf').trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hB' hq)))

end NonparametricBayes.HeavyTailedSeries
