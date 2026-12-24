/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.TailPrices

/-! # Vanishing head and tail error at the logarithmic cutoff
Agapiou, Castillo, and Egels, arXiv:2505.15543v2, Theorem 1, PDF pp. 6–7. The price estimates are under
the true experiment, without moment or support assumptions
on the base law. In particular Cauchy tails are allowed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

open scoped Topology
attribute [local instance] scale_probability observe_markov reverse_markov productPrior_prob
  product_markov data_markov

def lowBad (β C p D d : ℝ) (n : ℕ) (g : ℕ → ℝ) :=
  exceptions (↑(Finset.range (sobWindow β (d*p) n)))
    (fun i => miss (√(n:ℝ)) (g i) (sharpRadius C p D d n))

def badPair (β C p D d : ℝ) (n : ℕ) (g : ℕ → ℝ) :=
  lowBad β C p D d n g ∪ highBad β (d*p) n g

/-- The sampling kernel of the direct sequence model with sample size `n`. -/
def directData (n : ℕ) := dataLaw (fun _ : ℕ => √(n:ℝ))

theorem direct_markov (n : ℕ) : IsMarkovKernel (directData n) := data_markov _

attribute [local instance] direct_markov

variable {β C p D d A G : ℝ} {H : Measure ℝ} [IsProbabilityMeasure H]
  {s : ℕ → ℕ → ℝ} {g : ℕ → ℝ}

def directUpdate (H : Measure ℝ) [IsProbabilityMeasure H] (s : ℕ → ℕ → ℝ) (n : ℕ) :=
  productUpdate (productPrior H (s n)) (fun _ => √(n:ℝ))

theorem direct_update_markov (n : ℕ) : IsMarkovKernel (directUpdate H s n) :=
  product_markov _ _

attribute [local instance] direct_update_markov

theorem sharp_low_error (hb : 0 < β) (hf : IntervalFloor H C p) (hc : 0 ≤ C)
    (hp : 1 ≤ p) (hD : 0 ≤ D) (hd : 1 ≤ d) (hs : HeadFloor s D d) (hg : ∀ i, |g i| ≤ G) :
    Tendsto (fun n => ∫⁻ y, directUpdate H s n y (lowBad β C p D d n g) ∂directData n g)
      atTop (𝓝 0) := by
  have hz : Tendsto (fun n : ℕ => ENNReal.ofReal (3*(n:ℝ)^(-(1/4:ℝ)))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (((tendsto_rpow_neg_atTop
      (by norm_num : (0:ℝ) < 1/4)).comp tendsto_natCast_atTop_atTop).const_mul 3)
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [hs,ht.eventually (eventually_ge_atTop 1),ht.eventually (eventually_ge_atTop (G+2)),
    sobWindow_bounds hb (by positivity : 0 < d*p),eventually_gt_atTop (0:ℕ)] with n hn hl he hu h
  have hi : 1 ≤ (n:ℝ) := by exact_mod_cast show 1 ≤ n from h
  have hj := hu.2.1
  refine le_trans (low_window (H := H) (s := s n) (t := fun _ => √(n:ℝ)) (g := g)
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

theorem sharp_high_error (hb : 0 < β) (hf : IntervalFloor H C p)
    (hh : WeakTail H A) (hs : TailWindow s β d) (g : ℕ → ℝ) :
    Tendsto (fun n => ∫⁻ y, directUpdate H s n y (highBad β d n g) ∂directData n g)
      atTop (𝓝 0) := by
  have he : highError H A ≠ ∞ := ENNReal.add_ne_top.mpr ⟨by norm_num,
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (hf.reserve _).ne') ENNReal.ofReal_ne_top⟩
  have hz := ENNReal.Tendsto.const_mul (weak_price_zero (slack_pos hb) freq
    freq_ge (weak_freq_sum (slack_pos hb))) (Or.inr he)
  rw [mul_zero] at hz
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (.of_forall fun _ => bot_le) (weak_high_row hb hh _ hs)

theorem sharp_exception_limit (hb : 0 < β) (hf : IntervalFloor H C p) (hc : 0 ≤ C)
    (hp : 1 ≤ p) (hD : 0 ≤ D) (hd : 1 ≤ d) (hs : HeadFloor s D d) (hg : ∀ i, |g i| ≤ G)
    (hh : WeakTail H A) (hu : TailWindow s β (d*p)) :
    Tendsto (fun n => ∫⁻ y, directUpdate H s n y (badPair β C p D d n g) ∂directData n g)
      atTop (𝓝 0) := by
  have he := (sharp_low_error hb hf hc hp hD hd hs hg).add (sharp_high_error hb hf hh hu g)
  rw [zero_add] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (.of_forall fun _ => bot_le) (.of_forall fun n => ?_)
  have hm : MeasurableSet (lowBad β C p D d n g) :=
    exceptions_measurable _ (fun _ => miss_measurable _ _ _)
  rw [← lintegral_add_left ((directUpdate H s n).measurable_coe hm)]
  exact lintegral_mono fun _ => measure_union_le _ _

end NonparametricBayes.HeavyTailedSeries
