/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.TemperedArray
public import NonparametricBayes.Series.SharpExceptions

/-! # From prefix prices to infinite sequence contraction
Agapiou, Castillo, and Egels, arXiv:2606.20480v2, Theorems 1 and 3, PDF pp. 6–8. The cost budget is uniform
in finite prefixes, and the tail estimate has no leading loss at
the limiting step. The signal need not be square summable here.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.TemperedPosterior

open HeavyTailedSeries
open scoped Topology
attribute [local instance] isMarkovKernel_scalar isMarkovKernel_observe isMarkovKernel_dataLaw
    isMarkovKernel_array

variable {ρ n r : ℝ} {M : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (M i)]

theorem prefix_le {X : Type*} [MeasurableSpace X] {P : Measure X}
    {R : Kernel X (ℕ → ℝ)} [IsMarkovKernel R] (g : ℕ → ℝ)
    (hn : 0 < n) (hr : 0 ≤ r) {v : ℝ≥0∞}
    (h : ∀ j : ℕ, (∫⁻ y, R y {f | n*r < weighted (Finset.range j) (fun _ => √n) g f} ∂P) ≤ v) :
    (∫⁻ y, R y {f | ENNReal.ofReal r < sequenceLoss g f} ∂P) ≤ v := by
  let A := fun j : ℕ => {f : ℕ → ℝ | ENNReal.ofReal r <
    ∑ i ∈ Finset.range j, ENNReal.ofReal ((f i-g i)^2)}
  have hu : {f | ENNReal.ofReal r < sequenceLoss g f} = ⋃ j, A j := by
    ext f
    simp only [sequenceLoss,ENNReal.tsum_eq_iSup_nat,A,mem_ofPred_eq,mem_iUnion,lt_iSup_iff]
  have hm : Monotone A := by
    intro i j hij f hf
    exact lt_of_lt_of_le hf (Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun i => ENNReal.ofReal ((f i-g i)^2))
      (Finset.range_mono hij) fun _ _ _ => bot_le)
  have ha (j) : MeasurableSet (A j) := measurableSet_lt measurable_const (by fun_prop)
  have he (j) : A j = {f | n*r < weighted (Finset.range j) (fun _ => √n) g f} := by
    ext f
    simp only [A,mem_ofPred_eq,weighted,mul_pow,sq_sqrt hn.le,← Finset.mul_sum,
      ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
      mul_lt_mul_iff_of_pos_left hn]
    rw [← not_le,ENNReal.ofReal_le_ofReal_iff hr,not_le]
  rw [hu,← Measure.bind_apply (MeasurableSet.iUnion ha) R.aemeasurable,hm.measure_iUnion]
  exact iSup_le fun j => by rw [Measure.bind_apply (ha j) R.aemeasurable,he];exact h j

/-- The tempered posterior with power `ρ` for independent normal observations at sample size `n`.
-/
def posterior (M : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)] (ρ : ℝ) (n : ℕ) :=
  array M ρ (fun _ => √(n:ℝ))

theorem isMarkovKernel_posterior (M : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)]
    (ρ : ℝ) (n : ℕ) : IsMarkovKernel (posterior M ρ n) := isMarkovKernel_array _ _ _

attribute [local instance] isMarkovKernel_posterior isMarkovKernel_directData

def Pays (M : ℕ → Measure ℝ) (ρ : ℝ) (n : ℕ) (g : ℕ → ℝ) (b : ℝ) : Prop :=
  ∀ j : ℕ, e (-b) ≤ ∏ i ∈ Finset.range j, comparisonMass (M i) ρ (√(n:ℝ)) (g i)

theorem lintegral_directData_le_e (hρ : 0 < ρ) (hu : ρ < 1) {n : ℕ} (hn : 0 < n)
    {g : ℕ → ℝ} {b : ℝ} (hm : Pays M ρ n g b) (hr : 0 ≤ r) :
    (∫⁻ y, posterior M ρ n y {f | ENNReal.ofReal r < sequenceLoss g f} ∂directData n g) ≤
      e (2*b-benefit ρ*(n*r)) :=
  prefix_le g (by positivity : 0 < (n:ℝ)) hr
    (fun j => lintegral_dataLaw_le_e M hρ hu (fun _ => √(n:ℝ)) g _ (hm j))

theorem tendsto_norm (hρ : 0 < ρ) (hu : ρ < 1) {g b R : ℕ → ℝ}
    (hm : ∀ᶠ n in atTop, Pays M ρ n g (b n))
    (hr : ∀ᶠ n in atTop, 0 ≤ R n)
    (he : Tendsto (fun n : ℕ => benefit ρ*(n*(R n)^2)-2*b n) atTop atTop) :
    Tendsto (fun n => ∫⁻ y, posterior M ρ n y
      {f | ENNReal.ofReal (R n) < sequenceDistance g f} ∂directData n g) atTop (𝓝 0) := by
  have ht := ENNReal.tendsto_ofReal (tendsto_exp_neg_atTop_nhds_zero.comp he)
  rw [ENNReal.ofReal_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [hm,hr,eventually_gt_atTop (0:ℕ)] with n hn hv hp
  refine le_trans ?_ ((lintegral_directData_le_e hρ hu hp hn (sq_nonneg (R n))).trans_eq ?_)
  · refine lintegral_mono fun y => measure_mono fun f hf => ?_
    rw [mem_ofPred_eq,ENNReal.ofReal_pow hv,← sequenceDistance_sq,
      ← ENNReal.rpow_natCast,← ENNReal.rpow_natCast]
    exact ENNReal.rpow_lt_rpow hf (by norm_num)
  simp [e,neg_sub]

end NonparametricBayes.TemperedPosterior
