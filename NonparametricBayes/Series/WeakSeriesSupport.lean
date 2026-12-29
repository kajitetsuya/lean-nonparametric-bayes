/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.WeakLoss

/-! # Square summability without moments of the coefficient law
Agapiou, Castillo, and Egels, arXiv:2505.15543v2, Theorem 1, PDF pp. 6–7. Weak-tail control is applied just
to exceedance events. Finitely many initial coordinates need no
prior scale bound for posterior version transfer.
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

variable {β d A : ℝ} {H : Measure ℝ} [IsProbabilityMeasure H]
    {s : ℕ → ℕ → ℝ} {g : ℕ → ℝ}

theorem weak_support (hb : 0 < β) (hh : WeakTail H A) (hs : TailWindow s β d) :
    ∀ᶠ n in atTop, ∀ᵐ f ∂Measure.infinitePi (productPrior H (s n)), seriesPower 2 f ≠ ∞ := by
  filter_upwards [hs] with n hn
  let J := max n (sobWindow β d n)
  let V := fun i => powerScale β (freq i)
  let U (i : ℕ) := if i < J then (1:ℝ≥0∞) else 0
  have hu : (∑' i, U i) ≠ ∞ := by
    rw [tsum_eq_sum (s := Finset.range J) (fun i hi =>
      ite_eq_right (mt Finset.mem_range.mpr hi))]
    exact ENNReal.sum_ne_top.mpr fun _ _ => by split <;> finiteness
  have hδ := slack_pos hb
  have hp := ((summable_weakPrice (by positivity : 0 < 2*slack β)).mul_left A).tsum_ofReal_ne_top
  have he : ∀ᵐ f ∂Measure.infinitePi (productPrior H (s n)),
      ∀ᶠ i : ℕ in atTop, f i ∉ exceed (V i) := by
    apply ae_eventually_notMem (s := fun i => Function.eval i ⁻¹' exceed (V i))
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hu,hp⟩) ?_
    rw [← tsum_add]
    refine tsum_le_tsum fun i => ?_
    by_cases hi : i < J
    · exact prob_le_one.trans ((show (1:ℝ≥0∞) = U i from (ite_eq_left hi).symm).le.trans le_self_add)
    have hi' := le_of_not_gt hi
    have hx := zero_lt_one.trans_le (freq_ge i)
    have hv : 0 < V i := by unfold V powerScale;positivity
    have hw : n ≤ i := (le_max_left _ _).trans hi'
    have hk : (n:ℝ) ≤ freq i := (Nat.cast_le.mpr hw).trans (le_add_of_nonneg_right zero_le_one)
    have hl := hn i ((le_max_right _ _).trans hi')
    rw [max_eq_right hk,tolerance,ite_eq_right (not_lt.mpr hw),max_eq_right hv.le] at hl
    have hA := zero_le_one.trans hh.1
    have hm : MeasurePreserving (Function.eval i) (Measure.infinitePi (productPrior H (s n)))
        (scaleLaw H (s n i)) := measurePreserving_eval_infinitePi (productPrior H (s n)) i
    refine (hm.measure_preimage (measurableSet_exceed _).nullMeasurableSet).trans_le
      ((hh.measure_scaleLaw_exceed_le _ hv).trans (le_trans ?_ le_add_self))
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀ hv]
    exact (mul_le_mul_of_nonneg_left hl hA).trans_eq (by unfold weakPrice V;ring)
  filter_upwards [he] with f hf
  obtain ⟨j,hj⟩ := eventually_atTop.mp hf
  have ht := scale_energy_ne_top (show 0 < j+1 by omega) hb (w := f)
    (fun i hi => le_of_not_gt (hj i (by omega)))
  exact ht

theorem eventually_weak_versions_ae_eq (hb : 0 < β) (hh : WeakTail H A) (hs : TailWindow s β d)
    (hg : seriesPower 2 g ≠ ∞)
    (R : ℕ → Kernel (ℕ → ℝ) (ℕ → ℝ)) [∀ n, IsMarkovKernel (R n)]
    (hr : ∀ᶠ n in atTop, IsPosterior (Measure.infinitePi (productPrior H (s n))) (directData n) (R n)) :
    ∀ᶠ n in atTop, R n =ᵐ[directData n g] directUpdate H s n := by
  filter_upwards [weak_support hb hh hs,hr] with n hn he
  have hu (i : ℕ) : |(fun _ : ℕ => √(n:ℝ)) i| ≤ √(n:ℝ) :=
    (abs_of_nonneg (sqrt_nonneg _)).le
  exact product_versions_ae_eq _ _ he (hn.mono fun _ h => energy_ne_top (by norm_num) le_rfl h hu)
    (energy_ne_top (by norm_num) le_rfl hg hu)

end NonparametricBayes.HeavyTailedSeries
