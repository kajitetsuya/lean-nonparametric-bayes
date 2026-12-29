/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.SobolevBudget

/-! # Support and version checks for the inverse sequence model
Agapiou and Castillo, arXiv:2308.04916v3, Theorems 1–2, PDF pp. 7–9. Square integrability of the
base law and a statistical tail envelope suffice even for priors
that fix infinitely many coordinates at zero.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

open scoped Topology
attribute [local instance] isProbabilityMeasure_scaleLaw isProbabilityMeasure_productPrior
    isMarkovKernel_dataLaw isMarkovKernel_productUpdate

variable {β ν c C E : ℝ} {κ g : ℕ → ℝ} {s : ℕ → ℕ → ℝ}

theorem seriesPower_ne_top_and_abs_le (hb : 0 < β)
    (hg : (∑' i, ENNReal.ofReal (frequencyWeight β i*(g i)^2)) ≤ ENNReal.ofReal E) :
    seriesPower 2 g ≠ ∞ ∧ ∀ i, |g i| ≤ |E|+1 := by
  have he (i) : ENNReal.ofReal (|g i|^(2:ℝ)) ≤ ENNReal.ofReal (frequencyWeight β i*(g i)^2) := by
    rw [rpow_two,sq_abs]
    exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (sq_nonneg _) (one_le_rpow
      (by simp) (by positivity)))
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((tsum_le_tsum he).trans hg),?_⟩
  intro i
  have h := (he i).trans ((le_tsum
    (f := fun i => ENNReal.ofReal (frequencyWeight β i*(g i)^2)) i).trans
    (hg.trans (ENNReal.ofReal_le_ofReal (le_abs_self E))))
  rw [rpow_two,ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)] at h
  nlinarith [abs_nonneg E]

theorem scale_energy_ne_top {J : ℕ} (hj : 0 < J) (hb : 0 < β)
    {w : ℕ → ℝ} (hw : ∀ i ≥ J, |w i| ≤ freq i ^ (-(1/2+β))) :
    seriesPower 2 w ≠ ∞ := by
  let U (i : ℕ) := if i ∈ Finset.range J then ENNReal.ofReal ((w i)^2) else 0
  have hu : (∑' i, U i) ≠ ∞ := by
    rw [tsum_eq_sum (s := Finset.range J) (fun i hi => by unfold U;rw [ite_eq_right hi])]
    exact ENNReal.sum_ne_top.mpr fun i _ => by unfold U;split <;> finiteness
  have hh := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (high_energy_decay_le hb hj hw)
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hu,hh⟩) ?_
  rw [highEnergy,← tsum_add]
  exact tsum_le_tsum fun i => by
    simp only [U,rpow_two,sq_abs]
    split <;> simp

theorem eventually_inverse_versions_ae_eq (hb : 0 < β) (hv : 0 ≤ ν) (op : Diagonal freq κ ν c C)
    (hs : Fits freq s β) {H : Measure ℝ} [IsProbabilityMeasure H] (hH : moment H 2 ≠ ∞)
    (hg : seriesPower 2 g ≠ ∞)
    (R : ℕ → Kernel (ℕ → ℝ) (ℕ → ℝ)) [∀ n, IsMarkovKernel (R n)]
    (hr : ∀ᶠ n in atTop, IsPosterior (Measure.infinitePi (productPrior H (s n)))
      (dataLaw (sensitivity κ n)) (R n)) :
    ∀ᶠ n in atTop, R n =ᵐ[dataLaw (sensitivity κ n) g]
      productUpdate (productPrior H (s n)) (sensitivity κ n) := by
  filter_upwards [hr,eventually_calibrated_tail_le hb hv op hs,eventually_gt_atTop (0:ℕ)] with n h
      hn hp
  have he := scale_energy_ne_top (cutoff_bounds hb hv hp).1 hb (w := s n) (fun i hi =>
    (hn i (effective_le_freq hi)).1)
  have hh := op.abs_sensitivity_le_sqrt_mul freq_ge hv n
  exact product_versions_ae_eq _ _ h (ae_energy_ne_top (by norm_num) le_rfl he hH hh)
    (energy_ne_top (by norm_num) le_rfl hg hh)

end NonparametricBayes.HeavyTailedSeries
