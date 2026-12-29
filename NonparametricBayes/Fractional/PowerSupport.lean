/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.SequenceLikelihood
public import NonparametricBayes.Series.SlowVersions
public import NonparametricBayes.Fractional.VaryingLimit

/-! # Support for fixed and varying powers
Agapiou, Castillo, and Egels, arXiv:2606.20480v2, Theorems 1–3, PDF pp. 6–8. For varying powers the eventual
ratio bound alone gives finite total prior expected energy. Any
finite set of early scales may have arbitrary finite second moments.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.TemperedPosterior

open HeavyTailedSeries
attribute [local instance] isProbabilityMeasure_scaleLaw isProbabilityMeasure_productPrior
    isProbabilityMeasure_polynomialPrior

variable {b α L p : ℝ} {g : ℕ → ℝ} {H : Measure ℝ} [IsProbabilityMeasure H]

theorem Hyper.seriesPower_ne_top (hg : Hyper g b L) (hb : 0 < b) : seriesPower 2 g ≠ ∞ := by
  have ht := (summable_nat_rpow.mpr (by linarith : -(2*b)-1 < -1)).comp_injective
    (show Function.Injective (fun i : ℕ => i+1) from fun _ _ h => Nat.add_right_cancel h)
  have he : Summable fun i => freq i ^ (-(2*b)-1) := by simpa [freq,Function.comp_def] using ht
  refine ne_top_of_le_ne_top (he.mul_left (L^2)).tsum_ofReal_ne_top ?_
  refine tsum_le_tsum fun i => ENNReal.ofReal_le_ofReal ?_
  have hx := zero_lt_one.trans_le (freq_ge i)
  have hh := pow_le_pow_left₀ (abs_nonneg _) (hg i) 2
  rw [mul_pow,powerScale,← rpow_mul_natCast hx.le,
    show -(1/2+b)*((2:ℕ):ℝ) = -(2*b)-1 by push_cast;ring] at hh
  rw [rpow_two]
  exact hh

theorem polynomial_represents (ha : 0 < α) (hm : moment H 2 ≠ ∞)
    (hg : Hyper g b L) (hb : 0 < b) (n : ℕ) : Represents (polynomialPrior H α) n g :=
  represents_of_square (polynomial_support zero_lt_two le_rfl
    (by linarith : 1 < (1/2+α)*2) hm 0) (hg.seriesPower_ne_top hb) n

theorem exact_represents (ha : 0 < α) (hp : 0 < p)
    (hg : Hyper g b L) (hb : 0 < b) (n : ℕ) :
    let _ := isProbabilityMeasure_law hp
    Represents (polynomialPrior (law p) α) n g := by
  intro h
  exact polynomial_represents ha
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (moment_le_ofReal_rpow hp))
    hg hb n

theorem varying_support {p σ : ℕ → ℝ} (hb : 0 < b)
    (hp : ∀ i, 0 < p i) (hs : ∀ i, 0 < σ i)
    (he : ∀ᶠ i in atTop, IndexCondition b σ p i) :
    let _ := isProbabilityMeasure_varying σ hp
    ∀ᵐ f ∂Measure.infinitePi (varying σ p), seriesPower 2 f ≠ ∞ := by
  intro hM
  have hi : ∀ i, IsProbabilityMeasure (law (p i)) := fun i => isProbabilityMeasure_law (hp i)
  let V := fun i => (σ i)^2*(64:ℝ)^(1/p i)
  have hv : Summable V := by
    have ht := (summable_nat_rpow.mpr (by linarith : -(2*b)-1 < -1)).comp_injective
      (show Function.Injective (fun i : ℕ => i+1) from fun _ _ h => Nat.add_right_cancel h)
    refine ht.of_norm_bounded_eventually_nat ?_
    filter_upwards [he] with i h
    rw [Real.norm_of_nonneg (by unfold V;positivity)]
    simpa only [Function.comp_apply,Nat.cast_add,Nat.cast_one,freq] using
      scaled_variance_le (zero_lt_one.trans_le (freq_ge _)) (hs i) (hp i) h
  have hm : Measurable (seriesPower (I := ℕ) 2) := Measurable.tsum fun _ => by fun_prop
  refine (ae_lt_top hm ?_).mono fun _ h => h.ne
  unfold seriesPower
  simp_rw [rpow_two,sq_abs]
  rw [lintegral_tsum (f := fun i (f : ℕ → ℝ) => ENNReal.ofReal ((f i)^2))
    (fun i => (show Measurable (fun f : ℕ → ℝ => ENNReal.ofReal ((f i)^2)) by fun_prop).aemeasurable)]
  refine ne_top_of_le_ne_top hv.tsum_ofReal_ne_top (tsum_le_tsum fun i => ?_)
  refine ((measurePreserving_eval_infinitePi (varying σ p) i).lintegral_comp
    (f := fun z => ENNReal.ofReal (z^2)) (by fun_prop)).trans_le ?_
  unfold V
  rw [varying,scale_square_eq,ENNReal.ofReal_mul (sq_nonneg _)]
  exact mul_le_mul' le_rfl (moment_le_ofReal_rpow (hp i))

theorem varying_represents {p σ : ℕ → ℝ} (hb : 0 < b)
    (hp : ∀ i, 0 < p i) (hs : ∀ i, 0 < σ i)
    (he : ∀ᶠ i in atTop, IndexCondition b σ p i)
    (hg : Hyper g b L) (n : ℕ) :
    let _ := isProbabilityMeasure_varying σ hp
    Represents (varying σ p) n g := by
  intro hM
  exact represents_of_square (varying_support hb hp hs he) (hg.seriesPower_ne_top hb) n

end NonparametricBayes.TemperedPosterior
