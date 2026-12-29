/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.RegressionTree.PopulationDistance

/-! # An integrated witness for random design and unknown variance
Jeong and Ročková, arXiv:2008.06620v5, Theorem 4, PDF p. 35. The random conditional KL contributes
a second variance term. A bounded difference of the two signals
pays for this term using the population squared error.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RegressionTree

open Hellinger

/-- The scale cost plus the additional variance term from the bounded signal difference. -/
def populationCost (a b M : ℝ) := scaleCost a b + M^2/a^4

variable {X : Type*} [MeasurableSpace X] {G : Measure X} [IsProbabilityMeasure G]
    {s t a b M u : ℝ} {f g : X → ℝ}

theorem population_variation_le (hf : Measurable f) (hg : Measurable g)
    (hm : ∀ᵐ x ∂G, |f x-g x| ≤ M) (ha : 0 < a) (ht : a ≤ t) :
    (∫⁻ x, ENNReal.ofReal ((((f x-g x)^2-designError G f g)/(2*t^2))^2) ∂G) ≤
      ENNReal.ofReal (M^2/a^4*designError G f g) := by
  let d := designError G f g
  have hd : 0 ≤ d := integral_nonneg fun _ => sq_nonneg _
  have hi := bounded_integrable hf hg hm
  have he : d ≤ M^2 := by
    have h := integral_mono_ae hi (integrable_const (M^2)) (hm.mono fun x hx => by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2)
    simpa [d,designError] using h
  let k := M^2/(2*a^4)
  have ht' := ha.trans_le ht
  have hk : 0 ≤ k := by unfold k;positivity
  have hh : (∫ x, k*((f x-g x)^2+d) ∂G) = M^2/a^4*d := by
    rw [integral_const_mul,integral_add hi (integrable_const d),integral_const,probReal_univ,one_smul]
    unfold k d designError
    ring
  rw [← hh,ofReal_integral_eq_lintegral_ofReal
    (show Integrable (fun x => k*((f x-g x)^2+d)) G from (hi.add (integrable_const d)).const_mul k)
    (ae_of_all _ fun _ => by positivity)]
  refine lintegral_mono_ae ?_
  filter_upwards [hm] with x hx
  have hh' : (f x-g x)^2 ≤ M^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2
  change ENNReal.ofReal ((((f x-g x)^2-d)/(2*t^2))^2) ≤ _
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_pow,mul_pow,show (t^2)^2 = t^4 by ring]
  refine (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le ht 4) (by positivity))).trans ?_
  unfold k
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hh' (sq_nonneg (f x-g x)),
    mul_le_mul_of_nonneg_right he hd,mul_nonneg (sq_nonneg (f x-g x)) hd]

theorem inKLRegion_population_witness (hf : Measurable f) (hg : Measurable g)
    (hm : ∀ᵐ x ∂G, |f x-g x| ≤ M) (ha : 0 < a) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hu : 0 < u) (h : populationCost a b M * (designError G f g+(s-t)^2) < u) :
    InKLRegion (regressionLaw G hf (fixedNoiseVariance s))
      (regressionLaw G hg (fixedNoiseVariance t)) (ENNReal.ofReal u) (ENNReal.ofReal u) := by
  have hi := bounded_integrable hf hg hm
  have hv := designVariance_ne (ha.trans_le hs.1)
  have hw := designVariance_ne (ha.trans_le ht.1)
  obtain ⟨hk,he⟩ := finiteKL_regressionLaw_and_toReal_kl_eq_designError hf hg hv hw hi
  let d := designError G f g
  have hd : 0 ≤ d := integral_nonneg fun _ => sq_nonneg _
  have hh := normalScale_information (√d) 0 ha hs ht
  rw [sub_zero,sq_sqrt hd] at hh
  have hk' : 0 ≤ designVariance (fixedNoiseVariance s) (fixedNoiseVariance t) d := by
    unfold designVariance;positivity
  have h₀ : (fixedNoiseVariance t : ℝ) = t^2 := rfl
  have hx : scaleCost a b*(d+(s-t)^2) + M^2/a^4*d < u := by
    unfold populationCost at h
    change (scaleCost a b + M^2/a^4)*(d+(s-t)^2) < u at h
    linarith [show 0 ≤ M^2/a^4*(s-t)^2 by positivity]
  refine ⟨?_,hk,?_⟩
  · rw [← ENNReal.ofReal_toReal hk.ne,he,ENNReal.ofReal_lt_ofReal_iff hu]
    have hp := hh.1
    rw [normalKL,sub_zero,sq_sqrt hd] at hp
    exact hp.trans_lt ((le_add_of_nonneg_right (by positivity)).trans_lt hx)
  rw [regression_variance_eq hf hg hv hw hi hk,h₀]
  refine lt_of_le_of_lt (add_le_add le_rfl (population_variation_le hf hg hm ha ht.1)) ?_
  rw [← ENNReal.ofReal_add hk' (by positivity),ENNReal.ofReal_lt_ofReal_iff hu]
  have hp := hh.2
  rw [normalVariance,sub_zero,sq_sqrt hd] at hp
  exact lt_of_le_of_lt (add_le_add hp le_rfl) hx

end NonparametricBayes.RegressionTree
