/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.CodedExistence
public import NonparametricBayes.PolyaTree.DyadicUniform

/-! # The uniform density rate for Pólya trees on [0,1]
Castillo (2017), Theorem 1, p. 2078. The canonical dyadic tree
prior can be realized on interval laws. Every sequence of
posterior versions gives the expected mass limit, using the
essential supremum relative to Lebesgue measure.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Real Set
open scoped unitInterval NNReal ENNReal
namespace NonparametricBayes

theorem castillo_interval_exists {α : ℝ} (ha : 0 < α) :
    ∃ prior : ProbabilityMeasure (ProbabilityMeasure I),
      (prior : Measure _).map (lawCode dyadicCode) = binaryLawPrior (castilloShape α) ∧
      ∃ R : ∀ n : ℕ, Kernel (Fin n → I) (ProbabilityMeasure I), ∃ _ : ∀ n, IsMarkovKernel (R n),
        ∀ n, IsPosterior (prior : Measure _) (sampleIID I n) (R n) := by
  obtain ⟨prior,h⟩ := exists_coded_prior_eq (castilloShape_pos α) (summable_castilloShape ha)
    measurableEmbedding_dyadicCode map_dyadicCode_eq_uniformPaths
  choose R hi hr using fun n => exists_coded_posterior (castilloShape_pos α) (summable_castilloShape ha)
    measurableEmbedding_dyadicCode map_dyadicCode_eq_uniformPaths h n
  exact ⟨prior,h,R,hi,hr⟩

theorem densityPosteriorRate_castillo_interval {α c H : ℝ} (ha : 0 < α)
    {f : I → ℝ} (hf : IsUnitDensity volume f) (hc : 0 < c) (hl : ∀ x, c ≤ f x)
    (hh : 0 ≤ H) (ho : ∀ x y, |f y-f x| ≤ H*dist x y^α)
    {prior : Measure (ProbabilityMeasure I)} [IsProbabilityMeasure prior]
    (hp : prior.map (lawCode dyadicCode) = binaryLawPrior (castilloShape α))
    {R : ∀ n : ℕ, Kernel (Fin n → I) (ProbabilityMeasure I)} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior prior (sampleIID I n) (R n)) :
    DensityPosteriorRate volume (profileLaw volume f) R (holderSupRate α) := by
  have h₀ : 0 < f 0 := hc.trans_le (hl _)
  refine densityPosteriorRate_profileLaw (C := f 0+H) (H := H) ha hc (by positivity)
    measurableEmbedding_dyadicCode.measurable measurableEmbedding_dyadicCode.comap_eq.symm
      map_dyadicCode_eq_uniformPaths
    hp hf ?_ ?_ hR
  · intro x
    have hd : dist (0:I) x ≤ 1 := by
      rw [Subtype.dist_eq,Real.dist_eq]
      change |(0:ℝ)-x.val| ≤ 1
      rw [zero_sub,abs_neg,abs_of_nonneg x.property.1]
      exact x.property.2
    have ht := (ho 0 x).trans (mul_le_of_le_one_right hh
      (rpow_le_one (by positivity) hd ha.le))
    exact ⟨hl x,by linarith [(abs_le.mp ht).2]⟩
  intro l x hx y hy
  refine (ho x y).trans (mul_le_mul_of_nonneg_left
    ((rpow_le_rpow dist_nonneg (dyadic_distance_le hx hy) ha.le).trans_eq ?_) hh)
  rw [one_div,inv_rpow (by positivity),← rpow_natCast_mul zero_le_two,
    mul_comm (l.length:ℝ),rpow_mul_natCast zero_le_two,rpow_neg zero_le_two,inv_pow]

end NonparametricBayes
