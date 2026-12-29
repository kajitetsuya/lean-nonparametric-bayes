/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.CodedMultiscale
public import NonparametricBayes.PolyaTree.MultiscaleShapes
public import NonparametricBayes.PolyaTree.CastilloDensity

/-! # Mean-centered multiscale convergence on the closed interval
Castillo (2017), Theorem 3, pp. 2080–2081, first conclusion.
The truth's Hölder exponent is independent of the exponent
controlling the prior. Both choices in (9), p. 2079, and faster
shape growth satisfy the geometric floor criterion.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped NNReal unitInterval
namespace NonparametricBayes

variable {a : ℕ → ℝ≥0} {d : ℝ}

theorem ShapeFloor.exists_map_lawCode_eq_binaryLawPrior (hs : ShapeFloor a d) (hd : d ∈ Ioo (0:ℝ) 1)
    :
    ∃ prior : ProbabilityMeasure (ProbabilityMeasure I),
      (prior : Measure _).map (lawCode dyadicCode) = binaryLawPrior a ∧
      ∃ R : ∀ n : ℕ, Kernel (Fin n → I) (ProbabilityMeasure I), ∃ _ : ∀ n, IsMarkovKernel (R n),
        ∀ n, IsPosterior (prior : Measure _) (sampleIID I n) (R n) := by
  obtain ⟨prior,h⟩ := exists_coded_prior_eq hs.positive (hs.summable hd)
    measurableEmbedding_dyadicCode map_dyadicCode_eq_uniformPaths
  choose R hi hr using fun n => exists_coded_posterior hs.positive (hs.summable hd)
    measurableEmbedding_dyadicCode map_dyadicCode_eq_uniformPaths h n
  exact ⟨prior,h,R,hi,hr⟩

theorem IsUnitDensity.regularPathTruth_map_dyadicCode {α c H : ℝ} (ha : 0 < α)
    {f : I → ℝ} (hf : IsUnitDensity volume f) (hc : 0 < c) (hl : ∀ x, c ≤ f x)
    (hh : 0 ≤ H) (ho : ∀ x y, |f y-f x| ≤ H*dist x y^α) :
    RegularPathTruth ((profileLaw volume f).map dyadicCode) α c (max (f 0+H) (H/c)) := by
  refine hf.regularPathTruth_map_profileLaw measurableEmbedding_dyadicCode.measurable
      map_dyadicCode_eq_uniformPaths hc ?_ ?_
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

theorem codedMultiscale_profileLaw {α c H : ℝ} (ha : 0 < α)
    {f : I → ℝ} (hf : IsUnitDensity volume f) (hc : 0 < c) (hl : ∀ x, c ≤ f x)
    (hh : 0 ≤ H) (ho : ∀ x y, |f y-f x| ≤ H*dist x y^α)
    (hs : ShapeFloor a d) (hd : d ∈ Ioo (0:ℝ) 1)
    {prior : Measure (ProbabilityMeasure I)} [IsProbabilityMeasure prior]
    (hp : prior.map (lawCode dyadicCode) = binaryLawPrior a)
    {R : ∀ n : ℕ, Kernel (Fin n → I) (ProbabilityMeasure I)} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior prior (sampleIID I n) (R n))
    {w : ℕ → ℝ} (hw : ∀ j, 0 < w j)
    (hg : Tendsto (fun j : ℕ => w j / √(j:ℝ)) atTop atTop) :
    CodedMultiscale (profileLaw volume f) dyadicCode R (fun l => w l.length) := by
  have := hf.isProbabilityMeasure_profileLaw
  have h := (hf.regularPathTruth_map_dyadicCode ha hc hl hh ho).processRegular_two_rpow hs
  exact coded_multiscale h (dyadic_decay_mem_Ioo ha) hd (lt_min hc zero_lt_one)
    ((div_nonneg hh hc.le).trans (le_max_right _ _))
    measurableEmbedding_dyadicCode.measurable measurableEmbedding_dyadicCode.comap_eq.symm hp hR
    (fun _ => hw _) (weightedNull_of_growth hw hg)

end NonparametricBayes
