/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.CdfComparison

/-! # A conditional CDF limit with posterior-mean centering
Castillo (2017), Theorem 2, p. 2079, first conclusion. The
test formulation uses outer sampling probabilities and a
continuous-path limit realized through the explicit bridge.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped unitInterval NNReal Topology
namespace NonparametricBayes

/-- The posterior law of the cdf, centered at the posterior mean and scaled, converges to the
bridge of `P` in outer probability. -/
def CdfMeanLimit (P : Measure I) (R : ∀ n : ℕ, Kernel (Fin n → I) IntervalLaw) :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n => sampleLaw P n
    {x | cdfSeparated P n (R n x) ε}) atTop (𝓝 0)

theorem cdf_mean_limit {P : Measure I} [IsProbabilityMeasure P] {a : ℕ → ℝ≥0}
    {b d c C : ℝ} (h : ProcessRegular (P.map dyadicCode) a b d c C)
    (hb : b ∈ Ioo (0:ℝ) 1) (hd : d ∈ Ioo (0:ℝ) 1) (hc : 0 < c) (hC : 0 ≤ C)
    {π : Measure IntervalLaw} [IsProbabilityMeasure π] (hp : π.map toPaths = binaryLawPrior a)
    {R : ∀ n : ℕ, Kernel (Fin n → I) IntervalLaw} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior π (sampleIID I n) (R n)) :
    CdfMeanLimit P R := by
  have ht := coded_multiscale h hb hd hc hC measurableEmbedding_dyadicCode.measurable
    measurableEmbedding_dyadicCode.comap_eq.symm hp hR primitiveWeight_pos
      weightedNull_primitiveWeight
  intro ε he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (ht _ (div_pos he primitiveConstant_pos)) (.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  apply measure_mono_ae
  filter_upwards [cdfSupported_ae h hb hd hc hC hp (hR n) hn] with y hy hs
  exact hy.fieldSeparated_map_dyadicCode hs

theorem cdfMeanLimit_profileLaw {α c H : ℝ} (ha : 0 < α)
    {f : I → ℝ} (hf : IsUnitDensity volume f) (hc : 0 < c) (hl : ∀ x, c ≤ f x)
    (hh : 0 ≤ H) (ho : ∀ x y, |f y-f x| ≤ H*dist x y^α)
    {a : ℕ → ℝ≥0} {d : ℝ} (hs : ShapeFloor a d) (hd : d ∈ Ioo (0:ℝ) 1)
    {π : Measure IntervalLaw} [IsProbabilityMeasure π] (hp : π.map toPaths = binaryLawPrior a)
    {R : ∀ n : ℕ, Kernel (Fin n → I) IntervalLaw} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior π (sampleIID I n) (R n)) :
    CdfMeanLimit (profileLaw volume f) R := by
  have := hf.isProbabilityMeasure_profileLaw
  exact cdf_mean_limit
      ((hf.regularPathTruth_map_dyadicCode ha hc hl hh ho).processRegular_two_rpow hs)
    (dyadic_decay_mem_Ioo ha) hd (lt_min hc zero_lt_one)
    ((div_nonneg hh hc.le).trans (le_max_right _ _)) hp hR

end NonparametricBayes
