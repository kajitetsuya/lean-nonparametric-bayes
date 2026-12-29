/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.TubeDensity

/-! # From the averaged split law to posterior density loss
Castillo (2017), Theorem 1, p. 2078. The risk integrates
posterior probabilities under the true sampling distribution.
Every law-level posterior version satisfies the same bound.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes

def pathSupBall (P : Measure (ℕ → Bool)) (δ : ℝ) : Set (ProbabilityMeasure (ℕ → Bool)) :=
  {q | DensityClose (uniformPaths Bool) P (q : Measure (ℕ → Bool)) δ}

theorem measurableSet_pathSupBall (P : Measure (ℕ → Bool)) (δ : ℝ) :
    MeasurableSet (pathSupBall P δ) :=
  measurableSet_densityClose (uniformPaths Bool) P
    (kernelOfRandomMeasure (id : ProbabilityMeasure (ℕ → Bool) → _) measurable_id) δ

variable {P : Measure (ℕ → Bool)} [IsProbabilityMeasure P] {a : ℕ → ℝ≥0}
    {b c C H : ℝ} {m n : ℕ}

theorem absolutelyContinuous_averagedTree (ha : ∀ j, 0 < a j) (hs : Summable (fun j => (a j:ℝ)⁻¹))
    (hp : P ≪ uniformPaths Bool) (n : ℕ) :
    averagedTree P a n ≪ symmetricTreePrior Bool a := by
  refine Measure.AbsolutelyContinuous.mk fun S hS he => ?_
  rw [averagedTree,Measure.bind_apply hS (updatedTree _ n).aemeasurable]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [ae_absolutelyContinuous_updatedTree ha hs hp n] with y hy
  exact hy he

theorem bind_sampleLaw_eq_map_treeLawMap (ha : ∀ j, 0 < a j) (hs : Summable (fun j => (a j:ℝ)⁻¹))
    (hp : P ≪ uniformPaths Bool)
    {R : Kernel (TreeData n) (ProbabilityMeasure (ℕ → Bool))} [IsMarkovKernel R]
    (hR : IsPosterior (binaryLawPrior a) (sampleIID (ℕ → Bool) n) R) :
    R ∘ₘ sampleLaw P n = (averagedTree P a n).map (treeLawMap Bool) := by
  have hi := probabilityLaw_countablyGenerated (ℕ → Bool)
  have he :=
      hR.ae_eq (treeLawPosterior_isPosterior ha n)
        (absolutelyContinuous_treeLaw_predictive_domination ha hs hp n)
  refine (Measure.bind_congr_right he).trans ?_
  ext S hS
  rw [Measure.bind_apply hS (treeLawPosterior a n).aemeasurable,
    Measure.map_apply measurable_treeLawMap hS,averagedTree,
    Measure.bind_apply (measurable_treeLawMap hS) (updatedTree _ n).aemeasurable]
  exact lintegral_congr fun y => Kernel.map_apply' _ measurable_treeLawMap _ hS

theorem RegularTree.mean_tail_le (h : RegularTree P a b c C)
    (hb : 0 < b) (hu : b < 1) (hc : 0 < c) (hC : 0 ≤ C)
    (ha : ∀ j, 0 < a j) (hs : Summable (fun j => (a j:ℝ)⁻¹)) (hp : P ≪ uniformPaths Bool)
    (hm : (m+1:ℝ)*2^m ≤ n*(b^m)^2) (hH : 0 < H) (ht : H*b^m ≤ 1)
    (hd : 2*exp (-(c*H^2/256)) ≤ 1/2)
    {R : Kernel (TreeData n) (ProbabilityMeasure (ℕ → Bool))} [IsMarkovKernel R]
    (hR : IsPosterior (binaryLawPrior a) (sampleIID (ℕ → Bool) n) R)
    {δ : ℝ} (he : depthConstant b C (2*H+C^2/c)*b^m ≤ δ) :
    (∫⁻ y, R y (pathSupBall P δ)ᶜ ∂sampleLaw P n) ≤ ENNReal.ofReal (16*exp (-(c*H^2/256))) := by
  have hm' := (measurableSet_pathSupBall P δ).compl
  rw [← Measure.bind_apply hm' R.aemeasurable]
  change (R ∘ₘ sampleLaw P n) (pathSupBall P δ)ᶜ ≤ _
  rw [bind_sampleLaw_eq_map_treeLawMap ha hs hp hR,Measure.map_apply measurable_treeLawMap hm']
  refine (measure_mono_ae ?_).trans (h.measure_averagedTree_le hb hu.le hc hC ha hm hH ht hd)
  filter_upwards [(absolutelyContinuous_averagedTree ha hs hp n).ae_le
    ((ae_absolutelyContinuous_symmetricTree Bool ha hs).and (ae_binaryFlow_tree ha))] with u hu'
  intro hf hg
  have hx := h.densityClose_uniformPaths hb hu hC (by positivity : 0 ≤ 2*H+C^2/c) hp hu'.1 hu'.2 hg
  exact hf (hx.mono fun _ hx' => hx'.trans he)

end NonparametricBayes
