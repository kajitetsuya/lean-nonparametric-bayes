/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.OneObservation
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Support

/-! # A nested Gaussian regression design with one informative row
GV (2017), Theorem 11.23, p. 323. On the natural numbers take
design points 0,1,...,n and W(i) = Z if i=0, zero otherwise.
Write the first observation separately and group the rest.
The prior on the unknown standard deviation is uniform on [1,2].
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Real
open scoped ENNReal NNReal
namespace NonparametricBayes

def designScale : Measure ℝ := volume.restrict (Icc 1 2)

theorem isProbabilityMeasure_designScale : IsProbabilityMeasure designScale := by
  constructor
  norm_num [designScale,Real.volume_Icc]

attribute [local instance] isProbabilityMeasure_designScale

theorem ae_designScale_mem_Icc : ∀ᵐ s ∂designScale, s ∈ Icc 1 2 :=
  ae_restrict_mem measurableSet_Icc

theorem two_mem_support_designScale : (3/2:ℝ) ∈ designScale.support := by
  rw [Measure.mem_support_iff_forall]
  intro S hs
  rw [designScale]
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem hs (Ioo_mem_nhds (by norm_num : (1:ℝ) < 3/2) (by norm_num : (3:ℝ)/2 < 2)))
  have hu : ball ((3:ℝ)/2) r ⊆ S := he.trans inter_subset_left
  refine lt_of_lt_of_le ?_ (measure_mono (μ := volume.restrict (Icc 1 2)) hu)
  rw [Measure.restrict_apply measurableSet_ball,
    inter_eq_self_of_subset_left (he.trans (inter_subset_right.trans Ioo_subset_Icc_self))]
  exact measure_ball_pos _ _ hr

def signalDesign (z : ℝ) (i : ℕ) := if i = 0 then z else 0

theorem signalDesign_empirical_eq (n : ℕ) (z : ℝ) :
    √((∑ i ∈ Finset.range (n+1), (signalDesign z i)^2) / ((n:ℝ)+1)) =
      |z| / √((n:ℝ)+1) := by
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _))]
  · simp [signalDesign,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq_eq_abs]
  intro i _ hi
  simp [signalDesign,hi]

def singleNoise (n : ℕ) := normalProduct (fun _ : Fin n => 0) (fun _ => 1)

theorem isProbabilityMeasure_singleNoise (n : ℕ) : IsProbabilityMeasure (singleNoise n) := by
  unfold singleNoise
  infer_instance

attribute [local instance] isProbabilityMeasure_singleNoise

def designDraw (n : ℕ) (p : ℝ × ℝ) :=
  Prod.map (fun u : ℝ => p.2*u+p.1) (fun x : Fin n → ℝ => fun i => p.2*x i)

theorem measurable_designDraw (n : ℕ) : Measurable (Function.uncurry (designDraw n)) := by
  unfold Function.uncurry designDraw
  change Measurable (fun p : (ℝ × ℝ) × ℝ × (Fin n → ℝ) =>
    (p.1.2*p.2.1+p.1.1,fun i => p.1.2*p.2.2 i))
  fun_prop

/-- The experiment with one observation that carries the mean and `n` observations that carry only
the scale. -/
def singleExperiment (n : ℕ) : Kernel (ℝ × ℝ) (ℝ × (Fin n → ℝ)) where
  toFun p := ((gaussianReal 0 1).prod (singleNoise n)).map (designDraw n p)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have hm (p) : Measurable (designDraw n p) :=
      (measurable_designDraw n).comp measurable_prodMk_left
    simp_rw [Measure.map_apply (hm _) hA]
    exact measurable_measure_prodMk_left ((measurable_designDraw n) hA)

/-- The variance `s ^ 2`. -/
def fixedNoiseVariance (s : ℝ) : ℝ≥0 := ⟨s^2,sq_nonneg _⟩

theorem singleExperiment_eq (n : ℕ) (z s : ℝ) :
    singleExperiment n (z,s) = (gaussianReal z (fixedNoiseVariance s)).prod
      (normalProduct (fun _ : Fin n => 0) (fun _ => fixedNoiseVariance s)) := by
  let f := fun u : ℝ => s*u+z
  let g := fun _ : Fin n => fun u : ℝ => s*u
  have hf : (gaussianReal 0 1).map f = gaussianReal z (fixedNoiseVariance s) := by
    rw [show f = (· + z) ∘ (s * ·) from rfl,← Measure.map_map (by fun_prop) (by fun_prop),
      gaussianReal_map_const_mul,gaussianReal_map_add_const]
    simp [fixedNoiseVariance]
    rfl
  have hg (i : Fin n) : (gaussianReal 0 1).map (g i) = gaussianReal 0 (fixedNoiseVariance s) := by
    simp [g,gaussianReal_map_const_mul,fixedNoiseVariance]
    rfl
  change ((gaussianReal 0 1).prod (singleNoise n)).map
    (Prod.map f (fun x : Fin n → ℝ => fun i => g i (x i))) = _
  rw [← Measure.map_prod_map _ _ (show Measurable f by unfold f;fun_prop)
    (show Measurable (fun x : Fin n → ℝ => fun i => g i (x i)) by unfold g;fun_prop),hf]
  unfold singleNoise normalProduct
  rw [Measure.pi_map_pi (f := g) (fun i => (show Measurable (g i) by unfold g;fun_prop).aemeasurable)]
  simp_rw [hg]

theorem isMarkovKernel_singleExperiment (n : ℕ) : IsMarkovKernel (singleExperiment n) := by
  constructor
  rintro ⟨z,s⟩
  rw [singleExperiment_eq]
  infer_instance

attribute [local instance] isMarkovKernel_singleExperiment

/-- The prior on the mean and the scale: a standard normal mean and an independent uniform scale
on `[1, 2]`. -/
def designPrior := (gaussianReal 0 1).prod designScale

theorem isProbabilityMeasure_designPrior : IsProbabilityMeasure designPrior := by
  unfold designPrior
  infer_instance

attribute [local instance] isProbabilityMeasure_designPrior

/-- The sampling law with mean zero and scale `3/2`. -/
def designTruth (n : ℕ) := singleExperiment n (0,3/2)

theorem designObservation_exists (n : ℕ) :
    ∃ R : Kernel (ℝ × (Fin n → ℝ)) (ℝ × ℝ), ∃ _ : IsMarkovKernel R,
      IsPosterior designPrior (singleExperiment n) R :=
  ⟨posterior _ _,inferInstance,isPosterior_canonical⟩

theorem absolutelyContinuous_designTruth (n : ℕ) :
    designTruth n ≪ singleExperiment n ∘ₘ designPrior := by
  apply absolutelyContinuous_bind_of_mass
  have h : designPrior (univ ×ˢ Icc 1 2) = 1 := by
    rw [designPrior,Measure.prod_prod,measure_univ,one_mul,designScale,
      Measure.restrict_apply_self]
    norm_num [Real.volume_Icc]
  refine (zero_lt_one.trans_le (h.symm.trans_le (measure_mono ?_))).ne'
  rintro ⟨z,s⟩ ⟨_,hs⟩
  have hp : 0 < s := zero_lt_one.trans_le hs.1
  have hv : fixedNoiseVariance s ≠ 0 := NNReal.coe_ne_zero.mp (sq_pos_of_pos hp).ne'
  have hu : fixedNoiseVariance (3/2) ≠ 0 :=
    NNReal.coe_ne_zero.mp (sq_pos_of_pos (by norm_num : (0:ℝ) < 3/2)).ne'
  rw [mem_ofPred_eq,designTruth,singleExperiment_eq,singleExperiment_eq]
  exact (absolutelyContinuous_gaussianReal _ _ hu hv).prod
      (absolutelyContinuous_pi fun _ => absolutelyContinuous_gaussianReal _ _ hu hv)

end NonparametricBayes
