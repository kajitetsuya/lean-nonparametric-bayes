/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.LayerComparison

/-! # Prior mass for heterogeneous independent components
Finocchio and Schmidt-Hieber, arXiv:2105.07410v3, Step 1, pp. 7–8. Work on a single graph at a time. The
component spaces, Gaussian laws, and approximation scales may vary.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.DeepGaussianProcess

open Metric

theorem le_rectangle {I : Type*} [Fintype I] {E : I → Type*} [∀ i, MeasurableSpace (E i)]
    {μ : ∀ i, Measure (E i)} [∀ i, SigmaFinite (μ i)]
    {S : ∀ i, Set (E i)} {v : I → ℝ}
    (h : ∀ i, ENNReal.ofReal (exp (-v i)) ≤ μ i (S i)) :
    ENNReal.ofReal (exp (-(∑ i, v i))) ≤ Measure.pi μ (Set.pi univ S) := by
  rw [← Finset.sum_neg_distrib,exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le),
    Measure.pi_pi]
  exact Finset.prod_le_prod (fun i _ => h i)

theorem exists_eq_cond_layerSet_and_ofReal_le {I : Type*} [Fintype I] {E : I → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    [∀ i, SecondCountableTopology (E i)] [∀ i, CompleteSpace (E i)]
    {μ : ∀ i, Measure (E i)} [∀ i, IsGaussian (μ i)]
    {H : ∀ i, Set (E i)} {r v : I → ℝ} {f : ∀ i, E i}
    (hc : ∀ i, (∫ x, x ∂μ i) = 0)
    (hf : ∀ i, ‖f i‖ ≤ 1) (hr : ∀ i, 0 ≤ r i) (hu : ∀ i, 2*r i ≤ 1)
    (hh : ∀ i, inward (r i) (f i) ∈ H i)
    (ha : ∀ i, Concentrates (μ i) (inward (r i) (f i)) (r i) (v i)) :
    ∃ ν : ∀ i, Measure (E i), ∃ _ : ∀ i, IsProbabilityMeasure (ν i),
      (∀ i, ν i = ProbabilityTheory.cond (μ i) (layerSet (H i) (r i))) ∧
      ENNReal.ofReal (exp (-(∑ i, v i))) ≤
        Measure.pi ν (Set.pi univ (fun i => closedBall (f i) (4*r i))) := by
  have h (i) := measure_layerSet_pos_and_ofReal_exp_neg_le (hc i) (hf i) (hr i) (hu i) (hh i) (ha i)
  let ν := fun i => ProbabilityTheory.cond (μ i) (layerSet (H i) (r i))
  have hp : ∀ i, IsProbabilityMeasure (ν i) :=
    fun i => cond_isProbabilityMeasure (h i).1.ne'
  exact ⟨ν,hp,fun _ => rfl,le_rectangle (μ := ν) (v := v) (fun i => (h i).2)⟩

theorem ofReal_le_measure_compProd {I X : Type*} [MeasurableSpace I] [MeasurableSpace X]
    {γ : Measure I} [IsProbabilityMeasure γ] {κ : Kernel I X} [IsMarkovKernel κ]
    {W : Set (I × X)} {B : Set I} {u v : ℝ} (hw : MeasurableSet W)
    (hb : MeasurableSet B) (hm : ENNReal.ofReal (exp (-u)) ≤ γ B)
    (hk : ∀ i ∈ B, ENNReal.ofReal (exp (-v)) ≤ κ i (Prod.mk i ⁻¹' W)) :
    ENNReal.ofReal (exp (-(u+v))) ≤ (γ ⊗ₘ κ) W := by
  rw [Measure.compProd_apply hw,neg_add,add_comm,exp_add,ENNReal.ofReal_mul (exp_pos _).le]
  refine (mul_le_mul' le_rfl hm).trans ?_
  rw [← setLIntegral_const]
  refine le_trans ?_ (setLIntegral_le_lintegral B _)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hb] with i hi
  exact hk i hi

end NonparametricBayes.DeepGaussianProcess
