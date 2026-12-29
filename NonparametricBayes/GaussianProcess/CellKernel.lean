/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.CellUpdate
public import NonparametricBayes.GaussianProcess.DiagonalBlock
public import NonparametricBayes.Series.GaussianConjugacy

/-! # Kernels for noisy responses and a working Gaussian update
Rosa, arXiv:2512.20503v1, Theorem 1. The sampling variances need not match the working
variance. The posterior is a specific version for every finite
input, established by the likelihood identity in cell_update_eq.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RidgeRegression

open UnseenBasis

theorem reading_measurable (f : ℕ → ℝ) : Measurable (reading f) := by
  have hc (j : ℕ) : MeasurableSet (cell j) := measurableSet_Ioc
  intro s _
  have he : reading f ⁻¹' s = (⋃ j : ℕ, ⋃ _ : f j ∈ s, cell j) ∪
      ((⋃ j, cell j)ᶜ ∩ {x : ℝ | (0:ℝ) ∈ s}) := by
    ext x
    by_cases h : ∃ j, x ∈ cell j
    · obtain ⟨j,hj⟩ := h
      rw [mem_preimage,reading_eq hj]
      refine ⟨fun hu => Or.inl (mem_iUnion₂.mpr ⟨j,hu,hj⟩),?_⟩
      rintro (hx|hx)
      · obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
        rwa [← reading_eq hj f,reading_eq hx f]
      exact (hx.1 (mem_iUnion.mpr ⟨j,hj⟩)).elim
    simp [reading,show ∀ j, x ∉ cell j from fun j hx => h ⟨j,hx⟩]
  rw [he]
  exact (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hc j).union
    ((MeasurableSet.iUnion hc).compl.inter (by by_cases h : (0:ℝ) ∈ s <;> simp [h]))

variable {n : ℕ}

theorem count_measurable (j : ℕ) : Measurable (hits (n := n) (cell j)) :=
  Finset.measurable_fun_sum _ fun i _ =>
    (measurable_const.indicator (show MeasurableSet (cell j) from measurableSet_Ioc)).comp
      (measurable_pi_apply i)

theorem total_measurable (j : ℕ) : Measurable (fun z : Data n => total z.1 z.2 j) :=
  Finset.measurable_fun_sum _ fun i _ =>
    ((measurable_const.indicator (show MeasurableSet (cell j) from measurableSet_Ioc)).comp
      ((measurable_pi_apply i).comp measurable_fst)).mul
        ((measurable_pi_apply i).comp measurable_snd)

def grouped (n : ℕ) (V : ℝ) : Kernel (Data n) Values :=
  independentKernel (X := fun _ : ℕ => ℝ) fun j =>
    normalKernel (f := fun z : Data n => posteriorMean V (scale j)
        (hits (cell j) z.1) (total z.1 z.2 j))
      (v := fun z : Data n => posteriorVariance V (scale j) (hits (cell j) z.1))
      (by have hm := total_measurable (n := n) j
          have := count_measurable (n := n) j
          unfold posteriorMean
          fun_prop)
      (by have := count_measurable (n := n) j
          unfold posteriorVariance
          fun_prop)

theorem isMarkovKernel_grouped (n V) : IsMarkovKernel (grouped n V) := by
  unfold grouped;infer_instance

theorem grouped_update {V : ℝ} (hv : 0 < V) (x y : Draw n) :
    grouped n V (x,y) =
      weightedUpdate (law scale) (fun f => ENNReal.ofReal (exp (logWeight V x y f))) (law scale) :=
  (cell_update_eq hv x y).symm

def noises (n : ℕ) (r : ℕ → ℝ) : Kernel (Draw n) (Draw n) :=
  finiteExperiment (X := fun _ : Fin n => ℝ) fun i =>
    normalKernel (f := fun _ : Draw n => 0)
      (v := fun x : Draw n => (reading r (x i)).toNNReal) measurable_const
      (((reading_measurable r).comp (measurable_pi_apply i)).real_toNNReal)

theorem isMarkovKernel_noises (n r) : IsMarkovKernel (noises n r) := by
  unfold noises;infer_instance

attribute [local instance] isMarkovKernel_grouped isMarkovKernel_noises

def mixture (n : ℕ) (V : ℝ) (r : ℕ → ℝ) :=
  grouped n V ∘ₖ (Kernel.id ×ₖ noises n r)

theorem isMarkovKernel_mixture (n V r) : IsMarkovKernel (mixture n V r) := by
  unfold mixture;infer_instance

end NonparametricBayes.RidgeRegression
