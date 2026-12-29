/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.GammaTransform
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure

/-! # Aggregation of independent gamma components
GV (2017), Proposition G.3, p. 563. Zero shapes and empty groups are allowed. -/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes

variable {I : Type*} [Fintype I]

/-- A sum of independent unit-rate gamma variables has the sum of the
shape parameters, also for zero shapes and the empty product. -/
theorem map_sum_eq_gammaCell (a : I → ℝ≥0) :
    (Measure.pi fun i => gammaCell (a i)).map (fun x => ∑ i, x i) =
      gammaCell (∑ i, a i) := by
  let P := fun i => gammaCell (a i)
  let f := fun i (x : I → ℝ) => x i
  have hf : iIndepFun f (Measure.pi P) :=
    iIndepFun_pi (μ := P) (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  have hs : Measurable (∑ i, f i) := by
    unfold f; fun_prop
  suffices h : (Measure.pi P).map (∑ i, f i) = (gammaCell (∑ i, a i)).map id by
    simpa only [Measure.map_id, show (∑ i, f i) = (fun x => ∑ i, x i) by
      funext x; rw [Finset.sum_apply]] using h
  apply law_eq_of_mgf_near_zero hs.aemeasurable measurable_id.aemeasurable
  filter_upwards [gt_mem_nhds zero_lt_one] with t ht
  have he : mgf (∑ i, f i) (Measure.pi P) t = ((1-t) ^ (↑(∑ i, a i) : ℝ))⁻¹ := by
    rw [hf.mgf_sum (fun i => measurable_pi_apply i), NNReal.coe_sum,
      Real.rpow_sum_of_pos (sub_pos.mpr ht), ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← mgf_id_map (X := f i) (measurable_pi_apply i).aemeasurable]
    change mgf id ((Measure.pi P).map (Function.eval i)) t = _
    rw [(measurePreserving_eval P i).map_eq]
    exact mgf_gammaCell_eq (a i) ht
  rw [he, mgf_gammaCell_eq _ ht]
  exact ⟨rfl, (inv_pos.mpr (Real.rpow_pos_of_pos (sub_pos.mpr ht) _)).ne'⟩

end NonparametricBayes
