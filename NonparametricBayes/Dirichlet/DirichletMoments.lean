/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.DirichletProcess
public import NonparametricBayes.Dirichlet.DirichletUpdate

/-! # Dirichlet first moments and second moments on a partition
GV (2017), Proposition 4.2, p. 60 and Appendix G, pp. 563–564.
We keep the moment formulas valid for null cells, without conditioning there.
-/
@[expose] public section
open MeasureTheory Set
open scoped NNReal ENNReal
namespace NonparametricBayes

variable {I : Type*} [Fintype I]

/-- Unnormalized second-moment identity. The coefficient on the right is
the incremented shape of the second cell. -/
theorem lintegral_dirichletLaw_eq_update [DecidableEq I] (a : I → ℝ≥0) (i j : I) :
    (∫⁻ p, ENNReal.ofReal (p i) * ENNReal.ofReal (p j) ∂dirichletLaw a) *
        ((∑ k, a k : ℝ≥0) : ℝ≥0∞) * (((∑ k, a k : ℝ≥0) : ℝ≥0∞) + 1) =
      ((Function.update a j (a j+1) i : ℝ≥0) : ℝ≥0∞) * a j := by
  by_cases hj : a j = 0
  · have h : ∀ᵐ x ∂(Measure.pi fun k => gammaCell (a k)), x j = 0 := by
      have he : ∀ᵐ t ∂gammaCell (a j), t = 0 := by simp [hj, gammaCell]
      exact (Measure.quasiMeasurePreserving_eval (fun k => gammaCell (a k)) j).ae he
    rw [dirichletLaw, lintegral_map (show Measurable
      (fun p : I → ℝ => ENNReal.ofReal (p i) * ENNReal.ofReal (p j)) by fun_prop)
      measurable_proportions, lintegral_eq_zero_of_ae_eq_zero]
    · simp [hj]
    filter_upwards [h] with x hx
    simp [proportions,hx]
  let b := Function.update a j (a j+1)
  have hs : ∑ k, b k = (∑ k, a k) + 1 := by
    rw [← Finset.sum_erase_add _ b (Finset.mem_univ j),
      ← Finset.sum_erase_add _ a (Finset.mem_univ j)]
    have he : ∑ k ∈ Finset.univ.erase j, b k = ∑ k ∈ Finset.univ.erase j, a k :=
      Finset.sum_congr rfl fun k hk => Function.update_of_ne (Finset.mem_erase.mp hk).1 _ _
    rw [he]
    simp [b, add_assoc]
  have hm := dirichlet_mean_mul_eq b i
  rw [hs, ENNReal.coe_add, ENNReal.coe_one] at hm
  rw [dirichlet_weighted_eq a j (pos_iff_ne_zero.mpr hj) (measurable_pi_apply i).ennreal_ofReal,
    mul_right_comm, hm]

variable {X : Type*} [MeasurableSpace X] {α : Measure X} [IsFiniteMeasure α]
    {D : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D]

/-- Expectation of the mass of an arbitrary measurable set under a Dirichlet
process. This conclusion needs only the law of its binary partition. -/
theorem IsDirichletProcess.mean_eq (h : IsDirichletProcess α D)
    {s : Set X} (hs : MeasurableSet s) :
    (∫⁻ p, (p : Measure X) s ∂D) = α s / α univ := by
  classical
  let f := fun x => if x ∈ s then true else false
  have hf : Measurable f := Measurable.ite hs measurable_const measurable_const
  have he : f ⁻¹' {true} = s := by ext; simp [f]
  have hh := dirichlet_mean_mul_eq (partitionShape f α) true
  rw [partitionShape_total_eq hf α, ← h.2 Bool f hf,
    lintegral_map (measurable_pi_apply true).ennreal_ofReal (measurable_partitionVector hf)] at hh
  simp only [partitionVector, partitionShape, he, ofReal_measureReal (measure_ne_top _ _),
    ENNReal.coe_toNNReal (measure_ne_top _ _)] at hh
  rw [← hh, ENNReal.mul_div_cancel_right h.1 (measure_ne_top _ _)]

end NonparametricBayes
