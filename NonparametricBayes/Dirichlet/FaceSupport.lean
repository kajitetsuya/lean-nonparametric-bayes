/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.DirichletProcess
public import NonparametricBayes.Dirichlet.PrefixSupport

/-! # Neighborhood support of normalized gamma vectors
An ingredient for GV (2017), Theorem 4.15, pp. 73–74.
The target can be on the boundary of the supported face.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
namespace NonparametricBayes

theorem gammaCell_positive_nhds {a : ℝ≥0} {x : ℝ} (hx : 0 ≤ x)
    (ha : a = 0 → x = 0) {U : Set ℝ} (hU : U ∈ 𝓝 x) : 0 < gammaCell a U := by
  obtain ⟨V,hVU,hV,hxV⟩ := mem_nhds_iff.mp hU
  apply lt_of_lt_of_le _ (measure_mono hVU)
  by_cases hz : a = 0
  · rw [gammaCell, ite_eq_left hz, Measure.dirac_apply_of_mem (show (0 : ℝ) ∈ V from ha hz ▸ hxV)]
    exact zero_lt_one
  have hp : 0 < (a : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hz)
  rw [gammaCell, ite_eq_right hz, gammaMeasure, withDensity_apply _ hV.measurableSet,
    setLIntegral_pos_iff (show Measurable (gammaPDF a 1) from (measurable_gammaPDFReal _ _).ennreal_ofReal)]
  have hn : (Ioi 0 ∩ V).Nonempty := by
    have he : x ∈ closure (Ioi (0 : ℝ)) := by rw [closure_Ioi]; exact hx
    rw [inter_comm]
    exact (mem_closure_iff.mp he) V hV hxV
  refine lt_of_lt_of_le ((isOpen_Ioi.inter hV).measure_pos volume hn) (measure_mono ?_)
  intro t ht
  exact ⟨(ENNReal.ofReal_pos.mpr (gammaPDFReal_pos hp zero_lt_one ht.1)).ne', ht.2⟩

variable {I : Type*} [Fintype I]

theorem dirichletLaw_positive_nhds {a : I → ℝ≥0} {x : I → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1) (ha : ∀ i, a i = 0 → x i = 0)
    {U : Set (I → ℝ)} (hU : U ∈ 𝓝 x) : 0 < dirichletLaw a U := by
  obtain ⟨V,hVU,hV,hxV⟩ := mem_nhds_iff.mp hU
  apply lt_of_lt_of_le _ (measure_mono hVU)
  rw [dirichletLaw, Measure.map_apply measurable_proportions hV.measurableSet]
  have hc : ContinuousAt proportions x := by
    apply continuousAt_pi.mpr
    intro i
    exact (continuous_apply i).continuousAt.div
      (continuous_finsetSum _ fun j _ => continuous_apply j).continuousAt (by simp [hs])
  have he : proportions x = x := by ext i; simp [proportions,hs]
  have hp : proportions ⁻¹' V ∈ 𝓝 x := hc.preimage_mem_nhds (by rw [he]; exact hV.mem_nhds hxV)
  let P := fun i => gammaCell (a i)
  have hi : iIndepFun (fun i (y : I → ℝ) => y i) (Measure.pi P) :=
    iIndepFun_pi (μ := P) (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  refine positive_product_of_independent hi (fun i W hW => ?_) hp
  obtain ⟨A,hAW,hA,hxA⟩ := mem_nhds_iff.mp hW
  apply lt_of_lt_of_le _ (measure_mono (preimage_mono hAW))
  rw [← Measure.map_apply (measurable_pi_apply i) hA.measurableSet, (measurePreserving_eval P i).map_eq]
  exact gammaCell_positive_nhds (hx i) (ha i) (hA.mem_nhds hxA)

end NonparametricBayes
