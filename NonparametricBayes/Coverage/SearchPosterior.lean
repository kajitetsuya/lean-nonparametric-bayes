/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SearchAtom

/-! # The selected posterior is concentrated on the revealing interval
Rousseau and Szabó, arXiv:1609.05067v4, Theorem 2, PDF p. 14. The bound holds for every posterior version and every atom in the truth support. The model index is put back into the parameter before taking a credible radius.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

attribute [local instance] openUniform_probability
variable {S : Finset ℕ} {n a : ℝ} {y : ℕ}

theorem token_positive (hn : 1 ≤ n) (hy : y ∈ S) (ha : a ∈ Ioc (0:ℝ) 1) :
    ENNReal.ofReal a ≤ ∫⁻ x, searchRow S hn a y x {y} ∂openUniform :=
  (token_part hn hy ha.2).symm.trans_le (setLIntegral_le_lintegral _ _)

theorem token_remainder (hn : 1 ≤ n) (h : 0 ∉ S) (hy : y ∈ S) (a : ℝ) :
    (∫⁻ x in (Ioo (1-a) 1)ᶜ, searchRow S hn a y x {y} ∂openUniform) ≤
      (S.card:ℝ≥0∞)⁻¹ := by
  refine le_trans ?_ ((setLIntegral_le_lintegral (Ioo (1-a) 1)ᶜ
    (fun _ : ℝ => (S.card:ℝ≥0∞)⁻¹) (μ := openUniform)).trans_eq (by simp))
  refine setLIntegral_mono' measurableSet_Ioo.compl fun x hx => ?_
  have hh : (y,x) ∉ reveal S a := fun hz => hx hz.2
  change score S hn a y y x ≤ _
  rw [score_ordinary hn h hy hh]
  exact mul_le_of_le_one_left zero_le (ordinary_le (zero_le_one.trans hn) _ _)

def tagged (j : ℕ) (Q : Measure ℝ) : Measure Point := Q.map (Prod.mk j)

theorem tagged_probability (j : ℕ) (Q : Measure ℝ) [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (tagged j Q) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_const.prodMk measurable_id).aemeasurable).mpr inferInstance
attribute [instance] tagged_probability

theorem tagged_tail (hn : 1 ≤ n) (h : 0 ∉ S) (hy : y ∈ S)
    (ha : a ∈ Ioc (0:ℝ) 1) [IsMarkovKernel (searchRow S hn a y)]
    {Q : Kernel ℕ ℝ} [IsMarkovKernel Q] (hq : IsPosterior openUniform (searchRow S hn a y) Q) :
    tagged y (Q y) (reveal S a)ᶜ ≤ (S.card:ℝ≥0∞)⁻¹ / ENNReal.ofReal a := by
  have ht := token_positive hn hy ha
  have hh : Prod.mk y ⁻¹' (reveal S a)ᶜ = (Ioo (1-a) 1)ᶜ := by
    ext x
    simp [reveal,hy]
  rw [tagged,Measure.map_apply measurable_prodMk_left
    (reveal_measurable S a).compl,hh,
    hq.apply_atom ((ENNReal.ofReal_pos.mpr ha.1).trans_le ht).ne' measurableSet_Ioo.compl]
  exact (ENNReal.div_le_div_right (token_remainder hn h hy a) _).trans
    (ENNReal.div_le_div_left ht _)

end NonparametricBayes.SieveCoverage
