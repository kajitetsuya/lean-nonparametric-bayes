/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.MomentExt
public import NonparametricBayes.Dirichlet.DirichletUpdate
public import NonparametricBayes.Dirichlet.BetaShift

/-! # Marginals of a normalized gamma vector
GV (2017), Appendix G, pp. 563–564. Ordinary moment identification gives
equality with Mathlib's beta measure, with a separate shape for the entire
complement. Any subset of the other cells may have zero shape.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace NonparametricBayes
variable {I : Type*} [Fintype I]

theorem lintegral_dirichletLaw_eq_lintegral_betaMeasure (a : I → ℝ≥0) (i : I) (hi : 0 < a i)
    {b : ℝ≥0} (hb : 0 < b) (ht : ∑ j, a j = a i + b) (n : ℕ) :
    (∫⁻ p, ENNReal.ofReal (p i) ^ n ∂dirichletLaw a) =
      ∫⁻ x, ENNReal.ofReal x ^ n ∂betaMeasure (a i) b := by
  classical
  induction n generalizing a with
  | zero =>
    have hp := isProbabilityMeasureBeta (show 0 < (a i : ℝ) by exact_mod_cast hi)
      (show 0 < (b : ℝ) by exact_mod_cast hb)
    simp
  | succ n ih =>
    let d := Function.update a i (a i + 1)
    have he : d i = a i + 1 := Function.update_self _ _ _
    have hd : 0 < d i := by rw [he]; positivity
    have hs : ∑ j, d j = d i + b := by
      have hu : ∑ j ∈ Finset.univ.erase i, d j = ∑ j ∈ Finset.univ.erase i, a j :=
        Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
      rw [← Finset.sum_erase_add _ a (Finset.mem_univ i), add_comm (a i)] at ht
      rw [← Finset.sum_erase_add _ d (Finset.mem_univ i), hu, add_right_cancel ht, add_comm]
    have hm := dirichlet_weighted_eq a i hi (h := fun p => ENNReal.ofReal (p i) ^ n) (by fun_prop)
    have hu := ih d hd hs
    rw [he] at hu
    rw [ht, hu] at hm
    simp only [pow_succ]
    have hz : ((a i + b : ℝ≥0) : ℝ≥0∞) ≠ 0 := by positivity
    have hh := congrArg (fun t : ℝ≥0∞ => t / ((a i+b : ℝ≥0) : ℝ≥0∞))
      (hm.trans (lintegral_betaMeasure_eq hi hb n).symm)
    simpa only [ENNReal.mul_div_cancel_right hz ENNReal.coe_ne_top, pow_succ] using hh

/-- A positive cell and positive complementary mass are sufficient for
the ordinary two-parameter beta density formula. -/
theorem map_dirichletLaw_eq_betaMeasure (a : I → ℝ≥0) (i : I) (hi : 0 < a i)
    {b : ℝ≥0} (hb : 0 < b) (ht : ∑ j, a j = a i + b) :
    (dirichletLaw a).map (fun p => p i) = betaMeasure (a i) b := by
  have hp := isProbabilityMeasureBeta (show 0 < (a i : ℝ) by exact_mod_cast hi)
    (show 0 < (b : ℝ) by exact_mod_cast hb)
  have hs : ∀ᵐ p ∂dirichletLaw a, p i ∈ Icc 0 1 := by
    filter_upwards [dirichletLaw_onFace (show ∃ j, 0 < a j from ⟨i,hi⟩)] with p h
    exact ⟨(h.2 i).1, (Finset.single_le_sum (f := p) (fun j _ => (h.2 j).1)
      (Finset.mem_univ i)).trans_eq h.1⟩
  exact (law_eq_of_unit_moments (measurable_pi_apply i) measurable_id hs
    (betaMeasure_support (a i) b)
      (lintegral_dirichletLaw_eq_lintegral_betaMeasure a i hi hb ht)).trans Measure.map_id

end NonparametricBayes
