/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.TreeRateCut
public import NonparametricBayes.PolyaTree.TreeCutoff

/-! # Uniform posterior density rates on the binary path space
Castillo (2017), Theorem 1, p. 2078. The assumptions are stated
using true cell probabilities and split deviations. This form
does not depend on an ordering of the cells in the continuum.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped NNReal ENNReal Topology
namespace NonparametricBayes

theorem RegularTree.supPosteriorRate_holderSupRate {P : Measure (ℕ → Bool)} [IsProbabilityMeasure P]
    {a : ℕ → ℝ≥0} {α c C : ℝ} (h : RegularTree P a (2^(-α)) c C)
    (hα : 0 < α) (hc : 0 < c) (hC : 0 ≤ C)
    (ha : ∀ j, 0 < a j) (hs : Summable (fun j => (a j:ℝ)⁻¹)) (hp : P ≪ uniformPaths Bool)
    {R : ∀ n : ℕ, Kernel (TreeData n) (ProbabilityMeasure (ℕ → Bool))}
    [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior (binaryLawPrior a) (sampleIID (ℕ → Bool) n) (R n)) :
    SupPosteriorRate P R (holderSupRate α) := by
  obtain ⟨A,hA,hcut⟩ := exists_holderSupRate_cut hα
  have hu : (2:ℝ)^(-α) < 1 := by
    rw [rpow_neg zero_le_two]
    exact inv_lt_one_of_one_lt₀ (one_lt_rpow one_lt_two hα)
  exact h.supPosteriorRate_rate_of_cut (by positivity) hu hc hC ha hs hp hR hA
      (tendsto_holderSupRate hα) hcut

end NonparametricBayes
