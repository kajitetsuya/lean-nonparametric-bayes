/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.RetainedNodes

/-! # A deterministic total-variation test on split probabilities
GV (2017), Theorem 7.16, pp. 175–176. A distance at least ε
forces a definite cost for the retained splits. The same retained
set works for every candidate law.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace NonparametricBayes

def splitCost (G : Set (List Bool)) (p t u : List Bool → ℝ) : ℝ≥0∞ :=
  ∑' n, ENNReal.ofReal (levelCharge G p (fun l => binaryGap (t l) (u l)) n)

theorem tv_split_criterion {P : Measure (ℕ → Bool)} [IsProbabilityMeasure P]
    (hp : P ≪ uniformPaths Bool) {ε : ℝ} (he : 0 < ε) :
    ∃ G : Set (List Bool),
      Summable (levelCharge G (binaryMass P) (fun l => (binaryTransition P l-1/2)^2)) ∧
      ∀ (Q : Measure (ℕ → Bool)) [IsProbabilityMeasure Q], Q ≪ uniformPaths Bool →
        ∀ u, BinaryFlow (binaryMass Q) u → ε ≤ tvDist P Q →
        ENNReal.ofReal (ε^2/64) ≤ splitCost G (binaryMass P) (binaryTransition P) u := by
  obtain ⟨G,hg,hs,S,hS,hg'⟩ := exists_retained_nodes hp
    (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε^2/64))
  refine ⟨G,hs,?_⟩
  intro Q hQ hq u hu hd
  by_contra! hx
  have hB : P.real (Sᶜ) < ε^2/64 := by
    have ht := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hS
    rwa [ENNReal.toReal_ofReal (by positivity)] at ht
  have htv : tvDist P Q ≤ ε/2 := by
    refine tvDist_le_of_level_bounds hp hq (by positivity) fun n => ?_
    let a := levelCharge G (binaryMass P) (fun l => binaryGap (binaryTransition P l) (u l))
    have hn (j : ℕ) : 0 ≤ a j := by
      refine Finset.sum_nonneg fun l _ => ?_
      by_cases hl : l ∈ G
      · rw [indicator_of_mem hl]
        have hx := ((binaryFlow_binaryMass P).2 l).2.1
        have hy := (hu.2 l).2.1
        exact mul_nonneg measureReal_nonneg (add_nonneg (splitGap_mem_Icc_zero hx.1 hy.1).1
          (splitGap_mem_Icc_zero (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2)).1)
      rw [indicator_of_notMem hl]
    have h1 : ENNReal.ofReal (∑ j ∈ Finset.range n, a j) < ENNReal.ofReal (ε^2/64) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hn j)]
      exact lt_of_le_of_lt (sum_le_tsum (Finset.range n)) hx
    have h2 := (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < ε^2/64)).mp h1
    have h3 := (sum_binaryLevel_le_measureReal_compl P hg' n).trans_lt hB
    have h4 := sq_levelVariation_le (binaryFlow_binaryMass P) hu hg n
    unfold a at h2
    nlinarith
  linarith

end NonparametricBayes
