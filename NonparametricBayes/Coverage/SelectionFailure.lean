/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.CountableReverse

/-! # Zero probability of coverage and small diameter for the selected posterior
Rousseau and Szabó, arXiv:1609.05067v4, Theorem 2, both conclusions, PDF p. 14. On each sufficiently late row both success probabilities vanish. Each uses its own loss. The estimator and all posterior versions may vary with the row.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

attribute [local instance] openUniform_probability

theorem unsupported {S : Finset ℕ} {A : Set ℕ} (h : ∀ y ∈ S, y ∉ A) :
    tokenPrior S A = 0 := by
  apply (uniformOn_eq_zero_iff S.finite_toSet).mpr
  exact Set.eq_empty_of_forall_notMem fun y hy => h y hy.1 hy.2

theorem selection_failure {p L : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hL : 0 ≤ L) (C : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ (hn : 1 ≤ (m:ℝ)) [∀ i, IsMarkovKernel (searchRow (tokens m) hn (leak m) i)]
      (k : ℕ → ℕ),
      (∀ y ∈ tokens m, best (fun _ => openUniform) (score (tokens m) hn (leak m))
        (candidates m) y (k y)) →
      ∀ (Q : ℕ → Kernel ℕ ℝ) [∀ i, IsMarkovKernel (Q i)],
      (∀ i, IsPosterior openUniform (searchRow (tokens m) hn (leak m) i) (Q i)) →
      searchRow (tokens m) hn (leak m) 0 0
        {y | origin ∈ region (tagged (k y) (Q (k y) y)) (separation (zone m) m 0)
          (center m) p (L*√(log m))} = 0 ∧
      searchRow (tokens m) hn (leak m) 0 0
        {y | narrow (region (tagged (k y) (Q (k y) y)) (separation (zone m) m (1/2))
          (center m) p 1) (separation (zone m) m (1/2)) (C*oracleScale m)} = 0 := by
  have hn' : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [search_failure hp hL,hn'.eventually (fixed_pair_cost C),
    eventually_gt_atTop 0] with m hf ht hm
  intro hn _ k hk Q _ hQ
  rw [search_truth (tokens_positive hm)]
  constructor
  · exact unsupported fun y hy => (hf hn y (k y) hy (hk y hy) _ (hQ _)).2.1
  apply unsupported
  intro y hy hh
  obtain ⟨_,_,h₀,h₁,he⟩ := hf hn y (k y) hy (hk y hy) _ (hQ _)
  exact ht.not_ge (he.symm.trans_le (hh origin h₀ (0,1/4) h₁))

theorem selection_exists {m : ℕ} (hm : 1 < m) (hn : 1 ≤ (m:ℝ)) :
    (∀ y ∈ tokens m, best (fun _ => openUniform) (score (tokens m) hn (leak m))
      (candidates m) y y) ∧
    ∃ _ : (∀ i, IsMarkovKernel (searchRow (tokens m) hn (leak m) i)),
    ∃ Q : ℕ → Kernel ℕ ℝ, ∃ _ : (∀ i, IsMarkovKernel (Q i)),
      ∀ i, IsPosterior openUniform (searchRow (tokens m) hn (leak m) i) (Q i) := by
  have ht : 0 < m := by omega
  refine ⟨fun y hy => (token_best hn (tokens_positive ht) hy (leak_valid ht).2
    (tokens_subset m hy) (leak_beats hm) y).mpr rfl,?_⟩
  let (i : ℕ) := row_markov (tokens_nonempty ht) hn (leak m) i
  choose Q hQ hq using fun i => counting_reverse openUniform (searchRow (tokens m) hn (leak m) i)
  exact ⟨inferInstance,Q,hQ,hq⟩

end NonparametricBayes.SieveCoverage
