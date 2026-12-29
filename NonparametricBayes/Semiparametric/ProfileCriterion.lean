/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.StableCharge

/-! # Characterization of calibration at some truth
GV (2017), Theorem 12.17(iv), p. 386. For two-sided coefficient comparisons the converse holds at zero. In particular nonnegative coefficient smoothness suffices for slow variance growth independently of a fixed-truth bias bound.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.WhiteNoise

open scoped Topology
variable {c : ℕ → ℝ} {q r D U : ℝ} {S : ℝ → ℝ}

theorem zero_admissible (c : ℕ → ℝ) (v : ℕ → ℝ≥0) (σ : ℝ) : admissible c v σ 0 := by
  have ht : definedAt c 0 := definedAt_defined_of_summable (by simp)
  refine ⟨ht,?_⟩
  rw [bias_eq]
  have h : Summable fun i => c i*drift (v i) ((0 : ℕ → ℝ) i) σ := by simp [drift]
  rw [(sumsTo_tsum h).ordered_eq]
  exact sumsTo_tsum h

theorem profile_criterion (hr : 0 < r) (hc : compatible c (powerPrior r))
    (hm : Measurable S) (hs : slowReal S) (hp : ∀ x, 0 < x → 0 < S x)
    (hd : 0 < D) (hu : 0 < U)
    (h : ∀ᶠ i in atTop, D*profile q S i ≤ |c i| ∧ |c i| ≤ U*profile q S i) :
    (0 ≤ q ↔ ∃ t, (∀ n : ℕ, 0 < n → admissible c (powerPrior r) (noise n) t) ∧
      Tendsto (fun n => gap c (powerPrior r) (noise n) t) atTop (𝓝 0)) ∧
    (0 ≤ q → stable (effective c (powerPrior r))) := by
  have hn : c ≠ 0 := by
    intro hz
    obtain ⟨i,hi⟩ := h.exists
    have hh := (mul_pos hd (profile_positive hp q i)).trans_le hi.1
    simp [hz] at hh
  have hz (hq : 0 ≤ q) :=
    tendsto_calibration_at_zero hr (show 0 < 32*U^2/D^2 by positivity)
      (compressed_of_profile hm hs hp hq hd hu h) hc hn
  refine ⟨⟨fun hq => ⟨0,fun _ _ => zero_admissible _ _ _,hz hq⟩,?_⟩,
    fun hq => stable_variance (power_pos r) hc hn (hz hq)⟩
  rintro ⟨t,_,ht⟩
  refine (necessary_smoothness (q := q) hr hc hm hs hp hd ?_ ht).1
  filter_upwards [h] with i hi
  rw [mul_assoc]
  exact hi.1

end NonparametricBayes.WhiteNoise
