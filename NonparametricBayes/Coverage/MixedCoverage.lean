/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.MixedLeakage
public import NonparametricBayes.Coverage.SearchCoverage

/-! # A hierarchical posterior small-ball criterion
Rousseau and Szabó, arXiv:1609.05067v4, Theorem 1, PDF pp. 11–12. Good-label local bounds and a single posterior-weighted residual budget suffice for coverage. Overlap of the models is allowed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

variable {X : Type*} [MeasurableSpace X] {ρ : ℕ → Measure X}
    [∀ i, IsProbabilityMeasure (ρ i)] {w : ℕ → ℝ≥0∞} {f : X → ℝ≥0∞}
    {S : ℕ → Set X} {G : Set ℕ} {d : X → X → ℝ} {x c : X} {L s p : ℝ}

def remainderSet (G : Set ℕ) (S : ℕ → Set X) (i : ℕ) :=
  if i ∈ G then (S i)ᶜ else univ

theorem hierarchical_coverage
    (h : (∫⁻ z, f z ∂mix w ρ) ∈ Ioo (0:ℝ≥0∞) ∞)
    (he : ∀ i, (∫⁻ z, f z ∂ρ i) < ∞) (F : Measure X) [IsProbabilityMeasure F]
    (hm : Measurable (fun z => d z c)) (hp : p ∈ Ioo (0:ℝ) 1)
    (hl : 0 ≤ L) (hx : d x c ≤ L*s)
    (ht : ∑' i, modelWeights ρ w f i * weightedUpdate (ρ i) f (ρ i) (remainderSet G S i)
      < ENNReal.ofReal (p/2))
    (hb : ∀ i ∈ G, weightedUpdate (ρ i) f (ρ i) (inside d c s (S i)) ≤ ENNReal.ofReal (p/2)) :
    x ∈ region (weightedUpdate (mix w ρ) f F) d c p L := by
  refine sufficient_coverage hm hp hl hx ?_
  have ht' : ∑' i, modelWeights ρ w f i *
      (if i ∈ G then weightedUpdate (ρ i) f (ρ i) (S i)ᶜ else 1) < ENNReal.ofReal (p/2) := by
    refine lt_of_eq_of_lt (tsum_congr fun i => ?_) ht
    by_cases hi : i ∈ G <;> simp [hi,remainderSet]
  have hu := measure_mix_le (Q := fun i => weightedUpdate (ρ i) f (ρ i)) (S := S)
    (modelWeights_sum h) (measurableSet_le hm (measurable_const (a := s))) hb
  rw [← weightedUpdate_eq_mix h he F] at hu
  have hq := (half_pos hp.1).le
  have hf := ENNReal.add_lt_add_left (show ENNReal.ofReal (p/2) ≠ ⊤ from ENNReal.ofReal_ne_top) ht'
  rw [← ENNReal.ofReal_add hq hq,add_halves] at hf
  exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp (hu.trans_lt hf)

end NonparametricBayes.SieveCoverage
