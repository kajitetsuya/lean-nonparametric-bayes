/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.AdaptiveInclusion
public import NonparametricBayes.Coverage.WindowLimit

/-! # Finite-sample uniform control over polished tails
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.6, PDF p. 12. The failure probability is bounded uniformly over measurable maximizing choices and truths. Both may change at each precision.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries (effective)
open WhiteNoise (standard)
open scoped Topology

/-- A measurable choice of smoothness that maximizes the objective over `[0, A]` for all regular
data. -/
def rule (k : Seq) (n A : ℝ) (f : Seq → ℝ) :=
  Measurable f ∧ ∀ y, regularData k n y → maximizes k n A y (f y)

theorem rules_exist {k : Seq} (hk : ∀ i, k i ≠ 0) {n A : ℝ} (hn : 0 < n) (ha : 0 ≤ A) :
    ∃ f, rule k n A f := by
  obtain ⟨f,h₁,_,h₂⟩ := selector_exists hk hn ha
  exact ⟨f,h₁,h₂⟩

/-- The probability under the truth `t` that the inflated credible ball does not contain `t`. -/
def misses (k t : Seq) (n u U : ℝ) (f : Seq → ℝ) :=
  experiment k (noise n) t (coverage k t n u U f)ᶜ

/-- The largest noncoverage probability at precision `n`, over polished-tail truths and measurable
maximizing rules. -/
def missRisk (k : Seq) (ρ L : ℝ) (M : ℕ) (n A u U : ℝ) :=
  ⨆ t : Seq, ⨆ _ : polished t ρ L M, ⨆ f : Seq → ℝ, ⨆ _ : rule k n A f, misses k t n u U f

variable {k : Seq} {p B n A ρ L U u : ℝ} {M K : ℕ}

theorem misses_eq (k t : Seq) (hn : 0 < n) (hu : u ∈ Ioo (0:ℝ) 1)
    (U : ℝ) {f : Seq → ℝ} (hf : Measurable f) :
    misses k t n u U f =
      standard ℕ {z | readings k t n z ∉ coverage k t n u U f} := by
  rw [misses,← (measurePreserving_readings k t hn).map_eq,
    Measure.map_apply (measurePreserving_readings k t hn).measurable
      (coverage_measurable _ _ _ _ hu hf).compl]
  rfl

theorem missRisk_le (h : mild k p B) (hn : 1 ≤ n) (hA : 0 ≤ A)
    (hr : 2 ≤ ρ) (hl : 0 ≤ L) (he : ready (effective A p n) ρ M)
    (hk : K ≤ halfBlock (effective A p n)) (hp : u ∈ Ioo (0:ℝ) 1)
    (hd : standard ℕ (balanced K)ᶜ < ENNReal.ofReal u)
    (hU : sufficient p B ρ L A ≤ U) :
    missRisk k ρ L M n A u U ≤
      2*errorProb B n p A (tolerance B)+standard ℕ (balanced K)ᶜ := by
  refine iSup_le fun t => iSup_le fun ht => iSup_le fun f => iSup_le fun hf => ?_
  rw [misses_eq k t (zero_lt_one.trans_le hn) hp U hf.1]
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    (add_le_add (measure_standard_le h hn hA ht.2.1)
      (le_refl (standard ℕ (balanced K)ᶜ))))
  intro z hz
  by_cases hu : z ∈ goodScore k t n p B A
  · exact Or.inr (fun hx => hz (adaptive_inclusion_mem_region h hn hr hl ht hu hx
      (hf.2 _ hu.1) he hk hp hd hU))
  exact Or.inl hu

end NonparametricBayes.AdaptiveCredibleBall
