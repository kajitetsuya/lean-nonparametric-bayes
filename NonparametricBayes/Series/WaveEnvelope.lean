/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.WaveUniform

/-! # A measurable envelope for uniform function error
Agapiou and Castillo, arXiv:2308.04916v3, Theorem 3 and (B.3), PDF pp. 10 and 29. The evaluation set
can be uncountable and has no prescribed topology. The envelope
controls the absolute sum of level errors at every point.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

variable {X : Type*} {ψ : Wave → X → ℝ} {f g : Wave → ℝ}
    {C β M r : ℝ}

def waveEnvelope (ψ : Wave → X → ℝ) (g : Wave → ℝ) (r : ℝ) :=
  {f : Wave → ℝ | ∃ z m, r < ∑ l ∈ Finset.range m, |row ψ (f-g) z l|}

theorem envelope_open (ψ : Wave → X → ℝ) (g : Wave → ℝ) (r : ℝ) :
    IsOpen (waveEnvelope ψ g r) := by
  simp only [waveEnvelope,ofPred_exists]
  exact isOpen_iUnion fun z => isOpen_iUnion fun m =>
    isOpen_lt continuous_const (by unfold row;fun_prop)

theorem summable_row_and_abs_synthesize_le (hg : ∀ z, Summable (row ψ g z))
    (hf : f ∉ waveEnvelope ψ g r) (z : X) :
    Summable (row ψ f z) ∧ |synthesize ψ f z-synthesize ψ g z| ≤ r := by
  have he (m) : (∑ l ∈ Finset.range m, |row ψ (f-g) z l|) ≤ r :=
    le_of_not_gt (fun h => hf ⟨z,m,h⟩)
  have hs : Summable (fun l => ‖row ψ (f-g) z l‖) := by
    simp only [Real.norm_eq_abs]
    exact summable_of_sum_range_le (fun _ => abs_nonneg _) he
  have hh : Summable (row ψ f z) := by
    refine ((Summable.of_norm hs).add (hg z)).congr fun l => ?_
    simp [row_sub]
  refine ⟨hh,?_⟩
  rw [synthesize,synthesize,← hh.tsum_sub (hg z)]
  simp_rw [← row_sub]
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  simp only [Real.norm_eq_abs]
  exact Real.tsum_le_of_sum_range_le (fun _ => abs_nonneg _) he

theorem notMem_waveEnvelope (hψ : Localized ψ C) (hg : RegularWave g β M)
    {n : ℕ} (hn : 0 < n) (hl : 1 ≤ log n) {p : ℝ} (hp : 1 ≤ p)
    (hb : 0 < β) (hm : M ≤ (log n)^3) (hu : waveSlack β C ≤ log n)
    (hf : f ∈ waveRegion g β p n) :
    f ∉ waveEnvelope ψ g (radius β 0 (p+1) n) := by
  rintro ⟨z,m,h⟩
  have hx := (effective_bounds hb (le_refl 0)
    (by exact_mod_cast show 1 ≤ n from hn : 1 ≤ (n:ℝ))).1
  have hL : 0 < log n := by linarith
  obtain ⟨hh,he⟩ := summable_row_and_tsum_abs_row_le_sqrt hψ hx (by positivity : 0 < √(n:ℝ))
    (by unfold headRadius;positivity : 0 ≤ headRadius p (log n)) hb hl hm hg hf z
  have hs : Summable (row ψ (f-g) z) := by
    exact (hh.sub (hψ.summable_row hb hg z)).congr fun l => (row_sub _ _ _ _ _).symm
  refine (not_le_of_gt h) ((hs.abs.sum_le_tsum _ (fun i _ => abs_nonneg _)).trans (he.trans ?_))
  rw [radius,show p+1+2 = p+3 by ring]
  exact headRadius_le_log (by positivity : 0 < (n:ℝ)) hl hp hb hψ.1 hu

end NonparametricBayes.HeavyTailedSeries
