/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.SpeciesSampling.DistinctAverages

/-! # Averages of integrable functions over the different observations
Used for GV (2017), Lemma 14.39, p. 471, and Franssen and van der Vaart (2022), Theorem 1. The limit of the sum over the different observations, divided by the sample size, is extended from bounded functions to integrable functions.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace NonparametricBayes.DistinctAverages

variable {S : Type*} [MeasurableSpace S]

omit [MeasurableSpace S] in
theorem distinctSum_abs_le (f : S → ℝ) (x : ℕ → S) (n : ℕ) : abs (distinctSum f x n) ≤ ∑ i ∈ Finset.range n, abs (f (x i)) :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_image_le_of_nonneg fun s _ => abs_nonneg (f s))

/-- A function with its large values replaced by zero. -/
def cutoff (f : S → ℝ) (k : ℕ) : S → ℝ := {s | abs (f s) ≤ k}.indicator f

omit [MeasurableSpace S] in
theorem abs_cutoff_le (f : S → ℝ) (k : ℕ) (s : S) : abs (cutoff f k s) ≤ k := by
  unfold cutoff
  by_cases h : abs (f s) ≤ k
  · rwa [indicator_of_mem (s := {s | abs (f s) ≤ k}) h]
  · rw [indicator_of_notMem (s := {s | abs (f s) ≤ k}) h,abs_zero]
    exact Nat.cast_nonneg k

theorem measurable_cutoff {f : S → ℝ} (hf : Measurable f) (k : ℕ) : Measurable (cutoff f k) := hf.indicator (measurableSet_le hf.norm measurable_const)

omit [MeasurableSpace S] in
theorem cutoff_gap_le (f : S → ℝ) (k : ℕ) (s : S) : abs (f s-cutoff f k s) ≤ abs (f s) := by
  unfold cutoff
  by_cases h : abs (f s) ≤ k
  · rw [indicator_of_mem (s := {s | abs (f s) ≤ k}) h,sub_self,abs_zero]
    exact abs_nonneg _
  · rw [indicator_of_notMem (s := {s | abs (f s) ≤ k}) h,sub_zero]

theorem tendsto_integral_abs_sub_cutoff {P : Measure S} {f : S → ℝ} (hf : Measurable f)
    (hi : Integrable f P) : Tendsto (fun k => ∫ s, abs (f s-cutoff f k s) ∂P) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := P) (F := fun k s => abs (f s-cutoff f k s)) (f := fun _ => 0) (fun s => abs (f s)) (fun k => ((hf.sub (measurable_cutoff hf k)).norm).aestronglyMeasurable) hi.abs
    (fun k => ae_of_all _ fun s => by rw [Real.norm_eq_abs,abs_abs]; exact cutoff_gap_le f k s) (ae_of_all _ fun s => ?_)
  · simpa using h
  · obtain ⟨N,hN⟩ := exists_nat_ge (abs (f s))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    have h₁ : abs (f s) ≤ k := hN.trans (by exact_mod_cast hk)
    unfold cutoff
    rw [indicator_of_mem (s := {s | abs (f s) ≤ k}) h₁,sub_self,abs_zero]

variable [MeasurableSingletonClass S]

/-- The sum of an integrable function over the different observations, divided by the sample size, converges almost surely to the integral over the part without atoms. -/
theorem tendsto_distinctSum_integrable [StandardBorelSpace S] (P : Measure S)
    [IsProbabilityMeasure P] {f : S → ℝ} (hf : Measurable f) (hi : Integrable f P) :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => P), Tendsto (fun n : ℕ => distinctSum f x n/n) atTop (𝓝 (∫ s, f s ∂diffusePart P)) := by
  have hc (k : ℕ) := measurable_cutoff hf k
  have hg (k : ℕ) : Integrable (fun s => abs (f s-cutoff f k s)) P := hi.abs.mono' ((hf.sub (hc k)).norm).aestronglyMeasurable
    (ae_of_all _ fun s => by rw [Real.norm_eq_abs,abs_abs]; exact cutoff_gap_le f k s)
  have h₁ := ae_all_iff.mpr fun k => tendsto_distinctSum_limit P (hc k) (abs_cutoff_le f k)
  have h₂ := ae_all_iff.mpr fun k => ae_tendsto_average P (hf.sub (hc k)).norm (hg k)
  filter_upwards [h₁,h₂] with x h₃ h₄
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k,hk⟩ :=
      ((tendsto_integral_abs_sub_cutoff hf hi).eventually
        (gt_mem_nhds (show 0 < ε/3 by positivity))).exists
  have h₅ : abs (∫ s, cutoff f k s ∂diffusePart P-∫ s, f s ∂diffusePart P) ≤ ∫ s, abs (f s-cutoff f k s) ∂P := by
    have h₆ : Integrable (cutoff f k) P :=
        Integrable.of_bound (hc k).aestronglyMeasurable k (ae_of_all _ (abs_cutoff_le f k))
    have h₇ : Integrable f (diffusePart P) := hi.restrict
    have h₈ : Integrable (cutoff f k) (diffusePart P) := h₆.restrict
    rw [abs_sub_comm,← integral_sub h₇ h₈]
    refine abs_integral_le_integral_abs.trans ?_
    exact setIntegral_le_integral (hg k) (ae_of_all _ fun s => abs_nonneg _)
  have h₆ : ∀ᶠ n : ℕ in atTop, (∑ i ∈ Finset.range n, abs (f (x i)-cutoff f k (x i)))/n < ε/3 := (h₄ k).eventually (gt_mem_nhds hk)
  filter_upwards [h₆,Metric.tendsto_nhds.mp (h₃ k) (ε/3) (by positivity)] with n h₇ h₈
  rw [Real.dist_eq] at h₈ ⊢
  have h₉ : abs (distinctSum f x n/n-distinctSum (cutoff f k) x n/n) ≤ (∑ i ∈ Finset.range n, abs (f (x i)-cutoff f k (x i)))/n := by
    rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    have h₀ : distinctSum f x n-distinctSum (cutoff f k) x n = distinctSum (fun s => f s-cutoff f k s) x n := (Finset.sum_sub_distrib _ _).symm
    rw [h₀]
    exact distinctSum_abs_le _ x n
  have ha := abs_sub_le (distinctSum f x n/n) (distinctSum (cutoff f k) x n/n) (∫ s, f s ∂diffusePart P)
  have hb := abs_sub_le (distinctSum (cutoff f k) x n/n) (∫ s, cutoff f k s ∂diffusePart P) (∫ s, f s ∂diffusePart P)
  linarith

end NonparametricBayes.DistinctAverages
