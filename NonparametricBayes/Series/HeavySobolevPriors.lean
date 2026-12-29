/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.HeavySobolev

/-! # The four Sobolev prior choices and the direct observation case
Agapiou and Castillo, arXiv:2308.04916v3, Theorems 1–2, PDF pp. 7–9. Both scale families and both
truncation choices apply to every identified diagonal problem.
The paper states truncation explicitly only in Theorem 1.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

open scoped Topology
attribute [local instance] isMarkovKernel_reverseLaw isProbabilityMeasure_scaleLaw
    isProbabilityMeasure_productPrior isMarkovKernel_dataLaw isMarkovKernel_productUpdate

def unitOperator : ℕ → ℝ := fun _ => 1

theorem direct_diagonal : Diagonal freq unitOperator 0 1 1 := by
  simp [Diagonal,unitOperator]

/-- The four scale choices: oversmoothed or polynomial scales, each with or without truncation at
frequency `n`. -/
def variants {I : Type*} (k : I → ℝ) (c α : ℝ) : Set (ℕ → I → ℝ) :=
  {fun _ i => overScale c (k i),fun _ i => powerScale α (k i),
    truncate k (fun _ i => overScale c (k i)),truncate k (fun _ i => powerScale α (k i))}

theorem fits_variants_fit {I : Type*} {k : I → ℝ} (hk : ∀ i, 1 ≤ k i)
    {c α β : ℝ} (hc : 0 < c) (hb : 0 ≤ β) (ha : β ≤ α)
    {s : ℕ → I → ℝ} (hs : s ∈ variants k c α) : Fits k s β := by
  have h₁ := over_fits hk hc β
  have h₂ := power_fits hk hb ha
  simp only [variants,mem_insert_iff,mem_singleton_iff] at hs
  rcases hs with rfl|rfl|rfl|rfl
  · exact h₁
  · exact h₂
  · exact h₁.truncate
  exact h₂.truncate

theorem adaptive_contraction {β ν α c C D p : ℝ} {κ g : ℕ → ℝ} {H : Measure ℝ} [IsProbabilityMeasure H]
    (hb : 0 < β) (hv : 0 ≤ ν) (op : Diagonal freq κ ν c C)
    {h : ℝ → ℝ} (hh : H = volume.withDensity (fun x => ENNReal.ofReal (h x)))
    (hd : 0 ≤ D) (hp : 1 ≤ p) (hsy : ∀ x, h |x| = h x)
    (hl : ∀ x, 0 ≤ x → 0 < h x ∧ log (1/h x) ≤ logPrice D p x)
    (hH : moment H 2 ≠ ∞)
    (hg : Summable fun i => frequencyWeight β i*(g i)^2)
    {s : ℕ → ℕ → ℝ} (ha : β ≤ α) (hs : s ∈ variants freq 1 α)
    (R : ℕ → Kernel (ℕ → ℝ) (ℕ → ℝ)) [∀ n, IsMarkovKernel (R n)]
    (hr : ∀ᶠ n in atTop, IsPosterior (Measure.infinitePi (productPrior H (s n)))
      (dataLaw (sensitivity κ n)) (R n)) :
    Tendsto (fun n => ∫⁻ y, R n y {f | ENNReal.ofReal (radius β ν p n) < sequenceDistance g f}
      ∂dataLaw (sensitivity κ n) g) atTop (𝓝 0) := by
  have he (i) : 0 ≤ frequencyWeight β i * (g i)^2 := by unfold frequencyWeight;positivity
  exact tendsto_lintegral_dataLaw hb hv op (intervalFloor_log_density hh hd (by linarith) hsy hl) hd
      hp hH
    (fits_variants_fit freq_ge zero_lt_one hb.le ha hs) (tsum_nonneg he)
    (ENNReal.ofReal_tsum_of_nonneg he hg).symm.le R hr

theorem reverseLaw_eq (M : Measure ℝ) [IsProbabilityMeasure M] (y : ℝ) :
    reverseLaw M 0 y = M := by
  have he : likelihood 0 y = 1 := by funext f; simp [likelihood,score]
  rw [reverseLaw,updateKernel_apply,he,weightedUpdate]
  simp

theorem map_eval_eq {I : Type*} (M : I → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)]
    {t : I → ℝ} (i : I) (ht : t i = 0) (y : I → ℝ) :
    (productUpdate M t y).map (Function.eval i) = M i := by
  have he := (measurePreserving_eval_infinitePi (fun j => reverseLaw (M j) (t j) (y j)) i).map_eq
  exact he.trans (by rw [ht,reverseLaw_eq])

end NonparametricBayes.HeavyTailedSeries
