/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SegmentSieve
public import NonparametricBayes.Coverage.SieveCrossing

/-! # The oracle and the eventual ordinary labels
Rousseau and Szabó, arXiv:1609.05067v4, Equations (3), (6), (7), and (9), PDF pp. 4–7. The tagged zero lies in every model, so the infimum is attained without a closure assumption. Positive labels correspond to successor indices.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

variable {E : Set Point} {n b M : ℝ} {j : ℕ}

def segmentBias (E : Set Point) (n b : ℝ) (j : ℕ) :=
  ⨅ x : Icc (0:ℝ) 1, separation E n b origin (j,x.val)^2

theorem segmentBias_eq_zero (h : ∀ j, ((j,0) : Point) ∉ E) (n b : ℝ) (j : ℕ) :
    segmentBias E n b j = 0 := by
  unfold segmentBias
  let x : Icc (0:ℝ) 1 := ⟨0,le_rfl,zero_le_one⟩
  refine le_antisymm ((ciInf_le ⟨0,by rintro _ ⟨y,rfl⟩;exact sq_nonneg _⟩ x).trans ?_)
    (le_ciInf fun _ => sq_nonneg _)
  simp [separation,origin,project,x,h]

theorem zero_crossing (h : ∀ j, ((j,0) : Point) ∉ E) (hn : 1 ≤ n) (b : ℝ)
    (R k₀ : ℕ) (τ : ℝ) :
    crossing (fun k => segmentBias E n b (k-1)) (log n/n) 1 ∧
    geometric (fun k => segmentBias E n b (k-1)) R k₀ 1 τ := by
  simp only [crossing,geometric,segmentBias_eq_zero h,Nat.cast_one,one_mul,mul_zero]
  exact ⟨⟨by decide,div_nonneg (log_nonneg hn) (zero_le_one.trans hn),by intros;omega⟩,
    fun _ _ _ => le_rfl⟩

theorem add_le_iff_add_one_le_sq (hn : 1 < n) :
    (↑(j+1):ℝ)*(log n/n) ≤ M^2*(log n/n) ↔ (↑(j+1):ℝ) ≤ M^2 :=
  mul_le_mul_iff_left₀ (div_pos (log_pos hn) (zero_lt_one.trans hn))

theorem eventually_lt_firstOmitted (M : ℝ) :
    ∀ᶠ n : ℝ in atTop, ∀ j : ℕ, (↑(j+1):ℝ) ≤ M^2 → j < firstOmitted n := by
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop (M^2))] with n hn
  intro i hi
  have hh : (i:ℝ) < (firstOmitted n:ℝ) := by
    push_cast at hi
    linarith [log_lt_firstOmitted n,sq_nonneg M]
  exact_mod_cast hh

theorem eventually_notMem_tokens (M : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ j : ℕ, (↑(j+1):ℝ) ≤ M^2 → j ∉ tokens m := by
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (M^2))] with m hm hn
  intro i hi ht
  have hu : i+1 ≤ m := by exact_mod_cast hi.trans hn
  have hh : m ≤ m^6 := by simpa using pow_le_pow_right₀ hm (by decide : 1 ≤ 6)
  have := (Finset.mem_Ico.mp ht).1
  omega

end NonparametricBayes.SieveCoverage
