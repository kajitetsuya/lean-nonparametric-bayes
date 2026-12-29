/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.WaveSupport

/-! # Wavelet synthesis from a row-sum inequality
Agapiou and Castillo, arXiv:2308.04916v3, Theorem 3 and (B.3), PDF pp. 10 and 29. The underlying
point set is arbitrary. A bounded number of active locations and
the usual square-root amplitude imply the required condition.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

variable {X : Type*}

def row (ψ : Wave → X → ℝ) (f : Wave → ℝ) (x : X) (l : ℕ) :=
  ∑ k : Fin (2^l), f ⟨l,k⟩*ψ ⟨l,k⟩ x

def synthesize (ψ : Wave → X → ℝ) (f : Wave → ℝ) (x : X) :=
  ∑' l, row ψ f x l

/-- At every point, the absolute wavelets of level `l` add up to at most `C * √(2 ^ l)`. -/
def Localized (ψ : Wave → X → ℝ) (C : ℝ) :=
  0 ≤ C ∧ ∀ l x, (∑ k : Fin (2^l), |ψ ⟨l,k⟩ x|) ≤ C*√(dyad l)

variable {ψ : Wave → X → ℝ} {C : ℝ}

theorem localized_of_overlap {m : ℕ} (hc : 0 ≤ C)
    (ha : ∀ i x, |ψ i x| ≤ C*√(waveFreq i))
    (hs : ∀ l x, ((Finset.univ : Finset (Fin (2^l))).filter (fun k => ψ ⟨l,k⟩ x ≠ 0)).card ≤ m) :
    Localized ψ (m*C) := by
  refine ⟨by positivity,fun l x => ?_⟩
  let F := Finset.univ.filter (fun k : Fin (2^l) => ψ ⟨l,k⟩ x ≠ 0)
  have he : (∑ k : Fin (2^l), |ψ ⟨l,k⟩ x|) = ∑ k ∈ F, |ψ ⟨l,k⟩ x| := by
    refine (Finset.sum_subset (Finset.subset_univ F) ?_).symm
    intro k hk h
    exact abs_eq_zero.mpr (by by_contra hn;exact h (Finset.mem_filter.mpr ⟨hk,hn⟩))
  rw [he]
  refine (Finset.sum_le_sum (s := F) (g := fun _ => C*√(dyad l)) fun k _ =>
    ha ⟨l,k⟩ x).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hs l x)) (by positivity)

theorem Localized.abs_row_le_sqrt_dyad (h : Localized ψ C) {f : Wave → ℝ} {M : ℝ} (hm : 0 ≤ M)
    (l : ℕ) (hf : ∀ k, |f ⟨l,k⟩| ≤ M) (x : X) :
    |row ψ f x l| ≤ M * (C*√(dyad l)) := by
  unfold row
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (h.2 l x) hm))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => by
    rw [abs_mul];exact mul_le_mul_of_nonneg_right (hf k) (abs_nonneg _)

theorem dyad_summable {d : ℝ} (hd : 0 < d) : Summable fun l => (dyad l)^(-d) := by
  have hs := ENNReal.summable_toReal (dyadPrice_ne_top hd)
  have he (l) : 0 ≤ (dyad l)^(-d) := rpow_nonneg (zero_le_one.trans (dyad_ge _)) _
  simpa only [ENNReal.toReal_ofReal (he _)] using hs

theorem Localized.summable_row (h : Localized ψ C) {g : Wave → ℝ} {β M : ℝ}
    (hb : 0 < β) (hg : RegularWave g β M) (x : X) : Summable (row ψ g x) := by
  refine ((dyad_summable hb).mul_left (M*C)).of_norm_bounded fun l => ?_
  have hp : 0 < dyad l := zero_lt_one.trans_le (dyad_ge _)
  rw [Real.norm_eq_abs]
  refine (h.abs_row_le_sqrt_dyad (mul_nonneg hg.1 (by positivity : 0 ≤ (dyad l)^(-(1/2+β))))
    l (fun k => hg.2 ⟨l,k⟩) x).trans_eq ?_
  rw [sqrt_eq_rpow]
  have he : (dyad l)^(-(1/2+β)) * dyad l^(1/2:ℝ) = dyad l^(-β) := by
    rw [← rpow_add hp];congr 1;ring
  rw [← he]
  ring

end NonparametricBayes.HeavyTailedSeries
