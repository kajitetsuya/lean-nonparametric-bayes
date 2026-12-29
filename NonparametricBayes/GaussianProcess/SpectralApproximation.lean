/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.SpectralCutoff

/-! # Cutting off small population eigenvalues
Rosa, arXiv:2512.20503v1, Theorem 1. Choose a comparator with active eigenvalues at
least D/N. No lower spectral estimate or embedding into continuous
functions is needed for the scalar approximation estimates.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RidgeRegression

def selected (N D s : ℝ) : Prop := D/N ≤ s

def errorTerm (N D s u β : ℝ) := if selected N D s then 0 else s^β*u^2
def costTerm (N D s u β : ℝ) := if selected N D s then s^β*u^2/s else 0

variable {β N D : ℝ}

theorem errorTerm_add_costTerm_le (hN : 0 < N) (hD : 0 < D) (hb : β ∈ Ioc (0:ℝ) 1)
    {s : ℝ} (hs : 0 ≤ s) (u : ℝ) :
    errorTerm N D s u β + (D/N)*costTerm N D s u β ≤ (D/N)^β*u^2 := by
  unfold errorTerm costTerm
  by_cases he : selected N D s
  · rw [ite_eq_left he,ite_eq_left he,zero_add]
    have hd : 0 < D/N := by positivity
    have ht : 0 < s := hd.trans_le he
    have h := rpow_le_rpow_of_nonpos hd (show D/N ≤ s from he) (sub_nonpos.mpr hb.2)
    rw [rpow_sub ht,rpow_sub hd,rpow_one,rpow_one] at h
    have hx := (div_le_div_iff₀ ht hd).mp h
    rw [← mul_div_assoc,div_le_iff₀ ht]
    linarith [mul_le_mul_of_nonneg_right hx (sq_nonneg u)]
  rw [ite_eq_right he,ite_eq_right he,mul_zero,add_zero]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow hs (le_of_not_ge he) hb.1.le) (sq_nonneg _)

theorem sum_errorTerm_le (hN : 0 < N) (hD : 0 < D) (hb : β ∈ Ioc (0:ℝ) 1)
    {ι : Type*} (F : Finset ι) (s u : ι → ℝ) (hs : ∀ i, 0 ≤ s i) :
    (∑ i ∈ F, errorTerm N D (s i) (u i) β) +
      (D/N)*(∑ i ∈ F, costTerm N D (s i) (u i) β) ≤
        (D/N)^β*∑ i ∈ F, (u i)^2 := by
  rw [Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => errorTerm_add_costTerm_le hN hD hb (hs i) _

theorem series_approximation (hN : 0 < N) (hD : 0 < D) (hb : β ∈ Ioc (0:ℝ) 1)
    (s u : ℕ → ℝ) (hs : ∀ i, 0 ≤ s i) (hu : Summable fun i => (u i)^2) :
    Summable (fun i => errorTerm N D (s i) (u i) β) ∧
    Summable (fun i => costTerm N D (s i) (u i) β) ∧
    (∑' i, errorTerm N D (s i) (u i) β) +
      (D/N)*(∑' i, costTerm N D (s i) (u i) β) ≤ (D/N)^β*∑' i, (u i)^2 := by
  let E := fun i => errorTerm N D (s i) (u i) β
  let C := fun i => costTerm N D (s i) (u i) β
  have he (i) : 0 ≤ E i := by have := hs i;unfold E errorTerm;split <;> positivity
  have hc (i) : 0 ≤ C i := by have := hs i;unfold C costTerm;split <;> positivity
  have ht (i) : E i + D/N*C i ≤ (D/N)^β*(u i)^2 := errorTerm_add_costTerm_le hN hD hb (hs i) _
  have h₁ : Summable E := Summable.of_nonneg_of_le he
    (fun i => (le_add_of_nonneg_right (mul_nonneg (by positivity) (hc i))).trans (ht i))
    (hu.mul_left _)
  have h₂ : Summable C := by
    have h : Summable (fun i => D/N*C i) := Summable.of_nonneg_of_le
      (fun i => mul_nonneg (by positivity) (hc i))
      (fun i => (le_add_of_nonneg_left (he i)).trans (ht i)) (hu.mul_left _)
    simpa only [← mul_assoc,inv_mul_cancel₀ (by positivity : D/N ≠ 0),one_mul] using h.mul_left (D/N)⁻¹
  refine ⟨h₁,h₂,?_⟩
  have h := (h₁.add (h₂.mul_left (D/N))).tsum_le_tsum ht (hu.mul_left _)
  rw [Summable.tsum_add h₁ (h₂.mul_left _),tsum_mul_left,tsum_mul_left] at h
  exact h

end NonparametricBayes.RidgeRegression
