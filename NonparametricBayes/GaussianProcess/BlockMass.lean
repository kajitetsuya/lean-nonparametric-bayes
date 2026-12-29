/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.MarginalObstruction

/-! # From marginal tail probabilities to a block tail
Rosa, arXiv:2512.20503v1, Theorem 1. A uniform lower bound for the individual coordinate
probabilities forces a lower tail probability for the total loss.
No joint Gaussianity or independence of coordinates is needed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RidgeRegression

open UnseenBasis

variable {Ω I : Type*} [Fintype I] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem many_events_le {A : I → Set Ω} {B : Set Ω} {p : ℝ}
    (hi : 0 < Fintype.card I) (h₀ : 0 ≤ p) (ha : ∀ i, MeasurableSet (A i))
    (hp : ∀ i, p ≤ P.real (A i)) (hb : MeasurableSet B)
    (h : ∀ x ∉ B, ∑ i, flag (A i) x ≤ Fintype.card I*(p/2)) :
    p/2 ≤ P.real B := by
  let n := (Fintype.card I:ℝ)
  have hn : 0 < n := by unfold n;exact_mod_cast hi
  have he (x) : ∑ i, flag (A i) x ≤ n*(p/2) + n*flag B x := by
    by_cases hx : x ∈ B
    · rw [show flag B x = 1 by exact indicator_of_mem hx _,mul_one]
      have hh : ∑ i, flag (A i) x ≤ ∑ _i : I, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases h' : x ∈ A i <;> simp [flag,h']
      exact (show ∑ i, flag (A i) x ≤ n by simpa [n] using hh).trans
        (le_add_of_nonneg_left (by positivity))
    rw [show flag B x = 0 by exact indicator_of_notMem hx _,mul_zero,add_zero]
    exact h _ hx
  have hf (i : I) (_ : i ∈ Finset.univ) := flag_integrable P (ha i)
  have hu := integral_mono (integrable_finsetSum _ hf)
    ((integrable_const (n*(p/2))).add ((flag_integrable P hb).const_mul n)) he
  simp only [Pi.add_apply] at hu
  rw [integral_finsetSum _ hf,integral_add (integrable_const _)
    ((flag_integrable P hb).const_mul n),integral_const,probReal_univ,one_smul,
    integral_const_mul,integral_flag_eq_measureReal P hb] at hu
  have hh : n*p ≤ ∑ i, ∫ x, flag (A i) x ∂P := by
    have hc :=
        Finset.sum_le_sum (s := Finset.univ)
          (fun i _ => (hp i).trans_eq (integral_flag_eq_measureReal P (ha i)).symm)
    simpa [n] using hc
  apply le_of_mul_le_mul_left _ hn
  linarith

theorem block_mass_le {Y : I → Ω → ℝ} {B : Set Ω} {p b : ℝ}
    (hi : 0 < Fintype.card I) (h₀ : 0 ≤ p) (hm : ∀ i, Measurable (Y i))
    (hp : ∀ i, p ≤ P.real {x | b ≤ Y i x}) (hb : MeasurableSet B)
    (hg : ∀ i x, 0 ≤ Y i x) (ht : 0 < b)
    (h : ∀ x ∉ B, ∑ i, Y i x ≤ Fintype.card I*(p/2)*b) :
    p/2 ≤ P.real B := by
  refine many_events_le hi h₀ (fun i => measurableSet_le measurable_const (hm i)) hp hb ?_
  intro x hx
  apply le_of_mul_le_mul_right _ ht
  rw [Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (h x hx)
  by_cases he : b ≤ Y i x
  · simp [flag,he]
  simpa [flag,he] using hg i x

end NonparametricBayes.RidgeRegression
