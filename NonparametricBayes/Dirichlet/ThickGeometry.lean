/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.Dirichlet

/-! # Simplex neighborhoods with a positive floor
GV (2017), Lemma G.13, p. 568. Work in a box before normalizing, so
every coordinate including the final one has an explicit lower bound.
-/
@[expose] public section
open MeasureTheory Set
open scoped NNReal
namespace NonparametricBayes
variable {I : Type*} [Fintype I]

/-- Joint control of ℓ¹ discrepancy and every coordinate. -/
def thickRegion (x : I → ℝ) (ε δ : ℝ) : Set (I → ℝ) :=
  {p | (∑ i, |p i - x i|) ≤ 2*ε ∧ ∀ i, δ/2 < p i}

theorem measurableSet_thickRegion (x : I → ℝ) (ε δ : ℝ) :
    MeasurableSet (thickRegion x ε δ) := by
  unfold thickRegion
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (measurableSet_le (by fun_prop) measurable_const).inter (MeasurableSet.iInter fun i =>
    measurableSet_lt measurable_const (measurable_pi_apply i))

/-- Normalize after moving every cell upward by between 3δ/4 and δ.
The total upward shift can be as large as ε, with ε at most 1/2. -/
theorem proportions_mem_thickRegion {x y : I → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hs : ∑ i, x i = 1) {δ ε : ℝ} (hd : 0 < δ) (hk : Fintype.card I * δ ≤ ε)
    (he : ε ≤ 1/2) (hy : ∀ i, y i ∈ Ioo (x i + 3*δ/4) (x i + δ)) :
    proportions y ∈ thickRegion x ε δ := by
  have hxy (i) : x i ≤ y i := by linarith [(hy i).1]
  have hn (i) := (hx i).trans (hxy i)
  have h₁ : 1 ≤ ∑ i, y i := hs.symm.trans_le (Finset.sum_le_sum fun i _ => hxy i)
  have h₂ : ∑ i, y i ≤ 1 + ε := by
    calc
      _ ≤ ∑ i, (x i + δ) := Finset.sum_le_sum (fun i _ => (hy i).2.le)
      _ ≤ _ := by simpa [Finset.sum_add_distrib, hs] using add_le_add_right hk (1 : ℝ)
  have hp := zero_lt_one.trans_le h₁
  have ht : ∑ i, proportions y i = 1 := by
    unfold proportions
    rw [← Finset.sum_div, div_self hp.ne']
  constructor
  · calc
      _ ≤ ∑ i, ((y i - proportions y i) + (y i - x i)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hle : proportions y i ≤ y i := div_le_self (hn i) h₁
        exact abs_le.mpr ⟨by linarith [hxy i], by linarith [hxy i]⟩
      _ ≤ _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
                    ht,hs]; linarith
  · intro i
    rw [proportions, lt_div_iff₀ hp]
    have hu : ∑ j, y j ≤ 3/2 := by linarith
    linarith [mul_le_mul_of_nonneg_left hu hd.le, hx i, (hy i).1]

theorem measure_dirichletLaw_thickRegion_eq_zero {a : I → ℝ≥0} (ha : ∃ i, 0 < a i)
    (x : I → ℝ) {ε δ : ℝ} (hk : 1 < Fintype.card I * (δ/2)) :
    dirichletLaw a (thickRegion x ε δ) = 0 := by
  apply measure_mono_null _ (ae_iff.mp (dirichletLaw_onFace ha))
  intro y hy hf
  have h := Finset.sum_le_sum (s := Finset.univ)
    (f := fun _ => δ/2) (g := y) (fun i _ => (hy.2 i).le)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hf.1] at h
  exact hk.not_ge h

end NonparametricBayes
