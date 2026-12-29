/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.RegressionTree.RandomTreeRisk
public import NonparametricBayes.Series.CoefficientCells

/-! # Coding additive partitions with shared height tables
Jeong and Ročková, arXiv:2008.06620v5, Theorems 2 and 4, PDF pp. 27, 35. The code selects a routing
function for each summand. Heights can be shared across trees,
and arbitrary leaf count restrictions can be imposed on the sieve.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RegressionTree

variable {Θ X J : Type*} [Fintype J] {k t : ℕ} {M b δ r H : ℝ}
    {S : Set Θ} {q : Θ → X → ℝ} {v : Θ → ℝ}

def Routed (S : Set Θ) (q : Θ → X → ℝ) (v : Θ → ℝ)
    (route : J → Fin t → X → Fin k) (M b : ℝ) : Prop :=
  ∀ θ ∈ S, |v θ| ≤ b ∧ ∃ j, ∃ w : Fin k → ℝ, (∀ i : Fin k, |w i| ≤ M) ∧
    ∀ x, q θ x = ∑ i, w (route j i x)

def codeCount (J : Type*) [Fintype J] (k : ℕ) (M b δ : ℝ) :=
  Fintype.card J * binCount M δ ^ k * binCount b δ

theorem codeCount_eq_card {Z : Type*} [Fintype Z] (k : ℕ) (M b δ : ℝ) :
    codeCount (Fin (2*k) → Option Z) k M b δ =
      (Fintype.card Z + 1)^(2*k) * binCount M δ ^ k * binCount b δ := by
  simp [codeCount]

theorem same_slot_le {x y : ℝ} (hd : 0 < δ)
    (hx : |x| ≤ M) (hy : |y| ≤ M) (he : coordBin M δ x = coordBin M δ y) :
    |x-y| ≤ δ := by
  have ha := coordBin_mul_le_add_and_add_lt_coordBin hd hx
  have hb := coordBin_mul_le_add_and_add_lt_coordBin hd hy
  rw [he] at ha
  exact abs_le.mpr ⟨by linarith,by linarith⟩

variable {route : J → Fin t → X → Fin k}

theorem Routed.hasCells_cells (hq : Routed S q v route M b) (hd : 0 < δ)
    (hc : (codeCount J k M b δ:ℝ) ≤ exp H) {d : Θ → Θ → ℝ}
    (hl : ∀ θ ∈ S, ∀ η ∈ S, (∀ x, |q θ x-q η x| ≤ t*δ) → |v θ-v η| ≤ δ → d θ η ≤ r) :
    HasCells S d r H := by
  let I := (J × (Fin k → Fin (binCount M δ))) × Fin (binCount b δ)
  let U : I → Set Θ := fun s => {θ | θ ∈ S ∧ |v θ| ≤ b ∧
    coordBin b δ (v θ) = s.2.val ∧ ∃ w ∈ coefficientCell M δ s.1.2,
      ∀ x, q θ x = ∑ i, w (route s.1.1 i x)}
  refine hasCells_cells_of_finite_index U ?_ ?_ ?_
  · simpa only [I,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,codeCount] using hc
  · intro θ hθ
    obtain ⟨hv,j,w,hw,ha⟩ := hq θ hθ
    obtain ⟨s,hs⟩ := exists_mem_coefficientCell hd hw
    exact ⟨((j,s),⟨_,coordBin_lt hd hv⟩),hθ,hv,rfl,w,hs,ha⟩
  intro s θ hθ η hη
  obtain ⟨hθ,hv,he,w,hw,ha⟩ := hθ
  obtain ⟨hη,hu,hf,z,hz,hc'⟩ := hη
  refine hl θ hθ η hη ?_ (same_slot_le hd hv hu (he.trans hf.symm))
  intro x
  rw [ha,hc',← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin t, δ := by
      refine Finset.sum_le_sum fun i _ => ?_
      let a := route s.1.1 i x
      exact same_slot_le hd (hw a).1 (hz a).1 ((hw a).2.trans (hz a).2.symm)
    _ = _ := by simp

end NonparametricBayes.RegressionTree
