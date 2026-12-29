/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Growing grids which always contain unobserved cells
Nieman and Szabó, arXiv:2504.03321v1, Theorems 1–2, PDF
pp. 7–8, and varying eigenbases, p. 6. Index the blocks by
zero-based m, so the statistical dimension is m+1. The
combinatorial obstruction holds for every data vector.
-/
@[expose] public section
noncomputable section
open Real
namespace NonparametricBayes.SpikeSlabGrid

abbrev Point := ℕ × ℕ

def blockSize (m : ℕ) := 2*(m+1)^10

def cellSize (m : ℕ) := (m+1)^4

def cells (m : ℕ) := (Finset.range (blockSize m)).powersetCard (cellSize m)

abbrev Label (m : ℕ) := ↥(cells m)

theorem cellSize_pos (m : ℕ) : 0 < cellSize m := by unfold cellSize; positivity

theorem cellSize_le (m : ℕ) : cellSize m ≤ (m+1)^10 :=
  Nat.pow_le_pow_right (by omega) (by decide)

theorem cells_nonempty (m : ℕ) : Nonempty (Label m) := by
  obtain ⟨F,hF,hc⟩ := Finset.exists_subset_card_eq
    (show cellSize m ≤ (Finset.range (blockSize m)).card by
      rw [Finset.card_range,blockSize];have := cellSize_le m;omega)
  exact ⟨F,Finset.mem_powersetCard.mpr ⟨hF,hc⟩⟩

def special (m : ℕ) : Label m := Classical.choice (cells_nonempty m)

theorem label_card {m : ℕ} (S : Label m) : S.val.card = cellSize m :=
  (Finset.mem_powersetCard.mp S.property).2

theorem le_range_blockSize {m : ℕ} (S : Label m) : S.val ⊆ Finset.range (blockSize m) :=
  (Finset.mem_powersetCard.mp S.property).1

theorem card_label_le_blockSize_pow (m : ℕ) :
    Fintype.card (Label m) ≤ blockSize m ^ cellSize m := by
  unfold Label
  rw [Fintype.card_coe,cells,Finset.card_powersetCard,Finset.card_range]
  exact Nat.choose_le_pow _ _

theorem grid_card_pos (m : ℕ) : 0 < Fintype.card (Label m) :=
  Fintype.card_pos_iff.mpr (cells_nonempty m)

theorem log_card_label_le (m : ℕ) :
    log (Fintype.card (Label m)) ≤ 11*((m:ℝ)+1)^5 := by
  have h := log_le_log (show 0 < (Fintype.card (Label m):ℝ) by exact_mod_cast grid_card_pos m)
    (Nat.cast_le.mpr (card_label_le_blockSize_pow m))
  rw [Nat.cast_pow,log_pow,blockSize,cellSize] at h
  push_cast at h
  rw [log_mul (by norm_num) (by positivity),log_pow] at h
  push_cast at h
  have hn : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  have hu : log 2 + 10*log ((m:ℝ)+1) ≤ 11*((m:ℝ)+1) := by
    linarith [log_le_sub_one_of_pos zero_lt_two,
      log_le_sub_one_of_pos (by positivity : 0 < (m:ℝ)+1)]
  exact h.trans ((mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq (by ring))

def spikeSet {m : ℕ} (S : Label m) := {x : Point | x.1 = m ∧ x.2 ∈ S.val}

/-- The missed cell can be required to differ from one nominated
label, fixed before observing the design. -/
theorem exists_forall_notMem_spikeSet {m n : ℕ} (hn : n ≤ (m+1)^10) (hm : 1 ≤ m)
    (x : Fin n → Point) (S : Label m) :
    ∃ T : Label m, T ≠ S ∧ ∀ i, x i ∉ spikeSet T := by
  let J := Finset.range (blockSize m)
  let O := Finset.univ.image fun i => (x i).2
  obtain ⟨j,hj⟩ := Finset.card_pos.mp ((cellSize_pos m).trans_eq (label_card S).symm)
  let U := J \ insert j O
  have ho : O.card ≤ n := Finset.card_image_le.trans_eq (by simp)
  have hi : (insert j O).card ≤ n+1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ho 1)
  have hJ : J.card = 2*(m+1)^10 := Finset.card_range _
  have hc : cellSize m < (m+1)^10 :=
    pow_lt_pow_right₀ (by omega : 1 < m+1) (by decide)
  have hu : cellSize m ≤ U.card := by
    have hh := Finset.le_card_sdiff (insert j O) J
    unfold U
    omega
  obtain ⟨T,ht,he⟩ := Finset.exists_subset_card_eq hu
  have hv (i) (hi : i ∈ T) := Finset.mem_sdiff.mp (ht hi)
  let t : Label m := ⟨T,Finset.mem_powersetCard.mpr ⟨fun i h => (hv i h).1,he⟩⟩
  refine ⟨t,?_,?_⟩
  · intro h
    have h' : j ∈ T := show j ∈ t.val by rw [h];exact hj
    exact (hv j h').2 (Finset.mem_insert_self _ _)
  intro i h
  exact (hv _ h.2).2 (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

end NonparametricBayes.SpikeSlabGrid
