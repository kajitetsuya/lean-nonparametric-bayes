/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.OrthantWeights
public import NonparametricBayes.Selection.BentInformation

/-! # Fixed models with two independent inclusion coordinates
Han, arXiv:1704.07513v3, Assumption B, PDF pp. 6–7.
The points in each row are fixed before the experiment is chosen.
Every subset, in particular every local ball, has an internal cover
using its own members.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LatticeCounterexample

def spike (i : ℕ) : Signal := (1,fun j => if j = i then 1 else 0)
def marker (j : ℕ) : Signal := ((j:ℝ)+2,0)

def points (m : Label) : Finset Signal :=
  insert 0 (((Finset.range (m.1+1)).image spike) ∪ ((Finset.range (m.2+1)).image marker))

/-- The finite set of signals in the model with label `m`. -/
def model (m : Label) := (↑(points m) : Set Signal)

theorem mem_model_iff_or_eq_zero (f : Signal) (m : Label) :
    f ∈ model m ↔ f = 0 ∨ (∃ i ≤ m.1, spike i = f) ∨ (∃ j ≤ m.2, marker j = f) := by
  simp [model,points]

theorem truth_mem (m) : (0:Signal) ∈ model m := (mem_model_iff_or_eq_zero _ _).mpr (.inl rfl)

theorem isMinOn_loss (m) (N) : IsMinOn (loss N 0) (model m) 0 := by
  intro f _
  rw [loss_self]
  exact loss_nonneg _ _ _

theorem measurableSet_model (m) : MeasurableSet (model m) :=
  (points m).finite_toSet.measurableSet

theorem spike_mem_model_iff_le_fst (i : ℕ) (m) : spike i ∈ model m ↔ i ≤ m.1 := by
  rw [mem_model_iff_or_eq_zero]
  refine ⟨?_,fun h => .inr (.inl ⟨_,h,rfl⟩)⟩
  rintro (h|⟨j,hj,h⟩|⟨j,_,h⟩)
  · have hx := congrArg Prod.fst h
    simp [spike] at hx
  · by_cases he : i = j
    · exact he.symm ▸ hj
    have hx := congrArg (fun p : Signal => p.2 i) h
    simp [spike,he] at hx
  · have hx := congrArg Prod.fst h
    simp only [spike,marker] at hx
    linarith [Nat.cast_nonneg (α := ℝ) j]

theorem marker_mem_model_iff_le_snd (i : ℕ) (m) : marker i ∈ model m ↔ i ≤ m.2 := by
  rw [mem_model_iff_or_eq_zero]
  refine ⟨?_,fun h => .inr (.inr ⟨_,h,rfl⟩)⟩
  rintro (h|⟨j,_,h⟩|⟨j,hj,h⟩)
  · have hx := congrArg Prod.fst h
    simp only [marker,Prod.fst_zero] at hx
    linarith [Nat.cast_nonneg (α := ℝ) i]
  · have hx := congrArg Prod.fst h
    simp only [spike,marker] at hx
    linarith [Nat.cast_nonneg (α := ℝ) i]
  · have hx := congrArg Prod.fst h
    simp [marker] at hx
    exact hx ▸ hj

theorem model_le_model_iff (m k : Label) : model m ⊆ model k ↔ m ≤ k := by
  constructor
  · intro h
    exact ⟨(spike_mem_model_iff_le_fst _ k).mp (h ((spike_mem_model_iff_le_fst _ m).mpr le_rfl)),
      (marker_mem_model_iff_le_snd _ k).mp (h ((marker_mem_model_iff_le_snd _ m).mpr le_rfl))⟩
  intro h f hf
  rw [mem_model_iff_or_eq_zero] at hf ⊢
  rcases hf with rfl|⟨i,hi,rfl⟩|⟨j,hj,rfl⟩
  · exact .inl rfl
  · exact .inr (.inl ⟨_,hi.trans h.1,rfl⟩)
  exact .inr (.inr ⟨_,hj.trans h.2,rfl⟩)

theorem card_points_le (m) : ((points m).card : ℝ) ≤ 1+size m := by
  have he : (points m).card ≤ ((m.1+1)+(m.2+1))+1 := by
    refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_union_le _ _).trans (Nat.add_le_add
        Finset.card_image_le Finset.card_image_le)) _ |>.trans ?_)
    simp
  have hr := (Nat.cast_le (α := ℝ)).mpr he
  push_cast at hr
  unfold size
  linarith

theorem exists_local_entropy (N : ℕ) (m : Label) {S : Set Signal} (hs : S ⊆ model m)
    {r t α : ℝ} (hr : 0 < r) (ht : 2 ≤ α*t) :
    ∃ C : Finset Signal, ↑C ⊆ S ∧ (∀ f ∈ S, ∃ g ∈ C, loss N f g < r) ∧
      1 + log C.card ≤ α*price t m := by
  let C := (points m).filter (· ∈ S)
  refine ⟨C,fun _ h => (Finset.mem_filter.mp h).2,fun f hf => ⟨f,
    Finset.mem_filter.mpr ⟨hs hf,hf⟩,by rwa [loss_self]⟩,?_⟩
  have hu : (C.card:ℝ) ≤ 1+size m :=
    (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans (card_points_le m)
  have he : 2*size m ≤ α*price t m := by
    rw [price,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ht (by linarith [size_ge m])
  by_cases h : C.card = 0
  · rw [h,Nat.cast_zero,log_zero];linarith [size_ge m]
  linarith [size_ge m,log_le_sub_one_of_pos (by positivity : 0 < (C.card:ℝ))]

end NonparametricBayes.LatticeCounterexample
