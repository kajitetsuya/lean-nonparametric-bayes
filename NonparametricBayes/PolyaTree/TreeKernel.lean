/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.CoordinateKernel

/-! # Consistent tree laws from independent choices at nodes
GV (2017), (3.12), p. 37, Definition 3.20 and (3.21), pp. 48–49.
Work on the full path space of a countable alphabet. Nodes store
the prefix in reverse order, so every branch has a unique address.
The transition at a node may depend on a measurable parameter.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes

variable {A : Type*}

/-- The first `n` letters of a path, with the newest letter first. -/
def pathNode (x : ℕ → A) : ℕ → List A
  | 0 => []
  | n+1 => x n :: pathNode x n

def visitedNode (u : List A → A) : ℕ → List A
  | 0 => []
  | n+1 => u (visitedNode u n) :: visitedNode u n

def followTree (u : List A → A) (n : ℕ) : A := u (visitedNode u n)

def pathCell (x : ℕ → A) (n : ℕ) := {y : ℕ → A | ∀ i < n, y i = x i}

theorem length_pathNode_eq (x : ℕ → A) (n : ℕ) : (pathNode x n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pathNode,ih]

theorem pathNode_injective (x : ℕ → A) : Function.Injective (pathNode x) := by
  intro i j h
  simpa only [length_pathNode_eq] using congrArg List.length h

theorem pathCell_iff (x y : ℕ → A) (n : ℕ) :
    y ∈ pathCell x n ↔ pathNode y n = pathNode x n := by
  induction n with
  | zero => simp [pathCell,pathNode]
  | succ n ih =>
    rw [pathNode,pathNode,List.cons.injEq,← ih]
    simp only [pathCell,mem_ofPred_eq]
    exact ⟨fun h => ⟨h n (by omega),fun i hi => h i (by omega)⟩,
      fun h i hi => by
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hu
        · exact h.1
        · exact h.2 _ hu⟩

theorem visited_eq (u : List A → A) (n : ℕ) :
    visitedNode u n = pathNode (followTree u) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [visitedNode,pathNode,followTree,← ih]

theorem preimage_followTree_eq_pi_image (x : ℕ → A) (n : ℕ) :
    followTree ⁻¹' pathCell x n =
      Set.pi (pathNode x '' (Finset.range n : Set ℕ)) (fun l => {x l.length}) := by
  ext u
  change (∀ i < n, followTree u i = x i) ↔ _
  have he (i) (h : ∀ j < i, followTree u j = x j) :
      visitedNode u i = pathNode x i := (visited_eq _ _).trans ((pathCell_iff _ _ _).mp h)
  constructor
  · rintro h l ⟨i,hi,rfl⟩
    have ht := Finset.mem_range.mp hi
    change u (pathNode x i) = x (pathNode x i).length
    rw [length_pathNode_eq,← he i (fun j hj => h j (hj.trans ht))]
    exact h i ht
  intro h i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hu := h (pathNode x i) ⟨i,Finset.mem_range.mpr hi,rfl⟩
    change u (pathNode x i) = x (pathNode x i).length at hu
    rw [length_pathNode_eq] at hu
    rw [followTree,he i (fun j hj => ih j hj (hj.trans hi))]
    exact hu

variable [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]

theorem measurable_visitedNode [MeasurableSpace (List A)] [MeasurableSingletonClass (List A)] (n : ℕ) :
    Measurable (fun u : List A → A => visitedNode u n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hm : Measurable (fun z : (List A → A) × List A => z.1 z.2 :: z.2) :=
      measurable_from_prod_countable_left fun l =>
        (measurable_of_countable (fun a : A => a :: l)).comp (measurable_pi_apply l)
    exact hm.comp (measurable_id.prodMk ih)

theorem measurable_followTree : Measurable (followTree (A := A)) := by
  let _ : MeasurableSpace (List A) := ⊤
  let _ : MeasurableSingletonClass (List A) := ⟨fun _ => trivial⟩
  have hm : Measurable (fun z : (List A → A) × List A => z.1 z.2) :=
    measurable_from_prod_countable_left fun l => measurable_pi_apply l
  exact Measurable.of_eval fun n => hm.comp (measurable_id.prodMk (measurable_visitedNode n))

omit [Countable A] in
theorem measurableSet_pathCell (x : ℕ → A) (n : ℕ) : MeasurableSet (pathCell x n) := by
  have he : pathCell x n = Set.pi (Finset.range n : Set ℕ) (fun i => {x i}) := by
    ext y
    simp [pathCell]
  rw [he]
  exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => measurableSet_singleton _

variable {Ω : Type*} [MeasurableSpace Ω]

def treeKernel (K : List A → Kernel Ω A) [∀ l, IsMarkovKernel (K l)] : Kernel Ω (ℕ → A) :=
  (independentKernel K).map followTree

instance isMarkovKernel_treeKernel (K : List A → Kernel Ω A) [∀ l, IsMarkovKernel (K l)] :
    IsMarkovKernel (treeKernel K) := Kernel.IsMarkovKernel.map _ measurable_followTree

theorem measure_treeKernel_pathCell_eq_prod_range (K : List A → Kernel Ω A)
    [∀ l, IsMarkovKernel (K l)]
    (ω : Ω) (x : ℕ → A) (n : ℕ) :
    treeKernel K ω (pathCell x n) = ∏ i ∈ Finset.range n, K (pathNode x i) ω {x i} := by
  classical
  rw [treeKernel,Kernel.map_apply' _ measurable_followTree _ (measurableSet_pathCell x n),
      preimage_followTree_eq_pi_image]
  rw [← Finset.coe_image]
  change Measure.infinitePi (fun l => K l ω) _ = _
  rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _),
    Finset.prod_image (pathNode_injective x).injOn]
  simp only [length_pathNode_eq]

end NonparametricBayes
