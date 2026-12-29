/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.BinaryMass
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.Floor

/-! # Binary coding of the closed unit interval
Castillo (2017), canonical partition, pp. 2075–2076. Use
left-closed cells and put the right endpoint into the last
cell at every depth. Lists record the newest digit first.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped unitInterval Topology
namespace NonparametricBayes

def binIndex (x : I) (n : ℕ) : ℕ :=
  if (x:ℝ) = 1 then 2^n-1 else ⌊(x:ℝ)*2^n⌋₊

theorem binIndex_lt (x : I) (n : ℕ) : binIndex x n < 2^n := by
  rw [binIndex]
  split
  · exact Nat.sub_lt (by positivity) (by decide)
  rename_i h
  rw [Nat.floor_lt (mul_nonneg x.property.1 (by positivity)),Nat.cast_pow,Nat.cast_ofNat]
  exact mul_lt_of_lt_one_left (by positivity) (lt_of_le_of_ne x.property.2 h)

theorem binIndex_range (x : I) (n : ℕ) :
    (binIndex x n : ℝ) ≤ x*2^n ∧ (x:ℝ)*2^n ≤ binIndex x n+1 := by
  rw [binIndex]
  split
  · rename_i hx
    rw [hx,one_mul,Nat.cast_sub (show 1 ≤ 2^n from Nat.one_le_pow _ _ (by decide)),
      Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
    constructor <;> linarith
  exact ⟨Nat.floor_le (mul_nonneg x.property.1 (by positivity)),(Nat.lt_floor_add_one _).le⟩

theorem binIndex_step (x : I) (n : ℕ) :
    binIndex x (n+1) = 2*binIndex x n ∨ binIndex x (n+1) = 2*binIndex x n+1 := by
  by_cases hx : (x:ℝ) = 1
  · simp only [binIndex,ite_eq_left hx,pow_succ]
    have : 0 < 2^n := by positivity
    omega
  have h0 := binIndex_range x n
  have h1 := binIndex_range x (n+1)
  have he (m : ℕ) : (x:ℝ)*2^m < binIndex x m+1 := by
    rw [binIndex,ite_eq_right hx]
    exact Nat.lt_floor_add_one _
  have ha : 2*(binIndex x n:ℝ) < binIndex x (n+1)+1 := by
    have ht := he (n+1)
    rw [pow_succ] at ht
    linarith [h0.1]
  have hb : (binIndex x (n+1):ℝ) < 2*(binIndex x n:ℝ)+2 := by
    rw [pow_succ] at h1
    linarith [he n]
  have ha' : 2*binIndex x n < binIndex x (n+1)+1 := by exact_mod_cast ha
  have hb' : binIndex x (n+1) < 2*binIndex x n+2 := by exact_mod_cast hb
  omega

/-- The binary digits of a point of the unit interval, with the right endpoint in the last cell at
every depth. -/
def dyadicCode (x : I) (n : ℕ) : Bool :=
  decide (binIndex x (n+1) = 2*binIndex x n+1)

def wordIndex : List Bool → ℕ
  | [] => 0
  | b::l => 2*wordIndex l+b.toNat

theorem wordIndex_eq_binIndex (x : I) (n : ℕ) :
    wordIndex (pathNode (dyadicCode x) n) = binIndex x n := by
  induction n with
  | zero =>
    have ht := binIndex_lt x 0
    simp only [pow_zero] at ht
    rw [pathNode,wordIndex]
    omega
  | succ n ih =>
    rw [pathNode,wordIndex,ih,dyadicCode]
    rcases binIndex_step x n with h|h <;> simp [h]

theorem wordIndex_injective_eq {l k : List Bool} (hl : l.length = k.length)
    (h : wordIndex l = wordIndex k) : l = k := by
  induction l generalizing k with
  | nil => simpa using hl.symm
  | cons b l ih =>
    cases k with
    | nil => simp at hl
    | cons a k =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      cases a <;> cases b <;> simp [wordIndex] at h ⊢ <;> first | exact ih hl (by omega) | omega

theorem dyadicCode_mem_binaryCell_iff_binIndex_eq_wordIndex (x : I) (l : List Bool) :
    dyadicCode x ∈ binaryCell l ↔ binIndex x l.length = wordIndex l := by
  change pathNode (dyadicCode x) l.length = l ↔ _
  rw [← wordIndex_eq_binIndex]
  exact ⟨fun h => congrArg wordIndex h,wordIndex_injective_eq (length_pathNode_eq _ _)⟩

theorem dyadic_distance_le {l : List Bool} {x y : I} (hx : dyadicCode x ∈ binaryCell l)
    (hy : dyadicCode y ∈ binaryCell l) : dist x y ≤ 1/(2:ℝ)^l.length := by
  have ha := binIndex_range x l.length
  have hb := binIndex_range y l.length
  rw [(dyadicCode_mem_binaryCell_iff_binIndex_eq_wordIndex _ _).mp hx] at ha
  rw [(dyadicCode_mem_binaryCell_iff_binIndex_eq_wordIndex _ _).mp hy] at hb
  rw [Subtype.dist_eq,Real.dist_eq,le_div_iff₀ (by positivity),
    ← abs_of_pos (by positivity : (0:ℝ) < 2^l.length),← abs_mul,abs_le]
  constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]

theorem dyadicCode_injective : Function.Injective dyadicCode := by
  intro x y he
  have ht : Tendsto (fun n : ℕ => 1/(2:ℝ)^n) atTop (𝓝 0) := by
    simp_rw [one_div,← inv_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  apply dist_le_zero.mp
  refine ge_of_tendsto ht (Eventually.of_forall fun n => ?_)
  have hx : dyadicCode x ∈ binaryCell (pathNode (dyadicCode x) n) := by
    rw [binaryCell_eq_pathCell]
    exact fun _ _ => rfl
  simpa only [length_pathNode_eq] using dyadic_distance_le hx (show dyadicCode y ∈ _ from he ▸ hx)

theorem measurable_binIndex (n : ℕ) : Measurable (fun x => binIndex x n) :=
  Measurable.ite (measurableSet_eq_fun measurable_subtypeVal measurable_const)
    measurable_const ((measurable_subtypeVal.mul measurable_const).nat_floor)

theorem measurableEmbedding_dyadicCode : MeasurableEmbedding dyadicCode := by
  refine Measurable.measurableEmbedding ?_ dyadicCode_injective
  refine Measurable.of_eval fun n => ?_
  have h := (measurable_binIndex (n+1)).prodMk (measurable_binIndex n)
  exact (measurable_of_countable (f := fun p : ℕ × ℕ => decide (p.1 = 2*p.2+1))).comp h

end NonparametricBayes
