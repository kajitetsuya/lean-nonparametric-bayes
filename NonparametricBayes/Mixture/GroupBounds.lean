/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.BlockSums
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-! # Sums over the subsets of indices in groups
The indices belong to groups, and group j has the probability r j. The sums over the subsets of a finite set of indices are bounded by a constant times the reference value Φ, which is the product over the groups of N!/N², where N is the number of indices in the group. There are two cases. If at most one group has a positive probability, then the bound is a sum over the sizes of the subsets of this group. If the sum of the probabilities is less than one, then the bound is the sum of a series that converges geometrically.
-/
@[expose] public section
noncomputable section
open Finset
open scoped Nat
namespace NonparametricBayes.GroupBounds
open BlockSums

/-- The reference value for a group of N indices. -/
def scale (N : ℕ) : ℝ := if N = 0 then 1 else (N ! : ℝ)/(N : ℝ)^2

theorem scale_zero : scale 0 = 1 := ite_eq_left rfl

theorem scale_pos (N : ℕ) : 0 < scale N := by
  unfold scale
  split_ifs with h
  · exact one_pos
  · have : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    positivity

/-- The cost of the removal of a indices. -/
def cost (N a : ℕ) : ℝ := if a = N then (N : ℝ)^2 else (N : ℝ)^2/((N : ℝ)-a)^2

theorem cost_nonneg (N a : ℕ) : 0 ≤ cost N a := by
  unfold cost
  split_ifs <;> positivity

theorem scale_sub {N a : ℕ} (ha : a ≤ N) (hN : 0 < N) : scale (N-a) = ((N-a)! : ℝ)/N !*cost N a*scale N := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hf : (0 : ℝ) < N ! := Nat.cast_pos.mpr (Nat.factorial_pos N)
  rcases ha.eq_or_lt with h | h
  · subst h
    rw [Nat.sub_self,scale_zero,cost,ite_eq_left rfl,scale,ite_eq_right hN.ne',Nat.factorial_zero]
    field_simp
    simp
  · have h₁ : N-a ≠ 0 := (Nat.sub_pos_of_lt h).ne'
    have h₂ : (0 : ℝ) < (N : ℝ)-a := sub_pos.mpr (Nat.cast_lt.mpr h)
    rw [cost,ite_eq_right h.ne,scale,ite_eq_right h₁,scale,ite_eq_right hN.ne',Nat.cast_sub ha]
    field_simp

theorem cost_le {N a : ℕ} (ha : a ≤ N) : cost N a ≤ (1+(a : ℝ))^2 := by
  unfold cost
  split_ifs with h
  · subst h
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 2
  · have h₂ : (1 : ℝ) ≤ (N : ℝ)-a := by
      have : a+1 ≤ N := lt_of_le_of_ne ha h
      have : ((a+1 : ℕ) : ℝ) ≤ N := Nat.cast_le.mpr this
      push_cast at this
      linarith
    rw [div_le_iff₀ (by positivity),← mul_pow]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 2
    nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]

variable {ι κ : Type*} [DecidableEq ι] [Fintype κ] [DecidableEq κ] (J : ι → κ)

/-- The number of indices of S in group j. -/
def count (S : Finset ι) (j : κ) : ℕ := #(S.filter fun i => J i = j)

/-- The reference value for a set of indices. -/
def reference (S : Finset ι) : ℝ := ∏ j, scale (count J S j)

variable {J}

omit [DecidableEq ι] in
theorem reference_pos (S : Finset ι) : 0 < reference J S := prod_pos fun _ _ => scale_pos _

omit [DecidableEq ι] in
theorem reference_empty : reference J ∅ = 1 := by simp [reference,count,scale_zero]

omit [DecidableEq ι] [Fintype κ] in
theorem count_mono {B S : Finset ι} (h : B ⊆ S) (j : κ) : count J B j ≤ count J S j := card_le_card (filter_subset_filter _ h)

omit [Fintype κ] in
theorem count_sdiff_eq {B S : Finset ι} (h : B ⊆ S) (j : κ) : count J (S \ B) j =
    count J S j-count J B j := by
  rw [count,count,count,← card_sdiff_of_subset (filter_subset_filter _ h)]
  congr 1
  ext i
  simp only [mem_filter,mem_sdiff,not_and]
  tauto

omit [DecidableEq ι] [Fintype κ] in
theorem count_le (S : Finset ι) (j : κ) : count J S j ≤ #S := card_filter_le _ _

omit [DecidableEq ι] in
theorem sum_count (S : Finset ι) : ∑ j, count J S j = #S := (card_eq_sum_card_fiberwise fun _ _ => mem_univ _).symm

/-- The multinomial weight of the removal of B. -/
def removal (J : ι → κ) (r : κ → ℝ) (S B : Finset ι) : ℝ := (∏ j, ((count J (S \ B) j)! : ℝ)/(count J S j)!)*∏ i ∈ B, r (J i)

theorem removal_nonneg {r : κ → ℝ} (hr : ∀ j, 0 ≤ r j) (S B : Finset ι) : 0 ≤ removal J r S B := mul_nonneg (prod_nonneg fun _ _ => by positivity) (prod_nonneg fun _ _ => hr _)

theorem removal_eq_count {r : κ → ℝ} {S B : Finset ι} {i : ι} (hB : B ⊆ S) (hi : i ∈ B) :
    removal J r S B = r (J i)/count J S (J i)*removal J r (S.erase i) (B.erase i) := by
  have hiS := hB hi
  have e₁ : S.erase i \ B.erase i = S \ B := by
    ext x
    simp only [mem_sdiff,mem_erase,not_and]
    exact ⟨fun h => ⟨h.1.2,h.2 h.1.1⟩,fun h => ⟨⟨fun e => h.2 (e ▸ hi),h.1⟩,fun _ => h.2⟩⟩
  have e₂ (j : κ) : (count J S j)! = (if j = J i then count J S (J i) else 1)*(count J (S.erase i) j)! := by
    split_ifs with h
    · subst h
      have h₁ : count J (S.erase i) (J i) = count J S (J i)-1 := by
        unfold count
        rw [filter_erase]
        exact card_erase_of_mem (mem_filter.mpr ⟨hiS,rfl⟩)
      have h₂ : 0 < count J S (J i) := card_pos.mpr ⟨i,mem_filter.mpr ⟨hiS,rfl⟩⟩
      rw [h₁,Nat.mul_factorial_pred h₂.ne']
    · have h₁ : count J (S.erase i) j = count J S j := by
        unfold count
        rw [filter_erase,erase_eq_of_notMem fun h' => h (mem_filter.mp h').2.symm]
      rw [h₁,one_mul]
  have e₃ : ∏ j, ((count J (S \ B) j)! : ℝ)/(count J S j)! = (count J S (J i) : ℝ)⁻¹*∏ j, ((count J (S \ B) j)! : ℝ)/(count J (S.erase i) j)! := by
    have e₄ (j : κ) : ((count J (S \ B) j)! : ℝ)/(count J S j)! = (if j = J i then (count J S (J i) : ℝ)⁻¹ else 1)*(((count J (S \ B) j)! : ℝ)/(count J (S.erase i) j)!) := by
      rw [e₂ j]
      split_ifs with h <;> push_cast <;> field_simp
    simp only [e₄]
    rw [prod_mul_distrib,prod_ite_eq' univ (J i),ite_eq_left (mem_univ _)]
  rw [removal,removal,e₁,e₃,← mul_prod_erase B (fun i => r (J i)) hi]
  ring

/-- The multinomial weights of the subsets with k elements. -/
theorem factorial_le {r : κ → ℝ} (hr : ∀ j, 0 ≤ r j) (k : ℕ) : ∀ S : Finset ι,
    (k ! : ℝ)*∑ B ∈ S.powersetCard k, removal J r S B ≤ (∑ j, r j)^k := by
  have hq : 0 ≤ ∑ j, r j := sum_nonneg fun j _ => hr j
  induction k with
  | zero =>
    intro S
    have e : ∏ j, ((count J S j)! : ℝ)/(count J S j)! = 1 := prod_eq_one fun j _ => div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    rw [powersetCard_zero,sum_singleton,removal,sdiff_empty,prod_empty,mul_one,e]
    simp
  | succ k ih =>
    intro S
    have e₁ : ((k+1 : ℕ) : ℝ)*∑ B ∈ S.powersetCard (k+1), removal J r S B = ∑ i ∈ S, r (J i)/count J S (J i)*∑ B ∈ (S.erase i).powersetCard k, removal J r (S.erase i) B := by
      let F : ι → Finset ι → ℝ := fun i B => if #B = k then r (J i)/count J S (J i)*removal J r (S.erase i) B else 0
      have h₁ := sum_element S F
      have h₂ : ∑ B ∈ S.powerset, ∑ i ∈ B, F i (B.erase i) = ((k+1 : ℕ) : ℝ)*∑ B ∈ S.powersetCard (k+1), removal J r S B := by
        rw [mul_sum,powersetCard_eq_filter,sum_filter]
        refine sum_congr rfl fun B hB => ?_
        have hB' := mem_powerset.mp hB
        split_ifs with h
        · have h₃ : ∀ i ∈ B, F i (B.erase i) = removal J r S B := fun i hi => by
            have : #(B.erase i) = k := by rw [card_erase_of_mem hi,h,Nat.add_sub_cancel]
            rw [removal_eq_count hB' hi]
            exact ite_eq_left this
          rw [sum_congr rfl h₃,sum_const,h,nsmul_eq_mul]
        · refine sum_eq_zero fun i hi => ite_eq_right fun h' => h ?_
          rw [card_erase_of_mem hi] at h'
          have := card_pos.mpr ⟨i,hi⟩
          lia
      have h₃ : ∑ i ∈ S, ∑ B ∈ (S.erase i).powerset, F i B = ∑ i ∈ S, r (J i)/count J S (J i)*∑ B ∈ (S.erase i).powersetCard k, removal J r (S.erase i) B := by
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum,powersetCard_eq_filter,sum_filter]
      rw [← h₂,h₁,h₃]
    have e₂ : ∑ i ∈ S, r (J i)/count J S (J i) ≤ ∑ j, r j := by
      rw [← sum_fiberwise S J]
      refine sum_le_sum fun j _ => ?_
      have h₁ : ∀ i ∈ S.filter (fun i => J i = j), r (J i)/count J S (J i) = r j/count J S j := fun i hi => by rw [(mem_filter.mp hi).2]
      rw [sum_congr rfl h₁,sum_const,nsmul_eq_mul]
      change (count J S j : ℝ)*(r j/count J S j) ≤ r j
      by_cases h₂ : count J S j = 0
      · rw [h₂,Nat.cast_zero,zero_mul]
        exact hr j
      · exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h₂)).le
    calc ((k+1)! : ℝ)*∑ B ∈ S.powersetCard (k+1), removal J r S B = (k ! : ℝ)*(((k+1 : ℕ) : ℝ)*∑ B ∈ S.powersetCard (k+1), removal J r S B) := by
          rw [Nat.factorial_succ]
          push_cast
          ring
      _ = ∑ i ∈ S, r (J i)/count J S (J i)*((k ! : ℝ)*∑ B ∈ (S.erase i).powersetCard k, removal J r (S.erase i) B) := by
          rw [e₁,mul_sum]
          exact sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i ∈ S, r (J i)/count J S (J i)*(∑ j, r j)^k := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih _) (div_nonneg (hr _) (Nat.cast_nonneg _))
      _ = (∑ i ∈ S, r (J i)/count J S (J i))*(∑ j, r j)^k := by rw [sum_mul]
      _ ≤ (∑ j, r j)*(∑ j, r j)^k := mul_le_mul_of_nonneg_right e₂ (pow_nonneg hq k)
      _ = _ := by rw [pow_succ,mul_comm]

/-- The weight of the removal of the block B, compared with the reference value. -/
def term (J : ι → κ) (r : κ → ℝ) (S B : Finset ι) : ℝ := if B = ∅ then 0 else ((#B-1)! : ℝ)*(∏ i ∈ B, r (J i))*reference J (S \ B)

theorem term_nonneg {r : κ → ℝ} (hr : ∀ j, 0 ≤ r j) (S B : Finset ι) : 0 ≤ term J r S B := by
  unfold term
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun _ _ => hr _)) (reference_pos _).le

theorem reference_eq_prod {S B : Finset ι} (hB : B ⊆ S) : reference J (S \ B) =
    (∏ j, ((count J (S \ B) j)! : ℝ)/(count J S j)!)*(∏ j, if count J S j =
      0 then 1 else cost (count J S j) (count J B j))*reference J S := by
  rw [reference,reference,← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [count_sdiff_eq hB]
  split_ifs with h
  · rw [h]
    simp
  · exact scale_sub (count_mono hB j) (Nat.pos_of_ne_zero h)

/-- The series in the case of a sum of probabilities less than one. -/
def series (p : ℕ) (q : ℝ) : ℝ := ∑' k : ℕ, (1+(k : ℝ))^p*q^k

theorem summable_series (p : ℕ) {q : ℝ} (h₀ : 0 ≤ q) (h₁ : q < 1) : Summable fun k : ℕ => (1+(k : ℝ))^p*q^k := by
  have h := summable_pow_mul_geometric_of_norm_lt_one p (r := q) (by rwa [Real.norm_eq_abs,abs_of_nonneg h₀])
  have h₂ : Summable fun k : ℕ => (2 : ℝ)^p*((k : ℝ)^p*q^k) := h.mul_left _
  refine Summable.of_norm_bounded_eventually_nat h₂ ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),← mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) p) (by positivity)

/-- The bound if the sum of the probabilities is less than one. -/
theorem mixed_le {r : κ → ℝ} (hr : ∀ j, 0 ≤ r j) {q : ℝ} (hq : ∑ j, r j ≤ q) (hq₁ : q < 1) (S : Finset ι) : ∑ B ∈ S.powerset, term J r S B ≤ series (2*Fintype.card κ) q*reference J S := by
  have hs : 0 ≤ ∑ j, r j := sum_nonneg fun j _ => hr j
  have hq₀ := hs.trans hq
  have b₁ : ∀ B ∈ S.powerset, term J r S B ≤ (#B-1)!*(1+(#B : ℝ))^(2*Fintype.card κ)*removal J r S B*(if #B = 0 then 0 else 1)*reference J S := by
    intro B hB
    have hB' := mem_powerset.mp hB
    unfold term
    by_cases h : B = ∅
    · simp [h]
    · have h' : #B ≠ 0 := fun h₀ => h (card_eq_zero.mp h₀)
      rw [ite_eq_right h,ite_eq_right h',mul_one,reference_eq_prod hB',removal]
      have b₂ : (∏ j, if count J S j = 0 then (1 : ℝ) else cost (count J S j) (count J B j)) ≤ (1+(#B : ℝ))^(2*Fintype.card κ) := by
        rw [pow_mul,← card_univ (α := κ),← prod_const]
        refine prod_le_prod₀ (fun j _ => ?_) fun j _ => ?_
        · split_ifs
          · exact zero_le_one
          · exact cost_nonneg _ _
        · split_ifs
          · exact one_le_pow₀ (by linarith [(Nat.cast_nonneg #B : (0 : ℝ) ≤ #B)])
          · refine (cost_le (count_mono hB' j)).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
            have : (count J B j : ℝ) ≤ #B := Nat.cast_le.mpr (count_le B j)
            linarith
      have p₁ : 0 ≤ ∏ i ∈ B, r (J i) := prod_nonneg fun _ _ => hr _
      have p₂ : 0 ≤ ∏ j, ((count J (S \ B) j)! : ℝ)/(count J S j)! := prod_nonneg fun _ _ => by positivity
      have p₃ := (reference_pos (J := J) S).le
      calc _ = ((#B-1)! : ℝ)*(∏ i ∈ B, r (J i))*(∏ j, ((count J (S \ B) j)! : ℝ)/(count J S j)!)*reference J S*(∏ j, if count J S j = 0 then (1 : ℝ) else cost (count J S j) (count J B j)) := by ring
        _ ≤ ((#B-1)! : ℝ)*(∏ i ∈ B, r (J i))*(∏ j, ((count J (S \ B) j)! : ℝ)/(count J S j)!)*reference J S*(1+(#B : ℝ))^(2*Fintype.card κ) := mul_le_mul_of_nonneg_left b₂ (by positivity)
        _ = _ := by ring
  refine (sum_le_sum b₁).trans ?_
  rw [← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (reference_pos S).le
  let g : ℕ → ℝ := fun k => (1+(k : ℝ))^(2*Fintype.card κ)*q^k
  have hg (k : ℕ) : 0 ≤ g k := by positivity
  have b₂ (k : ℕ) : ∑ B ∈ S.powersetCard k, ((#B-1)! : ℝ)*(1+(#B : ℝ))^(2*Fintype.card κ)*removal J r S B*(if #B = 0 then 0 else 1) ≤ g k := by
    by_cases hk : k = 0
    · rw [sum_eq_zero fun B hB => ?_]
      · exact hg k
      · rw [ite_eq_left ((mem_powersetCard.mp hB).2.trans hk),mul_zero]
    · have e : ∑ B ∈ S.powersetCard k, ((#B-1)! : ℝ)*(1+(#B : ℝ))^(2*Fintype.card κ)*removal J r S B*(if #B = 0 then 0 else 1) = (1+(k : ℝ))^(2*Fintype.card κ)*(((k-1)! : ℝ)*∑ B ∈ S.powersetCard k, removal J r S B) := by
        rw [mul_sum,mul_sum]
        refine sum_congr rfl fun B hB => ?_
        rw [(mem_powersetCard.mp hB).2,ite_eq_right hk]
        ring
      have h₁ : ((k-1)! : ℝ) ≤ k ! := Nat.cast_le.mpr (Nat.factorial_le (Nat.sub_le k 1))
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact ((mul_le_mul_of_nonneg_right h₁ (sum_nonneg fun B _ => removal_nonneg hr S B)).trans
          (factorial_le hr k S)).trans (pow_le_pow_left₀ hs hq k)
  rw [sum_powerset]
  exact (sum_le_sum fun k _ => b₂ k).trans ((summable_series _ hq₀ hq₁).sum_le_tsum _ fun k _ => hg k)

theorem sum_reciprocal_le (N : ℕ) : ∑ a ∈ range N, (((a : ℝ)+1)*((a : ℝ)+2))⁻¹ ≤ 1 := by
  have h (N : ℕ) : ∑ a ∈ range N, (((a : ℝ)+1)*((a : ℝ)+2))⁻¹ = 1-((N : ℝ)+1)⁻¹ := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ,ih]
      push_cast
      field_simp
      ring
  rw [h N]
  exact sub_le_self _ (by positivity)

theorem sum_square_le (N : ℕ) : ∑ a ∈ range N, (((a : ℝ)+1)^2)⁻¹ ≤ 2 := by
  have h : ∑ a ∈ range N, (((a : ℝ)+1)^2)⁻¹ ≤ ∑ a ∈ range N, 2*(((a : ℝ)+1)*((a : ℝ)+2))⁻¹ := by
    refine sum_le_sum fun a _ => ?_
    have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [← mul_sum] at h
  linarith [sum_reciprocal_le N]

/-- The sum over the sizes of the removed blocks. -/
theorem sum_cost_le (N : ℕ) : ∑ a ∈ range N, cost N (a+1)*(((a : ℝ)+1)*((a : ℝ)+2))⁻¹ ≤ 13 := by
  rcases N with _ | N
  · simp
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rw [sum_range_succ]
  have h₁ : cost (N+1) (N+1)*(((N : ℝ)+1)*((N : ℝ)+2))⁻¹ ≤ 1 := by
    rw [cost,ite_eq_left rfl,← div_eq_mul_inv,div_le_one (by positivity)]
    push_cast
    nlinarith
  have h₂ : ∀ a ∈ range N, cost (N+1) (a+1)*(((a : ℝ)+1)*((a : ℝ)+2))⁻¹ ≤ 4*(((a : ℝ)+1)*((a : ℝ)+2))⁻¹+4*((((N-1-a : ℕ) : ℝ)+1)^2)⁻¹ := by
    intro a ha
    have ha' := mem_range.mp ha
    have hd : (((N-1-a : ℕ) : ℝ)+1) = (N : ℝ)-a := by
      have : N-1-a+1+a = N := by lia
      have : ((N-1-a+1+a : ℕ) : ℝ) = N := by rw [this]
      push_cast at this ⊢
      linarith
    have ha₀ : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have hu : (0 : ℝ) < (N : ℝ)-a := sub_pos.mpr (Nat.cast_lt.mpr ha')
    rw [hd,cost,ite_eq_right (by lia : ¬a+1 = N+1)]
    push_cast
    rw [show (N : ℝ)+1-(a+1) = N-a by ring]
    have p₁ : 0 < ((a : ℝ)+1)*((a : ℝ)+2) := by positivity
    have p₂ : 0 < ((N : ℝ)-a)^2 := by positivity
    have key : ((N : ℝ)+1)^2 ≤ 4*((N : ℝ)-a)^2+4*(((a : ℝ)+1)*((a : ℝ)+2)) := by nlinarith [sq_nonneg ((N : ℝ)-a-(a+1))]
    calc ((N : ℝ)+1)^2/((N : ℝ)-a)^2*(((a : ℝ)+1)*((a : ℝ)+2))⁻¹ ≤ (4*((N : ℝ)-a)^2+4*(((a : ℝ)+1)*((a : ℝ)+2)))/((N : ℝ)-a)^2*(((a : ℝ)+1)*((a : ℝ)+2))⁻¹ := by gcongr
      _ = _ := by field_simp
  have h₃ : ∑ a ∈ range N, ((((N-1-a : ℕ) : ℝ)+1)^2)⁻¹ ≤ 2 := by
    rw [sum_range_reflect (fun a : ℕ => (((a : ℝ)+1)^2)⁻¹) N]
    exact sum_square_le N
  have h₄ := sum_le_sum h₂
  rw [sum_add_distrib,← mul_sum,← mul_sum] at h₄
  linarith [sum_reciprocal_le N]

/-- The bound if only the group j has a positive probability. -/
theorem pure_le {r : κ → ℝ} {j : κ} (hj : ∀ i, i ≠ j → r i = 0) (S : Finset ι) : ∑ B ∈ S.powerset, term J r S B ≤ (∑ a ∈ range (count J S j), cost (count J S j) (a+1)*((a : ℝ)+1)⁻¹*r j^(a+1))*reference J S := by
  set N := count J S j with hN
  let T := S.filter fun i => J i = j
  have hT : #T = N := rfl
  have e₁ : ∑ B ∈ S.powerset, term J r S B = ∑ B ∈ T.powerset, term J r S B := by
    refine (sum_subset (powerset_mono.mpr (filter_subset _ _)) fun B hB hB' => ?_).symm
    obtain ⟨i,hi,hi'⟩ := not_subset.mp fun h => hB' (mem_powerset.mpr h)
    have h₀ : J i ≠ j := fun h => hi' (mem_filter.mpr ⟨mem_powerset.mp hB hi,h⟩)
    rw [term,ite_eq_right (ne_empty_of_mem hi),prod_eq_zero hi (hj _ h₀),mul_zero,zero_mul]
  have e₂ (k : ℕ) : ∑ B ∈ T.powersetCard (k+1), term J r S B = if k < N then cost N (k+1)*((k : ℝ)+1)⁻¹*r j^(k+1)*reference J S else 0 := by
    split_ifs with hk
    · have h₁ : ∀ B ∈ T.powersetCard (k+1), term J r S B = (k ! : ℝ)*r j^(k+1)*(((N-(k+1))! : ℝ)/N !*cost N (k+1))*reference J S := by
        intro B hB
        obtain ⟨hBT,hBk⟩ := mem_powersetCard.mp hB
        have hBS : B ⊆ S := hBT.trans (filter_subset _ _)
        have hJ : ∀ i ∈ B, J i = j := fun i hi => (mem_filter.mp (hBT hi)).2
        have c₁ : count J B j = k+1 := by
          unfold count
          rw [filter_true_of_mem hJ,hBk]
        have c₂ : ∀ i, i ≠ j → count J B i = 0 := fun i hi => card_eq_zero.mpr (filter_eq_empty_iff.mpr fun x hx h => hi (h.symm.trans (hJ x hx)))
        have hBe : B ≠ ∅ := fun h => by simp [h] at hBk
        have e₃ : ∏ i ∈ B, r (J i) = r j^(k+1) := by rw [prod_congr rfl fun i hi => by rw [hJ i hi],prod_const,hBk]
        have e₄ : reference J (S \ B) = ((N-(k+1))! : ℝ)/N !*cost N (k+1)*reference J S := by
          rw [reference,reference,← mul_prod_erase univ _ (mem_univ j),
              ← mul_prod_erase univ (fun i => scale (count J S i)) (mem_univ j),count_sdiff_eq
                hBS,c₁,scale_sub (Nat.succ_le_of_lt hk) (Nat.zero_lt_of_lt hk)]
          have : ∏ i ∈ univ.erase j, scale (count J (S \ B) i) = ∏ i ∈ univ.erase j,
              scale (count J S i) :=
                prod_congr rfl fun i hi
                  => by rw [count_sdiff_eq hBS,c₂ i (ne_of_mem_erase hi),Nat.sub_zero]
          rw [this]
          ring
        rw [term,ite_eq_right hBe,e₃,e₄,hBk,Nat.add_sub_cancel]
        ring
      rw [sum_congr rfl h₁,sum_const,card_powersetCard,hT,nsmul_eq_mul]
      have h₂ : (N.choose (k+1) : ℝ)*((k ! : ℝ)*(((N-(k+1))! : ℝ)/N !)) = ((k : ℝ)+1)⁻¹ := by
        rw [Nat.cast_choose ℝ (Nat.succ_le_of_lt hk),Nat.factorial_succ]
        have h₃ : (N ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h₄ : ((N-(k+1))! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h₅ : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        push_cast
        field_simp
      calc _ = (N.choose (k+1) : ℝ)*((k ! : ℝ)*(((N-(k+1))! : ℝ)/N !))*(r j^(k+1)*cost N (k+1)*reference J S) := by ring
        _ = _ := by rw [h₂]; ring
    · rw [powersetCard_eq_empty.mpr (by lia),sum_empty]
  rw [e₁,sum_powerset,sum_range_succ',hT,sum_mul]
  have e₅ : ∑ B ∈ T.powersetCard 0, term J r S B = 0 := by rw [powersetCard_zero,sum_singleton,term,ite_eq_left rfl]
  rw [e₅,add_zero]
  exact (sum_congr rfl fun k hk => (e₂ k).trans (ite_eq_left (mem_range.mp hk))).le

end NonparametricBayes.GroupBounds
end
