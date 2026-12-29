/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.SpeciesSampling.BlockCounts
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-! # Exchangeable partitions and the sampling formula
A random partition is exchangeable if its law is invariant under permutations of the points. Equivalently, the probability of each partition depends only on the block sizes. The probabilities of the block sizes and of the number of blocks follow by counting. The set of points is an arbitrary finite set. Ghosal and van der Vaart (2017), Definition 14.1 and Proposition 14.5, pp. 438–439.
-/
@[expose] public section
noncomputable section
open MeasureTheory Finset Nat
open scoped Classical ENNReal
namespace NonparametricBayes.RandomPartition

/-- A partition is observed through the pairs of points that lie in the same block. -/
scoped instance measurableSpace_partitions {α : Type*} : MeasurableSpace (Setoid α) := MeasurableSpace.comap (fun s a b => s a b) inferInstance

theorem measurableSet_setOf_rel {α : Type*} (a b : α) : MeasurableSet {s : Setoid α | s a b} := by
  have h : Measurable fun s : Setoid α => s a b := (measurable_pi_apply b).comp ((measurable_pi_apply a).comp (comap_measurable fun (s : Setoid α) a b => s a b))
  exact measurableSet_setOfPred.mpr h

theorem measurable_partition {Ω α : Type*} [MeasurableSpace Ω] {f : Ω → Setoid α} (h : ∀ a b, MeasurableSet {ω | f ω a b}) : Measurable f := by
  refine measurable_comap_iff.mpr ?_
  exact Measurable.of_eval fun a => Measurable.of_eval fun b => measurableSet_setOfPred.mp (h a b)

variable {α : Type*} [Fintype α]

scoped instance measurableSingletonClass_setoid : MeasurableSingletonClass (Setoid α) :=
    ⟨fun s => by
  have h : ({s} : Set (Setoid α)) = ⋂ a, ⋂ b, {r : Setoid α | r a b ↔ s a b} := by
    ext r
    simp only [Set.mem_singleton_iff,Set.mem_iInter]
    exact ⟨fun h a b => by rw [h]; exact Iff.rfl,fun h => Setoid.ext h⟩
  rw [h]
  refine .iInter fun a => .iInter fun b => ?_
  by_cases k : s a b
  · simpa only [k,iff_true] using measurableSet_setOf_rel a b
  · simp only [k,iff_false]
    exact (measurableSet_setOf_rel a b).compl⟩

/-- A random partition of a finite set is exchangeable if its law is invariant under permutations of the points. -/
def IsExchangeable (μ : Measure (Setoid α)) : Prop := ∀ σ : Equiv.Perm α, μ.map (Setoid.comap σ) = μ

theorem blockType_comap_eq (s : Setoid α) (σ : Equiv.Perm α) : blockType (Setoid.comap σ s) =
    blockType s := by
  let e : Quotient (Setoid.comap σ s) ≃ Quotient s := Quotient.congr σ fun _ _ => Iff.rfl
  have h (q : Quotient (Setoid.comap σ s)) : blockSize (Setoid.comap σ s) q = blockSize s (e q) := by
    refine Nat.card_congr (σ.subtypeEquiv fun a => ?_)
    exact (e.injective.eq_iff (a := Quotient.mk _ a) (b := q)).symm
  rw [blockType,blockType,← map_univ_equiv e,Finset.map_val,Multiset.map_map]
  exact Multiset.map_congr rfl fun q _ => h q

/-- Two partitions with the same block sizes differ by a permutation of the points. -/
theorem exists_permutation_eq {r s : Setoid α} (h : blockType r = blockType s) : ∃ σ : Equiv.Perm α,
    Setoid.comap σ s = r := by
  obtain ⟨e,he⟩ := exists_matching_eq (f := blockSize r) (g := blockSize s) fun c => by
    rw [← count_map_univ,← count_map_univ]
    exact congrArg (Multiset.count c) h
  obtain ⟨σ,hσ⟩ :=
      exists_matching_eq (f := fun a => e (Quotient.mk r a)) (g := Quotient.mk s) fun q => by
    have h₁ := congrFun he (e.symm q)
    simp only [Function.comp_apply,Equiv.apply_symm_apply] at h₁
    exact (Nat.card_congr (Equiv.subtypeEquivRight fun a => (Equiv.eq_symm_apply e).symm)).trans h₁.symm
  refine ⟨σ,Setoid.ext fun a b => ?_⟩
  have k (a : α) : Quotient.mk s (σ a) = e (Quotient.mk r a) := congrFun hσ a
  rw [Setoid.comap_rel]
  have h₁ : Quotient.mk s (σ a) = Quotient.mk s (σ b) ↔ Quotient.mk r a = Quotient.mk r b := by rw [k,k,e.injective.eq_iff]
  exact Quotient.eq.symm.trans (h₁.trans Quotient.eq)

/-- Definition 14.1. A random partition is exchangeable if and only if the probability of a partition is a function of the block sizes. This function is the exchangeable partition probability function. -/
theorem exchangeable_iff (μ : Measure (Setoid α)) :
    IsExchangeable μ ↔ ∃ p : Multiset ℕ → ℝ≥0∞, ∀ s, μ {s} = p (blockType s) := by
  have hm (σ : Equiv.Perm α) : Measurable (Setoid.comap σ : Setoid α → Setoid α) := .of_discrete
  have hp (σ : Equiv.Perm α) (s : Setoid α) : (Setoid.comap σ : Setoid α → Setoid α) ⁻¹' {Setoid.comap σ s} = {s} := by
    ext r
    refine ⟨fun h => Setoid.ext fun a b => ?_,fun h => congrArg _ h⟩
    have h₁ := iff_of_eq (congrArg (fun r : Setoid α => r (σ.symm a) (σ.symm b)) (show Setoid.comap σ r = Setoid.comap σ s from h))
    simpa only [Setoid.comap_rel,Equiv.apply_symm_apply] using h₁
  constructor
  · intro h
    refine ⟨fun m => if hs : ∃ s : Setoid α, blockType s = m then μ {hs.choose} else 0,fun s => ?_⟩
    have hs : ∃ r : Setoid α, blockType r = blockType s := ⟨s,rfl⟩
    beta_reduce
    rw [dite_eq_left hs]
    obtain ⟨σ,hσ⟩ := exists_permutation_eq hs.choose_spec
    rw [← hσ]
    conv_rhs => rw [← h σ]
    rw [Measure.map_apply (hm σ) (measurableSet_singleton _),hp]
  · rintro ⟨p,h⟩ σ
    refine Measure.ext_of_singleton fun s => ?_
    have hs : Setoid.comap σ (Setoid.comap σ.symm s) = s := Setoid.ext fun a b => by
      simp only [Setoid.comap_rel,Equiv.symm_apply_apply]
    rw [← hs,Measure.map_apply (hm σ) (measurableSet_singleton _),hp,h,h]
    simp only [blockType_comap_eq]

theorem measure_eq_sum (μ : Measure (Setoid α)) (q : Setoid α → Prop) [DecidablePred q] : μ {s | q s} = ∑ s, if q s then μ {s} else 0 := by
  rw [← sum_filter,← coe_filter_univ,← sum_measure_singleton]

theorem card_filter_partitions {β : Type*} [Fintype β] (q : β → Prop) : Nat.card {x // q x} = #(univ.filter q) := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]

/-- For a random partition with a probability law, the partition probability function can be chosen with values at most one, as in Definition 14.1. -/
theorem exists_partition_function {μ : Measure (Setoid α)} [IsProbabilityMeasure μ] (h : IsExchangeable μ) :
    ∃ p : Multiset ℕ → ℝ≥0∞, (∀ m, p m ≤ 1) ∧ ∀ s, μ {s} = p (blockType s) := by
  obtain ⟨p,hp⟩ := (exchangeable_iff μ).mp h
  exact ⟨fun m => min (p m) 1,fun _ => min_le_right _ _,fun s => (hp s).trans (min_eq_left ((hp s).symm.trans_le prob_le_one)).symm⟩

/-- Proposition 14.5, first formula. The probability of given block sizes is the number of such partitions times the probability of one of them. The block sizes form a multiset `m`. If `m i` is the number of blocks of size `i`, the denominator is the product of the numbers `(m i)! * (i !)^(m i)`. -/
theorem sampling_formula {μ : Measure (Setoid α)} {p : Multiset ℕ → ℝ≥0∞} (h : ∀ s, μ {s} = p (blockType s)) {m : Multiset ℕ}
    (h₀ : 0 ∉ m) (hm : m.sum = Fintype.card α) :
    μ {s | blockType s = m} = (Fintype.card α)!/((m.map factorial).prod*∏ c ∈ m.toFinset, (m.count c)! : ℕ)*p m := by
  have hd : ((m.map factorial).prod*∏ c ∈ m.toFinset, (m.count c)! : ℕ) ≠ 0 := by
    refine Nat.mul_ne_zero (Multiset.prod_ne_zero fun hx => ?_) (prod_ne_zero_iff.mpr fun _ _ => factorial_ne_zero _)
    obtain ⟨c,_,hc⟩ := Multiset.mem_map.mp hx
    exact factorial_ne_zero c hc
  rw [measure_eq_sum,← card_blockType (α := α) h₀ hm,Nat.cast_mul,ENNReal.mul_div_cancel_right (Nat.cast_ne_zero.mpr hd) (ENNReal.natCast_ne_top _),
    ← sum_filter,sum_congr rfl fun s hs => (h s).trans (congrArg p (mem_filter.mp hs).2),sum_const,nsmul_eq_mul,Nat.card_eq_fintype_card,Fintype.card_subtype]

theorem card_multinomial {k : ℕ} {ν : Fin k → ℕ} (h : ∑ i, ν i = Fintype.card α) :
    Nat.card {f : α → Fin k // ∀ i, Nat.card {a // f a = i} = ν i} = Nat.multinomial univ ν := by
  have h₁ := card_labelings (α := α) h
  rw [← h,← Nat.multinomial_spec univ ν,mul_comm] at h₁
  exact Nat.eq_of_mul_eq_mul_left (prod_pos fun _ _ => factorial_pos _) h₁

/-- Proposition 14.5, second formula. The probability of `k` blocks is a sum over the compositions with `k` terms. -/
theorem blocks_eq {μ : Measure (Setoid α)} {p : Multiset ℕ → ℝ≥0∞}
    (h : ∀ s, μ {s} = p (blockType s)) (k : ℕ) :
    μ {s | Nat.card (Quotient s) = k} =
      ∑ ν ∈ (piAntidiag univ (Fintype.card α)).filter fun ν : Fin k → ℕ => ∀ i, 0 < ν i, (k ! : ℝ≥0∞)⁻¹*Nat.multinomial univ ν*p (univ.val.map ν) := by
  let S := (piAntidiag univ (Fintype.card α)).filter fun ν : Fin k → ℕ => ∀ i, 0 < ν i
  have h₁ (s : Setoid α) : ∑ ν ∈ S, Nat.card {f : α → Fin k // (∀ i, Nat.card {a // f a = i} = ν i) ∧ Setoid.ker f = s} =
      if Nat.card (Quotient s) = k then k ! else 0 := by
    have h₂ := card_surjective_labelings (ι := Fin k) s
    simp only [Fintype.card_fin,← Nat.card_eq_fintype_card (α := Quotient s)] at h₂
    rw [← h₂]
    rw [card_filter_partitions,sum_congr rfl fun ν _ => card_filter_partitions _]
    have hd : Set.PairwiseDisjoint (S : Set (Fin k → ℕ)) fun ν => univ.filter fun f : α → Fin k => (∀ i, Nat.card {a // f a = i} = ν i) ∧ Setoid.ker f = s := by
      intro ν _ ρ _ hne
      exact disjoint_filter.mpr fun f _ h₁ h₂ => hne (funext fun i => (h₁.1 i).symm.trans (h₂.1 i))
    refine Eq.trans (sum_congr rfl fun ν _ => by congr!) ((card_biUnion hd).symm.trans ?_)
    congr 1
    ext f
    simp only [mem_biUnion,mem_filter,mem_univ,true_and,S,mem_piAntidiag]
    constructor
    · rintro ⟨ν,⟨_,hν⟩,hf,hs⟩
      refine ⟨fun i => ?_,hs⟩
      obtain ⟨⟨a⟩,_⟩ := Nat.card_pos_iff.mp ((hν i).trans_eq (hf i).symm)
      exact ⟨a.1,a.2⟩
    · rintro ⟨hf,hs⟩
      refine ⟨fun i => Nat.card {a // f a = i},⟨⟨?_,fun _ _ => trivial⟩,fun i => ?_⟩,fun _ => rfl,hs⟩
      · rw [← Nat.card_sigma,← Nat.card_eq_fintype_card]
        exact Nat.card_congr (Equiv.sigmaFiberEquiv f)
      · obtain ⟨a,ha⟩ := hf i
        exact Nat.card_pos_iff.mpr ⟨⟨⟨a,ha⟩⟩,inferInstance⟩
  have h₂ (ν : Fin k → ℕ) (hν : ν ∈ S) : (Nat.multinomial univ ν : ℝ≥0∞)*p (univ.val.map ν) =
      ∑ s : Setoid α, (Nat.card {f : α → Fin k // (∀ i, Nat.card {a // f a = i} = ν i) ∧ Setoid.ker f = s} : ℝ≥0∞)*μ {s} := by
    obtain ⟨hν₁,hν₂⟩ := mem_filter.mp hν
    have e : Nat.multinomial univ ν = ∑ s : Setoid α, Nat.card {f : α → Fin k // (∀ i, Nat.card {a // f a = i} = ν i) ∧ Setoid.ker f = s} := by
      rw [← card_multinomial (mem_piAntidiag.mp hν₁).1,← Nat.card_sigma]
      exact Nat.card_congr
        { toFun := fun f => ⟨Setoid.ker f.1,⟨f.1,f.2,rfl⟩⟩
          invFun := fun p => ⟨p.2.1,p.2.2.1⟩
          left_inv := fun _ => rfl
          right_inv := by rintro ⟨s,⟨f,hf,rfl⟩⟩; rfl }
    rw [e,Nat.cast_sum,sum_mul]
    refine sum_congr rfl fun s _ => ?_
    rw [card_sized_labelings s hν₂,h]
    split_ifs with hs
    · rw [hs]
    · rw [Nat.cast_zero,zero_mul,zero_mul]
  have hk : (k ! : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (factorial_ne_zero k)
  calc
    _ = ∑ s : Setoid α, (k ! : ℝ≥0∞)⁻¹*((if Nat.card (Quotient s) = k then k ! else 0 : ℕ)*μ {s}) := by
      rw [measure_eq_sum]
      refine sum_congr rfl fun s _ => ?_
      split_ifs
      · rw [← mul_assoc,ENNReal.inv_mul_cancel hk (ENNReal.natCast_ne_top _),one_mul]
      · rw [Nat.cast_zero,zero_mul,mul_zero]
    _ = ∑ s : Setoid α, ∑ ν ∈ S, (k ! : ℝ≥0∞)⁻¹*((Nat.card {f : α → Fin k // (∀ i, Nat.card {a // f a = i} = ν i) ∧ Setoid.ker f = s} : ℝ≥0∞)*μ {s}) := by
      refine sum_congr rfl fun s _ => ?_
      rw [← h₁,Nat.cast_sum,sum_mul,mul_sum]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun ν hν => ?_
      rw [← mul_sum,← h₂ ν hν,mul_assoc]

end NonparametricBayes.RandomPartition
