/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.SpeciesSampling.LabeledPartition

/-! # Kingman's representation of exchangeable partitions
An infinite exchangeable random partition is a sequence of exchangeable random partitions of the first `n` numbers that are consistent with each other almost surely. On a probability space with independent labels, independent of the partitions, there are a random probability measure and a sequence of variables whose ties are the blocks. Given the measure, the variables are independent with this law. The ranked block sizes, divided by `n`, converge almost surely to the ranked masses of the atoms. Ghosal and van der Vaart (2017), Definition 14.6 and Theorem 14.7, pp. 439–440. The labels may have any law without atoms on any standard Borel space.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology Classical
namespace NonparametricBayes.RandomPartition

/-- Leaving out the largest number of each partition gives the previous partition. -/
def Consistent (q : ∀ n, Setoid (Fin n)) : Prop := ∀ n, Setoid.comap Fin.castSucc (q (n+1)) = q n

theorem Consistent.trans_le_iff_rel {q : ∀ n, Setoid (Fin n)} (h : Consistent q) {m n i j : ℕ}
    (hmn : m ≤ n) (hi : i < m) (hj : j < m) :
    q n ⟨i,hi.trans_le hmn⟩ ⟨j,hj.trans_le hmn⟩ ↔ q m ⟨i,hi⟩ ⟨j,hj⟩ := by
  induction n,hmn using Nat.le_induction with
  | base => exact Iff.rfl
  | succ n hn ih =>
    rw [← ih]
    conv_rhs => rw [← h n]
    exact Iff.rfl

/-- The partition of all numbers which a consistent sequence of partitions determines. -/
def joinPartitions (q : ∀ n, Setoid (Fin n)) : Setoid ℕ :=
  if h : Consistent q then
    { r := fun i j => ∃ n, ∃ hi : i < n, ∃ hj : j < n, q n ⟨i,hi⟩ ⟨j,hj⟩
      iseqv := {
        refl := fun i => ⟨i+1,i.lt_succ_self,i.lt_succ_self,(q (i+1)).refl _⟩
        symm := fun ⟨n,hi,hj,hr⟩ => ⟨n,hj,hi,(q n).symm hr⟩
        trans := fun ⟨m,hi,hj,hr⟩ ⟨n,hj',hk,hr'⟩ =>
          ⟨max m n,hi.trans_le (le_max_left _ _),hk.trans_le (le_max_right _ _),
            (q (max m n)).trans ((h.trans_le_iff_rel (le_max_left m n) hi hj).mpr hr)
              ((h.trans_le_iff_rel (le_max_right m n) hj' hk).mpr hr')⟩ } }
  else ⊤

theorem restrictPartition_eq {q : ∀ n, Setoid (Fin n)} (h : Consistent q) (n : ℕ) :
    restrictPartition n (joinPartitions q) = q n := by
  refine Setoid.ext fun i j => ?_
  rw [restrictPartition,Setoid.comap_rel,joinPartitions,dite_eq_left h]
  constructor
  · rintro ⟨m,hi,hj,hr⟩
    exact (h.trans_le_iff_rel (le_max_left n m) i.2 j.2).mp
        ((h.trans_le_iff_rel (le_max_right n m) hi hj).mpr hr)
  · exact fun hr => ⟨n,i.2,j.2,hr⟩

theorem measurableSet_consistent : MeasurableSet {q : ∀ n, Setoid (Fin n) | Consistent q} := by
  have h : {q : ∀ n, Setoid (Fin n) | Consistent q} = ⋂ n, {q | Setoid.comap Fin.castSucc (q (n+1)) = q n} := by
    ext q
    exact (mem_iInter (s := fun n => {q : ∀ n, Setoid (Fin n) | Setoid.comap Fin.castSucc (q (n+1)) = q n})).symm
  rw [h]
  refine .iInter fun n => ?_
  have h₁ : Measurable (Setoid.comap Fin.castSucc : Setoid (Fin (n+1)) → Setoid (Fin n)) := .of_discrete
  exact measurableSet_eq_fun (h₁.comp (measurable_pi_apply (n+1))) (measurable_pi_apply n)

theorem measurable_joinPartitions : Measurable joinPartitions := by
  refine measurable_partition fun i j => ?_
  have h : {q | joinPartitions q i j} = ({q | Consistent q} ∩ ⋃ n, ⋃ hi : i < n, ⋃ hj : j < n, {q | q n ⟨i,hi⟩ ⟨j,hj⟩}) ∪ {q | Consistent q}ᶜ := by
    ext q
    by_cases hq : Consistent q
    · have e : joinPartitions q i j ↔ ∃ n, ∃ hi : i < n, ∃ hj : j < n, q n ⟨i,hi⟩ ⟨j,hj⟩ := by
        rw [joinPartitions,dite_eq_left hq]
        exact Iff.rfl
      simp only [mem_union,mem_inter_iff,mem_iUnion,mem_compl_iff,mem_ofPred_eq,hq,true_and,not_true_eq_false,or_false]
      exact e
    · have e : joinPartitions q i j := by
        rw [joinPartitions,dite_eq_right hq]
        trivial
      simp only [mem_union,mem_compl_iff,mem_ofPred_eq,hq,not_false_eq_true,or_true,iff_true]
      exact e
  rw [h]
  refine (measurableSet_consistent.inter (.iUnion fun n => .iUnion fun hi => .iUnion fun hj => ?_)).union measurableSet_consistent.compl
  have h₁ : Measurable fun q : ∀ n, Setoid (Fin n) => q n := measurable_pi_apply n
  exact h₁ (measurableSet_setOf_rel (⟨i,hi⟩ : Fin n) ⟨j,hj⟩)

/-- Definition 14.6. An infinite exchangeable partition consists of exchangeable random partitions of the first `n` numbers, for all `n`, that are consistent almost surely. -/
structure IsInfinitePartition {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) (p : ∀ n, Ω → Setoid (Fin n)) : Prop where
  measurable : ∀ n, Measurable (p n)
  exchangeable : ∀ n, IsExchangeable (Q.map (p n))
  consistent : ∀ᵐ ω ∂Q, Consistent fun n => p n ω

/-- One function of the block sizes gives the probabilities of the partitions for all `n`. This is the exchangeable partition probability function of Definition 14.6. -/
theorem IsInfinitePartition.exists_partition_function {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {p : ∀ n, Ω → Setoid (Fin n)}
    (h : IsInfinitePartition Q p) : ∃ f : Multiset ℕ → ℝ≥0∞, (∀ m, f m ≤ 1) ∧ ∀ n s, Q.map (p n) {s} = f (blockType s) := by
  have hP (n : ℕ) : IsProbabilityMeasure (Q.map (p n)) := (Measure.isProbabilityMeasure_map_iff (h.measurable n).aemeasurable).mpr inferInstance
  choose f hf₁ hf using fun n => RandomPartition.exists_partition_function (h.exchangeable n)
  refine ⟨fun m => f m.sum m,fun m => hf₁ _ m,fun n s => ?_⟩
  have h₁ : (blockType s).sum = n := (blockType_sum s).trans (Fintype.card_fin n)
  rw [hf n s]
  exact congrArg (fun k => f k (blockType s)) h₁.symm

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]

/-- The ranked block sizes of the ties of a finite sample, divided by the sample size, are the ranked frequencies of its values. -/
theorem ranked_blocks_eq (x : ℕ → S) (N : ℕ) (r : Setoid (Fin (N+1)))
    (h : ∀ i j : Fin (N+1), r i j ↔ x i = x j) (j : ℕ) :
    RankedMasses.ranked (fun q => (blockSize r q : ℝ)) j/((N+1 : ℕ) : ℝ) =
      RankedMasses.ranked (fun s => (Exchangeable.pointAverage N x : Measure S).real {s}) j := by
  have hN : (0 : ℝ) < ((N+1 : ℕ) : ℝ) := Nat.cast_pos.mpr N.succ_pos
  let e : Quotient r → S := Quotient.lift (fun i : Fin (N+1) => x i) fun i j hr => (h i j).mp hr
  have he : Function.Injective e := by
    rintro ⟨i⟩ ⟨k⟩ hk
    exact Quotient.sound ((h i k).mpr hk)
  have hs (s : S) : (Exchangeable.pointAverage N x : Measure S).real {s} = ((N+1 : ℕ) : ℝ)⁻¹*(Finset.univ.filter fun i : Fin (N+1) => x i = s).card := by
    rw [Exchangeable.measureReal_pointAverage_eq_empirical (measurableSet_singleton s),
        BridgeLimit.empirical,Finset.card_filter,Nat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : x i = s
    · rw [ite_eq_left hi]
      exact (indicator_of_mem (s := ({s} : Set S)) (a := x i) hi _).trans Nat.cast_one.symm
    · rw [ite_eq_right hi]
      exact (indicator_of_notMem (s := ({s} : Set S)) (a := x i) hi _).trans Nat.cast_zero.symm
  have h₁ :=
      RankedMasses.ranked_embedding_eq (C := 1) he
        (v := fun s => (Exchangeable.pointAverage N x : Measure S).real {s})
    (fun _ => measureReal_nonneg) (fun _ => measureReal_le_one) (fun s hn => by
      have h₂ : (Finset.univ.filter fun i : Fin (N+1) => x i = s) = ∅ := Finset.filter_eq_empty_iff.mpr fun i _ hi => hn ⟨Quotient.mk r i,hi⟩
      rw [hs,h₂,Finset.card_empty,Nat.cast_zero,mul_zero]) j
  have h₂ : (fun s => (Exchangeable.pointAverage N x : Measure S).real {s}) ∘ e = fun q => ((N+1 : ℕ) : ℝ)⁻¹*blockSize r q := by
    funext q
    rw [Function.comp_apply,hs]
    congr 2
    rw [blockSize,Nat.card_eq_fintype_card,Fintype.card_subtype]
    congr 1
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact (he.eq_iff (a := Quotient.mk r i) (b := q))
  have h₃ (q : Quotient r) : (blockSize r q : ℝ) ≤ ((N+1 : ℕ) : ℝ) := by
    refine Nat.cast_le.mpr ?_
    rw [blockSize]
    exact (Finite.card_subtype_le _).trans_eq (Nat.card_fin _)
  rw [← h₁,h₂,RankedMasses.ranked_smul (inv_pos.mpr hN) (fun q => Nat.cast_nonneg _) h₃,div_eq_inv_mul]

theorem measurable_frequencies (N j : ℕ) :
    Measurable fun x : ℕ → S => RankedMasses.ranked (fun s => (Exchangeable.pointAverage N x : Measure S).real {s}) j := by
  let r (x : ℕ → S) : Setoid (Fin (N+1)) := Setoid.ker fun i : Fin (N+1) => x i
  have hr : Measurable r := measurable_partition fun a b => measurableSet_eq_fun (measurable_pi_apply a.val) (measurable_pi_apply b.val)
  have h₁ : Measurable fun r : Setoid (Fin (N+1)) => RankedMasses.ranked (fun q => (blockSize r q : ℝ)) j/((N+1 : ℕ) : ℝ) := .of_discrete
  have h₂ : (fun x : ℕ → S => RankedMasses.ranked (fun s => (Exchangeable.pointAverage N x : Measure S).real {s}) j) =
      (fun r : Setoid (Fin (N+1)) => RankedMasses.ranked (fun q => (blockSize r q : ℝ)) j/((N+1 : ℕ) : ℝ)) ∘ r :=
    funext fun x => (ranked_blocks_eq x N (r x) (fun _ _ => Iff.rfl) j).symm
  rw [h₂]
  exact h₁.comp hr

/-- The ranked masses of the atoms are measurable functions of the probability measure. -/
theorem measurable_rankedAtoms (j : ℕ) : Measurable fun P : ProbabilityMeasure S => RankedMasses.ranked (fun s => (P : Measure S).real {s}) j := by
  let L (x : ℕ → S) : ℝ≥0∞ := limsup (fun N => ENNReal.ofReal (RankedMasses.ranked (fun s => (Exchangeable.pointAverage N x : Measure S).real {s}) j)) atTop
  have hL : Measurable L := .limsup fun N => (measurable_frequencies N j).ennreal_ofReal
  have h : (fun P : ProbabilityMeasure S => RankedMasses.ranked (fun s => (P : Measure S).real {s}) j) =
      fun P => (∫⁻ x, L x ∂independentKernel (fun _ : ℕ => sampleOnce S) P).toReal := by
    funext P
    have h₁ : ∀ᵐ x ∂independentKernel (fun _ : ℕ => sampleOnce S) P, L x = ENNReal.ofReal (RankedMasses.ranked (fun s => (P : Measure S).real {s}) j) := by
      have h₂ := Exchangeable.ae_tendsto_ranked (P : Measure S)
      filter_upwards [h₂] with x hx
      exact ((ENNReal.continuous_ofReal.tendsto _).comp (hx j)).limsup_eq
    rw [lintegral_congr_ae h₁,lintegral_const,measure_univ,mul_one,ENNReal.toReal_ofReal (RankedMasses.ranked_nonneg (fun _ => measureReal_nonneg) j)]
  rw [h]
  exact hL.lintegral_kernel.ennreal_toReal

/-- Kingman's representation, Theorem 14.7. Let the partitions `p n` of the first `n` numbers form an infinite exchangeable partition. Let the labels `ξ` be independent of them, and independent with a common law without atoms. Then there are a random probability measure `P` and a sequence `X` such that the variables `X i` are independent with law `P` given `P`, the ties of the first `n` variables are the blocks of `p n`, and the ranked block sizes divided by `n` converge to the ranked masses of the atoms of `P`. -/
theorem kingman_representation {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {p : ∀ n, Ω → Setoid (Fin n)}
    (h : IsInfinitePartition Q p)
    {G : Measure S} [IsProbabilityMeasure G] [NullSingletonClass G] {ξ : ℕ → Ω → S} (hξ : ∀ i, MeasurePreserving (ξ i) Q G) (hi : iIndepFun ξ Q)
    (hind : IndepFun (fun ω n => p n ω) (fun ω i => ξ i ω) Q) :
    ∃ (P : Ω → ProbabilityMeasure S) (X : ℕ → Ω → S), Measurable P ∧ (∀ i, Measurable (X i)) ∧
      Q.map (fun ω => (P ω,fun i => X i ω)) = Exchangeable.jointLaw (Q.map P) ∧
      (∀ᵐ ω ∂Q, ∀ n (i j : Fin n), p n ω i j ↔ X i ω = X j ω) ∧
      ∀ᵐ ω ∂Q, ∀ j, Tendsto (fun n : ℕ => RankedMasses.ranked (fun q => (blockSize (p n ω) q : ℝ)) j/n) atTop
        (𝓝 (RankedMasses.ranked (fun s => (P ω : Measure S).real {s}) j)) := by
  obtain ⟨hp,he,hc⟩ := h
  let s (ω : Ω) : Setoid ℕ := joinPartitions fun n => p n ω
  have hp' : Measurable fun ω n => p n ω := Measurable.of_eval hp
  have hs : Measurable s := measurable_joinPartitions.comp hp'
  let ζ (ω : Ω) (i : ℕ) : S := ξ i ω
  have hζ : Measurable ζ := Measurable.of_eval fun i => (hξ i).measurable
  have hζl : Q.map ζ = Measure.infinitePi fun _ : ℕ => G := by
    have h := (iIndepFun_iff_map_fun_eq_infinitePi_map fun i => (hξ i).measurable).mp hi
    exact h.trans (congrArg Measure.infinitePi (funext fun i => (hξ i).map_eq))
  have hsζ : Q.map (fun ω => (s ω,ζ ω)) = (Q.map s).prod (Measure.infinitePi fun _ : ℕ => G) := by
    have h : IndepFun s ζ Q := hind.comp measurable_joinPartitions measurable_id
    rw [← hζl]
    exact (indepFun_iff_map_prod_eq_prod_map_map hs.aemeasurable hζ.aemeasurable).mp h
  have : IsProbabilityMeasure (Q.map s) := (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
  have hr (n : ℕ) : IsExchangeable ((Q.map s).map (restrictPartition n)) := by
    have h : (Q.map s).map (restrictPartition n) = Q.map (p n) := by
      rw [Measure.map_map (measurable_restrictPartition n) hs]
      refine Measure.map_congr ?_
      filter_upwards [hc] with ω hω
      exact restrictPartition_eq hω n
    rw [h]
    exact he n
  let Y (ω : Ω) : ℕ → S := labelBlocks (s ω,ζ ω)
  have hsm : Measurable fun ω => (s ω,ζ ω) := hs.prodMk hζ
  have hY : Measurable Y := measurable_labelBlocks.comp hsm
  have hYl : Q.map Y = ((Q.map s).prod (Measure.infinitePi fun _ : ℕ => G)).map labelBlocks := by
    rw [← hsζ,Measure.map_map measurable_labelBlocks hsm]
    rfl
  have : IsProbabilityMeasure (Q.map Y) := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  obtain ⟨T,hT,h⟩ :=
      Exchangeable.exists_de_finetti (μ := Q.map Y) (by rw [hYl]; exact labels_exchangeable G hr)
  have hT₁ : Measurable fun x : ℕ → S => (T x,x) := hT.prodMk measurable_id
  have hl : Q.map (fun ω => (T (Y ω),Y ω)) = Exchangeable.jointLaw (Q.map fun ω => T (Y ω)) := by
    rw [Measure.map_map hT₁ hY,Measure.map_map hT hY] at h
    exact h
  have ht : ∀ᵐ ω ∂Q, ∀ n (i j : Fin n), p n ω i j ↔ Y ω i = Y ω j := by
    have h₁ := ae_labelBlocks_eq_iff_rel G
    rw [← hζl] at h₁
    filter_upwards [hc,ae_of_ae_map hζ.aemeasurable h₁] with ω hω h₁ n i j
    rw [h₁ (s ω) i j]
    conv_lhs => rw [← restrictPartition_eq hω n]
    exact Iff.rfl
  refine ⟨fun ω => T (Y ω),fun i ω => Y ω i,hT.comp hY,fun i => (measurable_pi_apply i).comp hY,hl,ht,?_⟩
  have hf : ∀ᵐ z ∂Exchangeable.jointLaw (Q.map fun ω => T (Y ω)), ∀ j,
      Tendsto (fun N => RankedMasses.ranked (fun s => (Exchangeable.pointAverage N z.2 : Measure S).real {s}) j) atTop (𝓝 (RankedMasses.ranked (fun s => (z.1 : Measure S).real {s}) j)) := by
    refine ae_all_iff.mpr fun j => ?_
    refine Exchangeable.ae_jointLaw (measurableSet_tendsto_fun (fun N => (measurable_frequencies N j).comp measurable_snd) ((measurable_rankedAtoms j).comp measurable_fst)) fun P => ?_
    filter_upwards [Exchangeable.ae_tendsto_ranked (P : Measure S)] with x hx
    exact hx j
  rw [← hl] at hf
  have hm : Measurable fun ω => (T (Y ω),Y ω) := hT₁.comp hY
  filter_upwards [ae_of_ae_map hm.aemeasurable hf,ht] with ω hω ht j
  refine (tendsto_add_atTop_iff_nat 1).mp ((hω j).congr fun N => ?_)
  exact (ranked_blocks_eq (Y ω) N (p (N+1) ω) (ht (N+1)) j).symm

end NonparametricBayes.RandomPartition
