/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.NeutralConjugacy
public import Mathlib.Data.Finset.Sort

/-! # Neutral to the right laws and partitions
GV (2017), Definition 13.7, p. 404, and Theorem 13.15, p. 409. The definition asks that the ratios S(t_j)/S(t_{j-1}) are independent for every partition 0 = t_0 ≤ t_1 < ... < t_k. The book does not say what a ratio means if S(t_{j-1}) = 0. Here the ratio of the survival probabilities is 0/0 = 0, so that the relative increment, one minus the ratio, is 1. With this convention, the definition is the same as the independence of the past and the future together with a zero-one law: for every t, S(t) = 0 has probability zero or one. The posterior keeps both properties, so the conjugacy theorem holds for this form of the definition. If S(t) = 0 has a probability strictly between zero and one, then `NeutralRight.Neutral` still applies.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes.NeutralPartitions
open ProductBayes NeutralRight NeutralPosterior NeutralConjugacy

/-- Variables are independent if each of them is independent of the earlier ones. -/
theorem iIndepFun_of_earlier {Ω ι : Type*} [MeasurableSpace Ω] [LinearOrder ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {μ : Measure Ω} [IsProbabilityMeasure μ] {W : ∀ i, Ω → X i} (h : ∀ a, IndepFun (fun ω (i : Iio a) => W i ω) (W a) μ) : iIndepFun W μ := by
  refine iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun S => ?_
  induction S using Finset.induction_on_max with
  | empty =>
    intro B _
    simp
  | insert a S ha ih =>
    intro B hB
    have hn : a ∉ S := fun h' => lt_irrefl a (ha a h')
    rw [Finset.set_biInter_insert,Finset.prod_insert hn,← ih fun i hi => hB i (Finset.mem_insert_of_mem hi),inter_comm,mul_comm]
    have h₁ : (⋂ i ∈ S, W i ⁻¹' B i) = (fun ω (i : Iio a) => W i ω) ⁻¹' ⋂ i : S, {x | x ⟨i,ha i i.2⟩ ∈ B i} := by
      ext ω
      simp only [mem_iInter,mem_preimage]
      exact ⟨fun h' i => h' i i.2,fun h' i hi => h' ⟨i,hi⟩⟩
    rw [h₁]
    exact (indepFun_iff_measure_inter_preimage_eq_mul.mp (h a)) _ _ (MeasurableSet.iInter fun i =>
      measurable_pi_apply (⟨i,ha i i.2⟩ : Iio a) (hB i (Finset.mem_insert_of_mem i.2))) (hB a (Finset.mem_insert_self a S))

variable {A : Type*} [MeasurableSpace A] {P : A → Measure EReal}

/-- The ratios of the survival function over a partition. The first one is S(t_0), since S = 1 before time 0. -/
def ratio (P : A → Measure EReal) {k : ℕ} (t : Fin (k+1) → ℝ) (j : Fin (k+1)) (p : A) : ℝ≥0∞ := Fin.cases (motive := fun _ => ℝ≥0∞) (surv P (t 0) p) (fun i => surv P (t i.succ) p/surv P (t i.castSucc) p) j

/-- The definition of the book: the ratios are independent for every partition of [0,∞). A ratio 0/0 is 0. -/
def PartitionNeutral (π : Measure A) (P : A → Measure EReal) : Prop := ∀ (k : ℕ) (t : Fin (k+1) → ℝ), StrictMono t → 0 ≤ t 0 → iIndepFun (ratio P t) π

omit [MeasurableSpace A] in
theorem ratio_zero {k : ℕ} (t : Fin (k+1) → ℝ) (p : A) : ratio P t 0 p = surv P (t 0) p := rfl

omit [MeasurableSpace A] in
theorem ratio_succ {k : ℕ} (t : Fin (k+1) → ℝ) (i : Fin k) (p : A) : ratio P t i.succ p = surv P (t i.succ) p/surv P (t i.castSucc) p := rfl

omit [MeasurableSpace A] in
theorem measurable_ratio {k : ℕ} {t : Fin (k+1) → ℝ} (ht : StrictMono t) {i j : Fin (k+1)}
    (h : i ≤ j) : Measurable[pastSpace P (t j)] (ratio P t i) := by
  induction i using Fin.cases with
  | zero => exact past_measurable (ht.monotone h)
  | succ i => exact (past_measurable (ht.monotone h)).div (past_measurable (ht.monotone ((Fin.castSucc_lt_succ).le.trans h)))

omit [MeasurableSpace A] in
theorem surv_antitone {s t : ℝ} (h : s ≤ t) (p : A) : surv P t p ≤ surv P s p := measure_mono (Ioi_subset_Ioi (EReal.coe_le_coe_iff.mpr h))

omit [MeasurableSpace A] in
theorem surv_div_surv_eq_surv [∀ p, IsFiniteMeasure (P p)] {s t : ℝ} (h : s ≤ t) (p : A) :
    surv P t p/surv P s p*surv P s p = surv P t p := by
  by_cases h₀ : surv P s p = 0
  · rw [h₀,mul_zero]
    exact (le_antisymm ((surv_antitone h p).trans h₀.le) zero_le).symm
  · exact ENNReal.div_mul_cancel h₀ (measure_ne_top (P p) _)

omit [MeasurableSpace A] in
theorem prod_ratio [∀ p, IsFiniteMeasure (P p)] {k : ℕ} {t : Fin (k+1) → ℝ} (ht : StrictMono t) (p : A) (i : Fin (k+1)) : ∏ j ∈ Finset.Iic i, ratio P t j p = surv P (t i) p := by
  induction i using Fin.induction with
  | zero =>
    have h₁ : Finset.Iic (0 : Fin (k+1)) = {0} := by
      ext j
      simp only [Finset.mem_Iic,Finset.mem_singleton,Fin.le_zero_iff]
    rw [h₁,Finset.prod_singleton,ratio_zero]
  | succ i ih =>
    have h₁ : Finset.Iic i.succ = insert i.succ (Finset.Iic i.castSucc) := by
      ext j
      simp only [Finset.mem_insert,Finset.mem_Iic,Fin.ext_iff,Fin.le_def,Fin.val_succ,Fin.val_castSucc]
      omega
    have h₂ : i.succ ∉ Finset.Iic i.castSucc := by
      rw [Finset.mem_Iic]
      exact not_le.mpr Fin.castSucc_lt_succ
    rw [h₁,Finset.prod_insert h₂,ih,ratio_succ]
    exact surv_div_surv_eq_surv (ht Fin.castSucc_lt_succ).le p

omit [MeasurableSpace A] in
theorem prod_later [∀ p, IsFiniteMeasure (P p)] {k : ℕ} {t : Fin (k+1) → ℝ} (ht : StrictMono t) {p : A} {i m : Fin (k+1)} (h : surv P (t m) p ≠ 0) (hm : m ≤ i) : ∏ j ∈ Finset.Ioc m i, ratio P t j p = surv P (t i) p/surv P (t m) p := by
  have h₁ : Finset.Iic i = Finset.Iic m ∪ Finset.Ioc m i := by
    ext j
    simp only [Finset.mem_union,Finset.mem_Iic,Finset.mem_Ioc,Fin.le_def,Fin.lt_def]
    have := Fin.le_def.mp hm
    omega
  have h₂ : Disjoint (Finset.Iic m) (Finset.Ioc m i) := Finset.disjoint_left.mpr fun j hj hj' => not_lt.mpr (Finset.mem_Iic.mp hj) (Finset.mem_Ioc.mp hj').1
  have h₃ := prod_ratio (P := P) ht p i
  rw [h₁,Finset.prod_union h₂,prod_ratio ht p m] at h₃
  rw [← h₃,mul_comm]
  exact (ENNReal.mul_div_cancel_right h (measure_ne_top (P p) _)).symm

/-- The zero-one law: at every time, the survival function is almost surely positive or almost surely zero. -/
def ZeroOne (μ : Measure A) (P : A → Measure EReal) : Prop := ∀ t : ℝ, (∀ᵐ p ∂μ, surv P t p ≠ 0) ∨ ∀ᵐ p ∂μ, surv P t p = 0

theorem cond_of_ae {μ : Measure A} [IsProbabilityMeasure μ] {E : Set A} (h : ∀ᵐ p ∂μ, p ∈ E) : μ[|E] = μ := by
  have h₀ : μ Eᶜ = 0 := h
  have h₁ : μ E = 1 := (prob_compl_eq_zero_iff₀ (NullMeasurableSet.of_null h₀).of_compl).mp h₀
  rw [ProbabilityTheory.cond,h₁,inv_one,one_smul,Measure.restrict_eq_self_of_ae_mem h]

variable (hP : Measurable P) [∀ p, IsProbabilityMeasure (P p)]

omit [∀ p, IsProbabilityMeasure (P p)] in
/-- Independence of the past and the future gives independent ratios for all partitions. -/
theorem partitionNeutral_partitions_of_neutral {μ : Measure A} [IsProbabilityMeasure μ]
    (hs : ZeroOne μ P) (h : Neutral μ P) : PartitionNeutral μ P := by
  intro k t ht _
  refine iIndepFun_of_earlier fun a => ?_
  induction a using Fin.cases with
  | zero =>
    have h₁ : (fun p (i : Iio (0 : Fin (k+1))) => ratio P t i p) = fun _ i => (Fin.not_lt_zero _ i.2).elim := by
      funext p i
      exact (Fin.not_lt_zero _ i.2).elim
    rw [h₁]
    exact indepFun_const_left _ _
  | succ i =>
    rcases hs (t i.castSucc) with hi | hi
    swap
    · have h₂ : (fun _ => 0) =ᵐ[μ] ratio P t i.succ := hi.mono fun p hp => by
        have h₃ : surv P (t i.succ) p = 0 := le_antisymm ((surv_antitone (ht Fin.castSucc_lt_succ).le p).trans hp.le) zero_le
        rw [ratio_succ,h₃,ENNReal.zero_div]
      exact (indepFun_const_right _ (0 : ℝ≥0∞)).congr .rfl h₂
    have h₁ := h (t i.castSucc)
    rw [cond_of_ae (E := {p | surv P (t i.castSucc) p ≠ 0}) hi,IndepFun_iff_Indep] at h₁
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right h₁ ?_) ?_
    · exact Measurable.comap_le (future_measurable (ht Fin.castSucc_lt_succ))
    · let _ : MeasurableSpace A := pastSpace P (t i.castSucc)
      exact Measurable.comap_le
          (Measurable.of_eval fun j => measurable_ratio ht (Fin.le_castSucc_iff.mpr j.2))

omit [MeasurableSpace A] in
theorem surv_eq_one {p : A} (h₀ : P p (Iio 0) = 0) {s : ℝ} (hs : s < 0) : surv P s p = 1 := by
  refine (prob_compl_eq_zero_iff measurableSet_Ioi).mp (measure_mono_null (fun x hx => ?_) h₀)
  have hx' : x ≤ (s : EReal) := not_lt.mp hx
  exact lt_of_le_of_lt hx' (EReal.coe_lt_coe_iff.mpr hs)

include hP in
/-- Independent ratios imply the zero-one law. -/
theorem zeroOne_of_partitions {μ : Measure A} [IsProbabilityMeasure μ] (h₀ : ∀ p, P p (Iio 0) = 0) (h : PartitionNeutral μ P) : ZeroOne μ P := by
  intro t
  rcases lt_or_ge t 0 with ht | ht
  · exact Or.inl (ae_of_all _ fun p => by rw [surv_eq_one (h₀ p) ht]; exact one_ne_zero)
  by_cases ha : μ {p | surv P t p = 0} = 0
  · exact Or.inl (measure_eq_zero_iff_ae_notMem.mp ha)
  refine Or.inr ?_
  have key (u : ℝ) (hu : t < u) : ∀ᵐ p ∂μ, surv P u p = 0 := by
    have hm : StrictMono (![t,u] : Fin 2 → ℝ) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (lt_irrefl _) | exact hu | exact absurd hij (by decide)
    have h₁ := (h 1 ![t,u] hm ht).indepFun (show (0 : Fin 2) ≠ 1 by decide)
    have h₂ := (indepFun_iff_measure_inter_preimage_eq_mul.mp h₁) {0} {0} (measurableSet_singleton _) (measurableSet_singleton _)
    have e₀ : ratio P (![t,u] : Fin 2 → ℝ) 0 = surv P t := rfl
    have e₁ : ratio P (![t,u] : Fin 2 → ℝ) 1 = fun p => surv P u p/surv P t p := rfl
    rw [e₀,e₁] at h₂
    have h₃ : surv P t ⁻¹' {0} ∩ (fun p => surv P u p/surv P t p) ⁻¹' {0} = {p | surv P t p = 0} := by
      ext p
      refine ⟨fun hp => hp.1,fun hp => ⟨hp,?_⟩⟩
      have h₄ : surv P u p = 0 := le_antisymm ((surv_antitone hu.le p).trans (le_of_eq hp)) zero_le
      change surv P u p/surv P t p = 0
      rw [h₄,ENNReal.zero_div]
    rw [h₃] at h₂
    have h₅ : μ ((fun p => surv P u p/surv P t p) ⁻¹' {0}) = 1 := by
      have h₆ : μ {p | surv P t p = 0}*1 = μ {p | surv P t p = 0}*μ ((fun p => surv P u p/surv P t p) ⁻¹' {0}) := (mul_one _).trans h₂
      exact ((ENNReal.mul_right_inj ha (measure_ne_top _ _)).mp h₆).symm
    have hB : MeasurableSet ((fun p => surv P u p/surv P t p) ⁻¹' {0}) := ((measurable_surv hP u).div (measurable_surv hP t)) (measurableSet_singleton 0)
    have h₇ : ∀ᵐ p ∂μ, surv P u p/surv P t p = 0 := (prob_compl_eq_zero_iff hB).mpr h₅
    exact h₇.mono fun p hp => (ENNReal.div_eq_zero_iff.mp hp).resolve_right (measure_ne_top (P p) _)
  obtain ⟨v,hv,hv'⟩ := exists_rationals t
  filter_upwards [ae_all_iff.mpr fun k => key (v k) (hv k)] with p hp
  exact tendsto_nhds_unique (surv_tendsto hv hv' p) (by simp only [hp]; exact tendsto_const_nhds)

include hP in
/-- Independent ratios for all partitions give independence of the past and the future. -/
theorem indepFun_past_of_partitions {μ : Measure A} [IsProbabilityMeasure μ]
    (h₀ : ∀ p, P p (Iio 0) = 0) (h : PartitionNeutral μ P) {t : ℝ} (hs : ∀ᵐ p ∂μ, surv P t p ≠ 0) :
      IndepFun (past P t) (future P t) (μ[|{p | surv P t p ≠ 0}]) := by
  classical
  rw [cond_of_ae (E := {p | surv P t p ≠ 0}) hs]
  have hn (s : ℝ) (hs : s < 0) (p : A) : surv P s p = 1 := surv_eq_one (h₀ p) hs
  rcases lt_or_ge t 0 with ht | ht
  · have h₁ : past P t = fun _ _ => 1 := by
      funext p s
      exact hn s (lt_of_le_of_lt s.2 ht) p
    rw [h₁]
    exact indepFun_const_left _ _
  refine IndepFun.process_indepFun_process (X := fun (s : Iic t) p => surv P s p) (Y := fun (u : Ioi t) p => surv P u p/surv P t p) (fun s => measurable_surv hP s) (fun u => (measurable_surv hP u).div (measurable_surv hP t)) fun I J => ?_
  let K : Finset ℝ := (insert t (I.image Subtype.val ∪ J.image Subtype.val)).filter (0 ≤ ·)
  have htK : t ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,ht⟩
  obtain ⟨k,hk⟩ : ∃ k, K.card = k+1 := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero_of_mem htK)
  let e : Fin (k+1) → ℝ := K.orderEmbOfFin hk
  have he : StrictMono e := (K.orderEmbOfFin hk).strictMono
  have hr : ∀ s ∈ K, ∃ i, e i = s := fun s hs => by
    have h₁ : s ∈ range (K.orderEmbOfFin hk) := by rw [Finset.range_orderEmbOfFin]; exact hs
    exact h₁
  have h₁ := h k e he (Finset.mem_filter.mp (K.orderEmbOfFin_mem hk 0)).2
  have mr (j : Fin (k+1)) : Measurable (ratio P e j) :=
      (measurable_ratio he le_rfl).mono (pastSpace_le hP _) le_rfl
  obtain ⟨m,hm⟩ := hr t htK
  let U : MeasurableSpace A := MeasurableSpace.comap (fun p (i : Finset.Iic m) => ratio P e i p) MeasurableSpace.pi
  let V : MeasurableSpace A := MeasurableSpace.comap (fun p (i : Finset.Ioi m) => ratio P e i p) MeasurableSpace.pi
  have hUV : Indep U V μ := (IndepFun_iff_Indep _ _ _).mp (h₁.indepFun_finset (Finset.Iic m) (Finset.Ioi m) (Finset.disjoint_left.mpr fun j hj hj' => not_lt.mpr (Finset.mem_Iic.mp hj) (Finset.mem_Ioi.mp hj')) mr)
  have hU (j : Fin (k+1)) (hj : j ≤ m) : Measurable[U] (ratio P e j) := (measurable_pi_apply (⟨j,Finset.mem_Iic.mpr hj⟩ : Finset.Iic m)).comp (comap_measurable fun p (i : Finset.Iic m) => ratio P e i p)
  have hV (j : Fin (k+1)) (hj : m < j) : Measurable[V] (ratio P e j) := (measurable_pi_apply (⟨j,Finset.mem_Ioi.mpr hj⟩ : Finset.Ioi m)).comp (comap_measurable fun p (i : Finset.Ioi m) => ratio P e i p)
  have hX (s : I) : ∃ f : A → ℝ≥0∞, Measurable[U] f ∧ f =ᵐ[μ] surv P (s : Iic t) := by
    rcases lt_or_ge ((s : Iic t) : ℝ) 0 with hs' | hs'
    · exact ⟨fun _ => 1,measurable_const,ae_of_all _ fun p => (hn _ hs' p).symm⟩
    · obtain ⟨i,hi⟩ := hr (s : Iic t) (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ s.2)),hs'⟩)
      have him : i ≤ m := he.le_iff_le.mp (by rw [hi,hm]; exact (s : Iic t).2)
      refine ⟨fun p => ∏ j ∈ Finset.Iic i, ratio P e j p,Finset.measurable_fun_prod _ fun j hj => hU j ((Finset.mem_Iic.mp hj).trans him),ae_of_all _ fun p => ?_⟩
      exact (prod_ratio he p i).trans (by rw [hi])
  have hY (u : J) : ∃ g : A → ℝ≥0∞, Measurable[V] g ∧ g =ᵐ[μ] fun p => surv P (u : Ioi t) p/surv P t p := by
    obtain ⟨i,hi⟩ := hr (u : Ioi t) (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ u.2)),ht.trans (u : Ioi t).2.le⟩)
    have him : m ≤ i := he.le_iff_le.mp (by rw [hi,hm]; exact (u : Ioi t).2.le)
    refine ⟨fun p => ∏ j ∈ Finset.Ioc m i, ratio P e j p,Finset.measurable_fun_prod _ fun j hj => hV j (Finset.mem_Ioc.mp hj).1,hs.mono fun p hp => ?_⟩
    exact (prod_later he (by rw [hm]; exact hp) him).trans (by rw [hi,hm])
  choose f mf hf using hX
  choose g mg hg using hY
  have h₂ : IndepFun (fun p s => f s p) (fun p u => g u p) μ := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hUV (Measurable.comap_le (@Measurable.of_eval _ _ _ V _ _ mg))) (Measurable.comap_le (@Measurable.of_eval _ _ _ U _ _ mf))
  refine h₂.congr ?_ ?_
  · filter_upwards [ae_all_iff.mpr hf] with p hp
    exact funext hp
  · filter_upwards [ae_all_iff.mpr hg] with p hp
    exact funext hp

include hP in
/-- The definition of the book is the independence of the past and the future together with the zero-one law. -/
theorem partitions_iff {μ : Measure A} [IsProbabilityMeasure μ] (h₀ : ∀ p, P p (Iio 0) = 0) : PartitionNeutral μ P ↔ Neutral μ P ∧ ZeroOne μ P := by
  refine ⟨fun h => ⟨fun t => ?_,zeroOne_of_partitions hP h₀ h⟩,
      fun h => partitionNeutral_partitions_of_neutral h.2 h.1⟩
  rcases zeroOne_of_partitions hP h₀ h t with ht | ht
  · exact indepFun_past_of_partitions hP h₀ h ht
  · have h₁ : μ {p | surv P t p ≠ 0} = 0 := ht
    rw [cond_eq_zero_of_meas_eq_zero h₁]
    exact (IndepFun_iff _ _ _).mpr fun _ _ _ _ => by simp only [FunLike.coe_zero,Pi.zero_apply,mul_zero]

include hP in
/-- The two definitions agree for survival functions that stay positive. -/
theorem neutral_iff_partitions {μ : Measure A} [IsProbabilityMeasure μ] (h₀ : ∀ p, P p (Iio 0) = 0) (hs : ∀ t : ℝ, ∀ᵐ p ∂μ, surv P t p ≠ 0) : Neutral μ P ↔ PartitionNeutral μ P :=
  ⟨fun h => (partitions_iff hP h₀).mpr ⟨h,fun t => Or.inl (hs t)⟩,fun h => ((partitions_iff hP h₀).mp h).1⟩

/-- The posterior keeps the almost sure properties of the prior. -/
theorem ae_posterior_mem {X : Type*} [MeasurableSpace X] {π : Measure A} [SFinite π]
    {K : Kernel A X} [IsMarkovKernel K] {Q : Kernel X A} [IsMarkovKernel Q] (hQ : IsPosterior π K Q)
      {E : Set A} (hE : MeasurableSet E) (h : ∀ᵐ p ∂π, p ∈ E) : ∀ᵐ x ∂(K ∘ₘ π), ∀ᵐ p ∂(Q x),
        p ∈ E := by
  have h₁ := joint_eq_withDensity_bind hQ hE.compl
  have h₀ : π Eᶜ = 0 := h
  have h₂ : joint π K Eᶜ = 0 := by rw [joint,Measure.restrict_eq_zero.mpr h₀,Measure.bind_zero_left]
  rw [h₂] at h₁
  exact (withDensity_eq_zero_iff (Q.measurable_coe hE.compl).aemeasurable).mp h₁.symm

include hP in
/-- The posterior keeps the zero-one law, at all times simultaneously. -/
theorem posterior_zeroOne {X : Type*} [MeasurableSpace X] {π : Measure A} [IsProbabilityMeasure π] (h₀ : ∀ p, P p (Iio 0) = 0) {K : Kernel A X} [IsMarkovKernel K] {Q : Kernel X A} [IsMarkovKernel Q] (hQ : IsPosterior π K Q) (h : ZeroOne π P) : ∀ᵐ x ∂(K ∘ₘ π), ZeroOne (Q x) P := by
  let Z : Set ℝ := {t | ∀ᵐ p ∂π, surv P t p = 0}
  have h₁ : ∀ᵐ x ∂(K ∘ₘ π), ∀ q : ℚ, (q : ℝ) ∉ Z → ∀ᵐ p ∂(Q x), surv P q p ≠ 0 := ae_all_iff.mpr fun q => by
    by_cases hq : (q : ℝ) ∈ Z
    · exact ae_of_all _ fun x h' => (h' hq).elim
    · exact (ae_posterior_mem hQ (measurableSet_alive hP q) ((h q).resolve_right hq)).mono fun x hx
        _ => hx
  have h₂ : ∀ᵐ x ∂(K ∘ₘ π), sInf Z ∈ Z → ∀ᵐ p ∂(Q x), surv P (sInf Z) p = 0 := by
    by_cases hz : sInf Z ∈ Z
    · exact (ae_posterior_mem hQ (measurable_surv hP (sInf Z) (measurableSet_singleton 0)) hz).mono
        fun x hx _ => hx
    · exact ae_of_all _ fun x h' => (hz h').elim
  have hb : BddBelow Z := ⟨0,fun t ht => by
    by_contra h'
    have ht₀ : ∀ᵐ p ∂π, surv P t p = 0 := ht
    obtain ⟨p,hp⟩ := ht₀.exists
    rw [surv_eq_one (h₀ p) (not_le.mp h')] at hp
    exact one_ne_zero hp⟩
  have hu {s t : ℝ} (hs : s ∈ Z) (hst : s ≤ t) : t ∈ Z := by
    have hs₀ : ∀ᵐ p ∂π, surv P s p = 0 := hs
    exact hs₀.mono fun p hp => le_antisymm ((surv_antitone hst p).trans hp.le) zero_le
  have hz : Z.Nonempty → sInf Z ∈ Z := fun hn => by
    obtain ⟨v,hv,hv'⟩ := exists_rationals (sInf Z)
    have h₃ (k : ℕ) : (v k : ℝ) ∈ Z := by
      obtain ⟨s,hs,hs'⟩ := exists_lt_of_csInf_lt hn (hv k)
      exact hu hs hs'.le
    exact (ae_all_iff.mpr h₃).mono fun p hp => tendsto_nhds_unique (surv_tendsto hv hv' p) (by simp only [hp]; exact tendsto_const_nhds)
  filter_upwards [h₁,h₂] with x hx hx' t
  by_cases ht : t ∈ Z
  · exact Or.inr ((hx' (hz ⟨t,ht⟩)).mono fun p hp => le_antisymm ((surv_antitone (csInf_le hb ht) p).trans hp.le) zero_le)
  · refine Or.inl ?_
    have h₃ : ∃ q : ℚ, t < q ∧ (q : ℝ) ∉ Z := by
      by_cases hn : Z.Nonempty
      · have h₄ : t < sInf Z := not_le.mp fun h' => ht (hu (hz hn) h')
        obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h₄
        exact ⟨q,hq,notMem_of_lt_csInf hq' hb⟩
      · obtain ⟨q,hq⟩ := exists_rat_gt t
        exact ⟨q,hq,fun h' => hn ⟨_,h'⟩⟩
    obtain ⟨q,hq,hq'⟩ := h₃
    exact (hx q hq').mono fun p hp h' => hp (le_antisymm ((surv_antitone hq.le p).trans h'.le) zero_le)

/-- Theorem 13.15, first assertion, with the definition of the book through ratios, where 0/0 = 0: if a random survival function on [0,∞] is neutral to the right, then for almost all censored data the posterior is neutral to the right. The censoring times are independent and have fixed laws. -/
theorem partition_conjugacy {n : ℕ} {π : Measure A} [IsProbabilityMeasure π] (h₀ : ∀ p, P p (Iio 0) = 0) (h : PartitionNeutral π P) (G : Fin n → Measure EReal) [∀ i, IsProbabilityMeasure (G i)]
    {Q : Kernel (Fin n → EReal × Bool) A} [IsMarkovKernel Q] (hQ : IsPosterior π (observations hP G) Q) : ∀ᵐ d ∂(observations hP G ∘ₘ π), PartitionNeutral (Q d) P := by
  have h₁ := (partitions_iff hP h₀).mp h
  filter_upwards [neutral_conjugacy hP h₁.1 G hQ,posterior_zeroOne hP h₀ hQ h₁.2] with d hd hd'
  exact (partitions_iff hP h₀).mpr ⟨hd,hd'⟩

end NonparametricBayes.NeutralPartitions
