/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.SurvivalPosterior
public import NonparametricBayes.Survival.PosteriorTransfer

/-! # Random right censoring
GV (2017), Section 13.1, pp. 393–395, and Theorem 13.15, p. 409. The censoring times have any joint law and are independent of the parameter and of the survival times. They can be infinite, so that data without censoring are included. The posterior is the same kernel in the data as for fixed censoring times.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes.RandomCensoring
open HazardSums CensoredLaws FinitePoisson SurvivalPosterior PosteriorTransfer

/-- The observation of a survival time with a censoring time that can be infinite. -/
def record (p : EReal × EReal) : ℝ × Bool := if p.2 ≤ p.1 then (p.2.toReal,true) else (p.1.toReal,false)

theorem measurable_record : Measurable record :=
  Measurable.ite (measurableSet_le measurable_snd measurable_fst) ((measurable_ereal_toReal.comp measurable_snd).prodMk measurable_const) ((measurable_ereal_toReal.comp measurable_fst).prodMk measurable_const)

/-- An observation before time m is the same if the censoring time is replaced by its minimum with m. -/
theorem record_min {c x : EReal} (hc : c ≠ ⊥) (hx : ¬(c = ⊤ ∧ x = ⊤)) (m : ℕ) :
    ((record (c,x)).1 < m ↔ (observe (min c ((m : ℝ) : EReal)).toReal x).1 < m) ∧ ((record (c,x)).1 < m → record (c,x) = observe (min c ((m : ℝ) : EReal)).toReal x) := by
  induction c with
  | bot => exact (hc rfl).elim
  | top =>
    rw [min_eq_right le_top,EReal.toReal_coe]
    have h₁ : record (⊤,x) = (x.toReal,true) := ite_eq_left (c := x ≤ ⊤) le_top
    rw [h₁]
    induction x with
    | bot =>
      have h₂ : observe (m : ℝ) ⊥ = ((⊥ : EReal).toReal,true) := ite_eq_left (c := (⊥ : EReal) ≤ ((m : ℝ) : EReal)) bot_le
      rw [h₂]
      exact ⟨Iff.rfl,fun _ => rfl⟩
    | top => exact (hx ⟨rfl,rfl⟩).elim
    | coe x =>
      by_cases h : x ≤ m
      · have h₂ : observe (m : ℝ) (x : EReal) = ((x : EReal).toReal,true) := ite_eq_left (c := (x : EReal) ≤ ((m : ℝ) : EReal)) (EReal.coe_le_coe_iff.mpr h)
        rw [h₂]
        exact ⟨Iff.rfl,fun _ => rfl⟩
      · have h₂ : observe (m : ℝ) (x : EReal) = ((m : ℝ),false) := ite_eq_right (c := (x : EReal) ≤ ((m : ℝ) : EReal)) (fun h' => h (EReal.coe_le_coe_iff.mp h'))
        rw [h₂]
        have h₃ : ¬(x < m) := fun h' => h h'.le
        exact ⟨⟨fun h' => (h₃ h').elim,fun h' => (lt_irrefl _ h').elim⟩,fun h' => (h₃ h').elim⟩
  | coe c =>
    have h₀ : (min (c : EReal) ((m : ℝ) : EReal)).toReal = min c (m : ℝ) := by
      rcases le_total c (m : ℝ) with h | h
      · rw [min_eq_left h,min_eq_left (EReal.coe_le_coe_iff.mpr h),EReal.toReal_coe]
      · rw [min_eq_right h,min_eq_right (EReal.coe_le_coe_iff.mpr h),EReal.toReal_coe]
    rw [h₀]
    rcases le_or_gt c (m : ℝ) with h | h
    · rw [min_eq_left h]
      exact ⟨Iff.rfl,fun _ => rfl⟩
    · rw [min_eq_right h.le]
      by_cases h₁ : x ≤ ((m : ℝ) : EReal)
      · have h₂ : observe (m : ℝ) x = (x.toReal,true) := ite_eq_left h₁
        have h₃ : record ((c : EReal),x) = (x.toReal,true) := ite_eq_left (c := x ≤ (c : EReal)) (h₁.trans (EReal.coe_le_coe_iff.mpr h.le))
        rw [h₂,h₃]
        exact ⟨Iff.rfl,fun _ => rfl⟩
      · have h₂ : observe (m : ℝ) x = ((m : ℝ),false) := ite_eq_right h₁
        have h₃ : ¬((record ((c : EReal),x)).1 < m) := by
          by_cases h₄ : x ≤ (c : EReal)
          · rw [show record ((c : EReal),x) = (x.toReal,true) from ite_eq_left (c := x ≤ (c : EReal)) h₄]
            induction x with
            | bot => exact (h₁ bot_le).elim
            | top => exact (EReal.coe_ne_top c (top_le_iff.mp h₄)).elim
            | coe x => exact fun h₅ => h₁ (EReal.coe_le_coe_iff.mpr (le_of_lt h₅))
          · rw [show record ((c : EReal),x) = (c,false) from ite_eq_right (c := x ≤ (c : EReal)) h₄]
            exact not_lt.mpr h.le
        rw [h₂]
        exact ⟨⟨fun h' => (h₃ h').elim,fun h' => (lt_irrefl _ h').elim⟩,fun h' => (h₃ h').elim⟩

/-- Two images of a measure agree on an event if the maps agree there. -/
theorem restrict_map_eq {T U : Type*} [MeasurableSpace T] [MeasurableSpace U] {μ : Measure T} {f g : T → U} (hf : Measurable f) (hg : Measurable g) {E : Set U} (hE : MeasurableSet E) (h : ∀ᵐ x ∂μ, (f x ∈ E ↔ g x ∈ E) ∧ (f x ∈ E → f x = g x)) :
    (μ.map f).restrict E = (μ.map g).restrict E := by
  refine Measure.ext fun A hA => ?_
  rw [Measure.restrict_apply hA,Measure.restrict_apply hA,Measure.map_apply hf (hA.inter hE),Measure.map_apply hg (hA.inter hE)]
  refine measure_congr (h.mono fun x hx => ?_)
  change (f x ∈ A ∧ f x ∈ E) ↔ (g x ∈ A ∧ g x ∈ E)
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨hx.2 h₂ ▸ h₁,hx.1.mp h₂⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨(hx.2 (hx.1.mpr h₂)).symm ▸ h₁,hx.1.mpr h₂⟩

variable {A : Type*} [MeasurableSpace A] {n : ℕ} (P : Fin n → Kernel A EReal) [∀ i, IsMarkovKernel (P i)]

/-- The law of the observations, given the censoring times and the parameter. -/
def recorded : Kernel ((Fin n → EReal) × A) (Fin n → ℝ × Bool) :=
  have (i : Fin n) : IsMarkovKernel ((Kernel.deterministic (fun q : (Fin n → EReal) × A => q.1 i) ((measurable_pi_apply i).comp measurable_fst) ×ₖ (P i).comap Prod.snd measurable_snd).map record) := Kernel.IsMarkovKernel.map _ measurable_record
  finiteExperiment fun i => (Kernel.deterministic (fun q : (Fin n → EReal) × A => q.1 i) ((measurable_pi_apply i).comp measurable_fst) ×ₖ (P i).comap Prod.snd measurable_snd).map record

instance : IsMarkovKernel (recorded P) := by
  have (i : Fin n) : IsMarkovKernel ((Kernel.deterministic (fun q : (Fin n → EReal) × A => q.1 i) ((measurable_pi_apply i).comp measurable_fst) ×ₖ (P i).comap Prod.snd measurable_snd).map record) := Kernel.IsMarkovKernel.map _ measurable_record
  unfold recorded
  infer_instance

theorem recorded_apply (C : Fin n → EReal) (p : A) : recorded P (C,p) = Measure.pi fun i => (P i p).map fun x => record (C i,x) := by
  have h (i : Fin n) : ((Kernel.deterministic (fun q : (Fin n → EReal) × A => q.1 i) ((measurable_pi_apply i).comp measurable_fst) ×ₖ (P i).comap Prod.snd measurable_snd).map record) (C,p) = (P i p).map fun x => record (C i,x) := by
    rw [Kernel.map_apply _ measurable_record,Kernel.prod_apply,Kernel.deterministic_apply,Kernel.comap_apply,Measure.dirac_prod,Measure.map_map measurable_record measurable_prodMk_left]
    rfl
  change (Measure.pi fun i => ((Kernel.deterministic (fun q : (Fin n → EReal) × A => q.1 i) ((measurable_pi_apply i).comp measurable_fst) ×ₖ (P i).comap Prod.snd measurable_snd).map record) (C,p)) = _
  simp_rw [h]

theorem measurableSet_early (m : ℕ) : MeasurableSet {d : Fin n → ℝ × Bool | ∀ i, (d i).1 < m} := by
  have h : {d : Fin n → ℝ × Bool | ∀ i, (d i).1 < m} = ⋂ i, {d : Fin n → ℝ × Bool | (d i).1 < m} := by
    ext d
    simp only [mem_iInter]
    rfl
  rw [h]
  exact MeasurableSet.iInter fun i => measurableSet_lt (measurable_pi_apply i).fst measurable_const

theorem restrict_recorded_eq_restrict_experiment {C : Fin n → EReal} (hC : ∀ i, C i ≠ ⊥) {p : A}
    (hp : ∀ i, C i = ⊤ → P i p {⊤} = 0) (m : ℕ) :
    (recorded P (C,p)).restrict {d | ∀ i, (d i).1 < m} = (experiment P (fun i => (min (C i) ((m : ℝ) : EReal)).toReal) p).restrict {d | ∀ i, (d i).1 < m} := by
  have m₁ (i : Fin n) : Measurable fun x => record (C i,x) := measurable_record.comp measurable_prodMk_left
  have m₂ (i : Fin n) : Measurable (observe (min (C i) ((m : ℝ) : EReal)).toReal) := measurable_observe.comp measurable_prodMk_left
  have (i : Fin n) : IsProbabilityMeasure ((P i p).map fun x => record (C i,x)) := (Measure.isProbabilityMeasure_map_iff (m₁ i).aemeasurable).mpr inferInstance
  have (i : Fin n) : IsProbabilityMeasure ((P i p).map (observe (min (C i) ((m : ℝ) : EReal)).toReal)) := (Measure.isProbabilityMeasure_map_iff (m₂ i).aemeasurable).mpr inferInstance
  have e₁ : (Measure.pi fun i => (P i p).map fun x => record (C i,x)) = (Measure.pi fun i => P i p).map fun x i => record (C i,x i) := (Measure.pi_map_pi fun i => (m₁ i).aemeasurable).symm
  have e₂ : (Measure.pi fun i => (P i p).map (observe (min (C i) ((m : ℝ) : EReal)).toReal)) = (Measure.pi fun i => P i p).map fun x i => observe (min (C i) ((m : ℝ) : EReal)).toReal (x i) := (Measure.pi_map_pi fun i => (m₂ i).aemeasurable).symm
  rw [recorded_apply,experiment_apply,e₁,e₂]
  refine restrict_map_eq (Measurable.of_eval fun i => (m₁ i).comp (measurable_pi_apply i)) (Measurable.of_eval fun i => (m₂ i).comp (measurable_pi_apply i)) (measurableSet_early m) ?_
  have h₁ : ∀ᵐ x ∂(Measure.pi fun i => P i p), ∀ i, ¬(C i = ⊤ ∧ x i = ⊤) := by
    refine ae_all_iff.mpr fun i => ?_
    by_cases h : C i = ⊤
    · refine (Measure.quasiMeasurePreserving_eval (fun i => P i p) i).ae (p := fun x => ¬(C i = ⊤ ∧ x = ⊤)) ?_
      exact (measure_eq_zero_iff_ae_notMem.mp (hp i h)).mono fun x hx h' => hx h'.2
    · exact ae_of_all _ fun x h' => h h'.1
  refine h₁.mono fun x hx => ⟨forall_congr' fun i => (record_min (hC i) (hx i) m).1,fun h => funext fun i => (record_min (hC i) (hx i) m).2 (h i)⟩

/-- A common posterior for all finite censoring times is the posterior for given censoring times that can be infinite. -/
theorem posterior_fixed {π : Measure A} [SFinite π] {Q : Kernel (Fin n → ℝ × Bool) A} [IsSFiniteKernel Q] (h : ∀ C : Fin n → ℝ, IsPosterior π (experiment P C) Q) {C : Fin n → EReal}
    (hC : ∀ i, C i ≠ ⊥ ∧ (C i = ⊤ → ∀ᵐ p ∂π, P i p {⊤} = 0)) : IsPosterior π ((recorded P).comap (fun p => (C,p)) measurable_prodMk_left) Q := by
  refine isPosterior_localize (E := fun m : ℕ => {d : Fin n → ℝ × Bool | ∀ i, (d i).1 < m})
      measurableSet_early ?_ (fun m => experiment P fun i => (min (C i) ((m : ℝ) : EReal)).toReal)
        (fun m => ?_) fun m => h _
  · refine eq_univ_of_forall fun d => mem_iUnion.mpr ?_
    choose k hk using fun i => exists_nat_gt (d i).1
    refine ⟨Finset.univ.sup k,fun i => (hk i).trans_le ?_⟩
    exact_mod_cast Finset.le_sup (f := k) (Finset.mem_univ i)
  · have h₁ : ∀ᵐ p ∂π, ∀ i, C i = ⊤ → P i p {⊤} = 0 := ae_all_iff.mpr fun i => by
      by_cases hi : C i = ⊤
      · exact ((hC i).2 hi).mono fun p hp _ => hp
      · exact ae_of_all _ fun p hp => (hi hp).elim
    exact h₁.mono fun p hp => restrict_recorded_eq_restrict_experiment P (fun i => (hC i).1) hp m

/-- A common posterior for all fixed censoring times is the posterior for random censoring times, which can be infinite. -/
theorem posterior_random {π : Measure A} [SFinite π] {Q : Kernel (Fin n → ℝ × Bool) A} [IsSFiniteKernel Q] (h : ∀ C : Fin n → ℝ, IsPosterior π (experiment P C) Q) (G : Measure (Fin n → EReal)) [IsProbabilityMeasure G]
    (hG : ∀ᵐ C ∂G, ∀ i, C i ≠ ⊥ ∧ (C i = ⊤ → ∀ᵐ p ∂π, P i p {⊤} = 0)) : IsPosterior π (averaged G (recorded P)) Q :=
  isPosterior_average G (recorded P) (hG.mono fun _ hC => posterior_fixed P h hC)

end NonparametricBayes.RandomCensoring
