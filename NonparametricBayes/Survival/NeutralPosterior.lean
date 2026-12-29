/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.NeutralRight

/-! # The posterior of neutral to the right priors at a fixed time
GV (2017), Theorem 13.15, p. 409. The observations are (min(X_i,C_i), 1{X_i ≤ C_i}) with values in the extended line, where the censoring times are independent. For a fixed time t, the likelihood factorizes into a part that depends on the past and a part that depends on the future, so independence is preserved.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes.NeutralPosterior
open ProductBayes NeutralRight

/-- The observation of a time x with the censoring time c. -/
def sight (q : EReal × EReal) : EReal × Bool := if q.2 ≤ q.1 then (q.2,true) else (q.1,false)

theorem measurable_sight : Measurable sight := Measurable.ite (measurableSet_le measurable_snd measurable_fst) (measurable_snd.prodMk measurable_const) (measurable_fst.prodMk measurable_const)

/-- The observations that show survival up to t. -/
def late (t : ℝ) : Set (EReal × Bool) := {d | (t : EReal) < d.1 ∨ d.1 = t ∧ d.2 = false}

theorem measurableSet_late (t : ℝ) : MeasurableSet (late t) :=
  (measurableSet_lt measurable_const measurable_fst).union ((measurable_fst (measurableSet_singleton _)).inter (measurable_snd (measurableSet_singleton false)))

theorem sight_late_lt {t : ℝ} {c x : EReal} (h : sight (c,x) ∈ late t) : (t : EReal) < x := by
  by_cases h₁ : x ≤ c
  · have h₂ : sight (c,x) = (x,true) := ite_eq_left (c := x ≤ c) h₁
    rw [h₂] at h
    exact h.elim id fun h => (Bool.false_ne_true h.2.symm).elim
  · have h₂ : sight (c,x) = (c,false) := ite_eq_right (c := x ≤ c) h₁
    rw [h₂] at h
    exact lt_of_le_of_lt (h.elim le_of_lt fun h => h.1.ge) (not_le.mp h₁)

/-- The early observations do not change if the times after t are replaced by infinity. -/
theorem sight_cap_iff {t : ℝ} {B : Set (EReal × Bool)} (hB : B ⊆ (late t)ᶜ) (c x : EReal) :
    sight (c,cap t x) ∈ B ↔ sight (c,x) ∈ B := by
  by_cases hx : x ≤ t
  · rw [show cap t x = x from ite_eq_left hx]
  · rw [show cap t x = ⊤ from ite_eq_right hx]
    have hx' := not_le.mp hx
    by_cases h₁ : x ≤ c
    · have h₂ : sight (c,x) = (x,true) := ite_eq_left (c := x ≤ c) h₁
      have h₃ : sight (c,⊤) ∈ late t := by
        by_cases h₄ : ⊤ ≤ c
        · rw [show sight (c,⊤) = (⊤,true) from ite_eq_left (c := ⊤ ≤ c) h₄]
          exact Or.inl (EReal.coe_lt_top t)
        · rw [show sight (c,⊤) = (c,false) from ite_eq_right (c := ⊤ ≤ c) h₄]
          exact Or.inl (lt_of_lt_of_le hx' h₁)
      rw [h₂]
      exact ⟨fun h => (hB h h₃).elim,fun h => (hB h (Or.inl hx')).elim⟩
    · have h₂ : sight (c,x) = (c,false) := ite_eq_right (c := x ≤ c) h₁
      have h₃ : sight (c,⊤) = (c,false) := ite_eq_right (c := ⊤ ≤ c) fun h => h₁ (le_top.trans h)
      rw [h₂,h₃]

/-- The law of an observation with the censoring law G and the time law κ. -/
def seen (G κ : Measure EReal) : Measure (EReal × Bool) := (G.prod κ).map sight

instance (G κ : Measure EReal) [IsProbabilityMeasure G] [IsProbabilityMeasure κ] : IsProbabilityMeasure (seen G κ) := (Measure.isProbabilityMeasure_map_iff measurable_sight.aemeasurable).mpr inferInstance

theorem seen_apply (G κ : Measure EReal) [SFinite κ] {B : Set (EReal × Bool)} (hB : MeasurableSet B) : seen G κ B = ∫⁻ c, κ {x | sight (c,x) ∈ B} ∂G := by
  rw [seen,Measure.map_apply measurable_sight hB,Measure.prod_apply (measurable_sight hB)]
  rfl

theorem measurable_seen {A : Type*} {m : MeasurableSpace A} (G : Measure EReal) [SFinite G] {κ : A → Measure EReal} [∀ p, IsProbabilityMeasure (κ p)] (h : Measurable κ) : Measurable fun p => seen G (κ p) := by
  let k : Kernel A EReal := ⟨κ,h⟩
  have hk : IsMarkovKernel k := ⟨fun p => inferInstanceAs (IsProbabilityMeasure (κ p))⟩
  have h₁ : (fun p => seen G (κ p)) = fun p => ((Kernel.const A G ×ₖ k).map sight) p := by
    funext p
    rw [Kernel.map_apply _ measurable_sight,Kernel.prod_apply,Kernel.const_apply]
    rfl
  rw [h₁]
  exact Kernel.measurable _

theorem measurable_restricted {A X : Type*} {m : MeasurableSpace A} [MeasurableSpace X] {κ : A → Measure X} (h : Measurable κ) {D : Set X} (hD : MeasurableSet D) : Measurable fun p => (κ p).restrict D := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  simp only [Measure.restrict_apply hB]
  exact (Measure.measurable_coe (hB.inter hD)).comp h

theorem seen_early_eq (G κ : Measure EReal) [SFinite κ] (t : ℝ) : (seen G κ).restrict (late t)ᶜ =
    (seen G (κ.map (cap t))).restrict (late t)ᶜ := by
  refine Measure.ext fun B hB => ?_
  have hB' := hB.inter (measurableSet_late t).compl
  rw [Measure.restrict_apply hB,Measure.restrict_apply hB,seen_apply _ _ hB',seen_apply _ _ hB']
  refine lintegral_congr fun c => ?_
  have hm : MeasurableSet {x | sight (c,x) ∈ B ∩ (late t)ᶜ} := (measurable_sight.comp measurable_prodMk_left) hB'
  rw [Measure.map_apply (measurable_cap t) hm]
  congr 1
  ext x
  exact (sight_cap_iff inter_subset_right c x).symm

variable {A : Type*} [MeasurableSpace A] {P : A → Measure EReal} (hP : Measurable P) [∀ p, IsProbabilityMeasure (P p)]

omit [MeasurableSpace A] in
theorem restrict_seen_eq_surv (G : Measure EReal) (t : ℝ) {p : A} (hp : surv P t p ≠ 0) :
    (seen G (P p)).restrict (late t) =
      surv P t p • (seen G (residual P t p)).restrict (late t) := by
  have h₀ : surv P t p ≠ ⊤ := measure_ne_top (P p) _
  refine Measure.ext fun B hB => ?_
  have hB' := hB.inter (measurableSet_late t)
  rw [smul_apply,Measure.restrict_apply hB,Measure.restrict_apply hB,seen_apply _ _ hB',seen_apply _ _ hB',smul_eq_mul,← lintegral_const_mul' _ _ h₀]
  refine lintegral_congr fun c => ?_
  have h₁ : {x | sight (c,x) ∈ B ∩ late t} ⊆ Ioi (t : EReal) := fun x hx => sight_late_lt hx.2
  have hm : MeasurableSet {x | sight (c,x) ∈ B ∩ late t} := (measurable_sight.comp measurable_prodMk_left) hB'
  rw [NeutralRight.residual,ite_eq_right hp,smul_apply,Measure.restrict_apply hm,inter_eq_left.mpr h₁,smul_eq_mul,← mul_assoc,ENNReal.mul_inv_cancel hp h₀,one_mul]

variable {n : ℕ}

/-- The law of observation i, given the random law. -/
def observation (G : Fin n → Measure EReal) [∀ i, SFinite (G i)] (i : Fin n) : Kernel A (EReal × Bool) := ⟨fun p => seen (G i) (P p),measurable_seen (G i) hP⟩

instance (G : Fin n → Measure EReal) [∀ i, IsProbabilityMeasure (G i)] (i : Fin n) : IsMarkovKernel (observation hP G i) := ⟨fun p => inferInstanceAs (IsProbabilityMeasure (seen (G i) (P p)))⟩

/-- The law of the observations: they are independent given the random law, and C_i has the law G i. -/
def observations (G : Fin n → Measure EReal) [∀ i, IsProbabilityMeasure (G i)] : Kernel A (Fin n → EReal × Bool) := finiteExperiment (observation hP G)

instance (G : Fin n → Measure EReal) [∀ i, IsProbabilityMeasure (G i)] : IsMarkovKernel (observations hP G) := by unfold observations; infer_instance

/-- At a fixed time and for fixed events, independence of the past and the future is preserved in the posterior. -/
theorem ae_measure_setOf_ne_eq {π : Measure A} [IsProbabilityMeasure π] (h : Neutral π P)
    (G : Fin n → Measure EReal) [∀ i, IsProbabilityMeasure (G i)]
      {Q : Kernel (Fin n → EReal × Bool) A} [IsMarkovKernel Q]
        (hQ : IsPosterior π (observations hP G) Q)
    (t : ℝ) {B C : Set A} (hB : MeasurableSet[pastSpace P t] B) (hC : MeasurableSet[futureSpace P t] C) :
    ∀ᵐ d ∂(observations hP G ∘ₘ π), Q d ({p | surv P t p ≠ 0} ∩ (B ∩ C))*Q d {p | surv P t p ≠ 0} = Q d ({p | surv P t p ≠ 0} ∩ B)*Q d ({p | surv P t p ≠ 0} ∩ C) := by
  have hl := measurableSet_late t
  refine ae_posterior_split_eq (K := observation hP G)
      (K₁ := fun i p => (seen (G i) ((P p).map (cap t))).restrict (late t)ᶜ)
        (K₂ := fun i p => (seen (G i) (residual P t p)).restrict (late t)) (S := surv P t)
    (pastSpace_le hP t) (futureSpace_le hP t) (measurableSet_alive hP t) ((split_iff hP t).mp (h t)) hl (past_measurable le_rfl) (fun p => prob_le_one) (fun i => ?_) (fun i => ?_) (fun i p => ?_) (fun i p => ?_) (fun i p hp => ?_) (fun p => rfl) hQ hB hC
  · exact measurable_restricted (measurable_seen (G i) (measurable_capped t)) hl.compl
  · exact measurable_restricted (measurable_seen (G i) (measurable_residual t)) hl
  · exact (Measure.restrict_apply_le _ _).trans prob_le_one
  · exact seen_early_eq (G i) (P p) t
  · exact restrict_seen_eq_surv (G i) t hp

end NonparametricBayes.NeutralPosterior
