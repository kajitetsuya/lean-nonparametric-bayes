/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.CensoredData

/-! # The support of the reference measure for censored data
GV (2017), Section 13.4, pp. 409–412. Under the reference measure, a censored observation is recorded at its censoring time, and the times of the fresh failures avoid every null set of the base measure.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes.ReferenceSupport
open WeightedKernels PoissonPicks CensoredData

universe u
variable {S : Type u} [MeasurableSpace S]

/-- A property holds almost everywhere if it holds in each of the three cases for the first observation. -/
theorem ae_succ (α : Measure S) [SFinite α] {n : ℕ} (C : Fin (n+1) → S) {K : ℕ} (τ : Fin K → S) {p : (Fin (n+1) → S × Bool) → Prop} (hp : MeasurableSet {d | p d})
    (h₁ : ∀ᵐ d ∂reference α (fun i : Fin n => C i.succ) K τ, p (Fin.cons (α := fun _ => S × Bool) (C 0,false) d))
    (h₂ : ∀ k, ∀ᵐ d ∂reference α (fun i : Fin n => C i.succ) K τ, p (Fin.cons (α := fun _ => S × Bool) (τ k,true) d))
    (h₃ : ∀ᵐ x ∂α, ∀ᵐ d ∂reference α (fun i : Fin n => C i.succ) (K+1) (Fin.snoc (α := fun _ => S) τ x), p (Fin.cons (α := fun _ => S × Bool) (x,true) d)) :
    ∀ᵐ d ∂reference α C K τ, p d := by
  classical
  have hq (x : S × Bool) {μ : Measure (Fin n → S × Bool)} (h : ∀ᵐ d ∂μ, p (Fin.cons (α := fun _ => S × Bool) x d)) : ∫⁻ d, {d | p d}ᶜ.indicator (1 : (Fin (n+1) → S × Bool) → ℝ≥0∞) (Fin.cons (α := fun _ => S × Bool) x d) ∂μ = 0 :=
    (lintegral_congr_ae (h.mono fun d hd => indicator_of_notMem (s := {d | p d}ᶜ) (fun h => h hd) _)).trans lintegral_zero
  have hm : Measurable ({d | p d}ᶜ.indicator (1 : (Fin (n+1) → S × Bool) → ℝ≥0∞)) := measurable_one.indicator hp.compl
  change reference α C K τ {d | p d}ᶜ = 0
  rw [← lintegral_indicator_one hp.compl,lintegral_reference_succ α C τ hm,hq _ h₁,zero_add,Finset.sum_eq_zero fun k _ => hq _ (h₂ k),zero_add]
  exact (lintegral_congr_ae (h₃.mono fun x hx => hq _ hx)).trans lintegral_zero

variable [MeasurableEq S]

/-- Censored observations are at their censoring times, and fresh failures avoid the null set A. -/
def Regular {K n : ℕ} (C : Fin n → S) (A : Set S) (τ : Fin K → S) (d : Fin n → S × Bool) : Prop := ∀ i, ((d i).2 = false → (d i).1 = C i) ∧ (Fresh τ d i → (d i).1 ∉ A)

theorem measurableSet_regular {K n : ℕ} (C : Fin n → S) {A : Set S} (hA : MeasurableSet A) (τ : Fin K → S) : MeasurableSet {d | Regular C A τ d} := by
  have h (i : Fin n) : MeasurableSet {d : Fin n → S × Bool | ((d i).2 = false → (d i).1 = C i) ∧ (Fresh τ d i → (d i).1 ∉ A)} := by
    have m : Measurable fun d : Fin n → S × Bool => d i := measurable_pi_apply i
    have h₁ : MeasurableSet {d : Fin n → S × Bool | (d i).2 = false} := m.snd (measurableSet_singleton false)
    have h₂ : MeasurableSet {d : Fin n → S × Bool | (d i).1 = C i} := measurableSet_eq_fun m.fst measurable_const
    have h₃ : MeasurableSet {d : Fin n → S × Bool | Fresh τ d i} := measurable_prodMk_left (x := τ) (measurableSet_fresh i)
    exact (h₁.imp h₂).inter (h₃.imp (m.fst hA.compl))
  have h' : {d | Regular C A τ d} = ⋂ i, {d : Fin n → S × Bool | ((d i).2 = false → (d i).1 = C i) ∧ (Fresh τ d i → (d i).1 ∉ A)} := by
    ext d
    simp only [mem_iInter]
    rfl
  rw [h']
  exact MeasurableSet.iInter h

theorem ae_regular {α : Measure S} [SFinite α] {A : Set S} (hA : MeasurableSet A) (h₀ : α A = 0) {n : ℕ} (C : Fin n → S) {K : ℕ} (τ : Fin K → S) : ∀ᵐ d ∂reference α C K τ, Regular C A τ d := by
  induction n generalizing K with
  | zero => exact ae_of_all _ fun d i => i.elim0
  | succ n ih =>
    refine ae_succ α C τ (measurableSet_regular C hA τ) ?_ (fun k => ?_) ?_
    · refine (ih (fun i => C i.succ) τ).mono fun d hd i => ?_
      refine Fin.cases ?_ (fun i => ?_) i
      · exact ⟨fun _ => rfl,fun h => absurd ((fresh_zero_iff τ (C 0,false) d).mp h).1 (by simp)⟩
      · exact ⟨(hd i).1,fun h => (hd i).2 ((fresh_cons_false_iff_fresh τ (C 0) d i).mp h)⟩
    · refine (ih (fun i => C i.succ) τ).mono fun d hd i => ?_
      refine Fin.cases ?_ (fun i => ?_) i
      · exact ⟨fun h => absurd h (by simp),
          fun h => absurd rfl (((fresh_zero_iff τ (τ k,true) d).mp h).2 k)⟩
      · exact ⟨(hd i).1,fun h => (hd i).2 ((fresh_cons_true_iff_fresh τ k d i).mp h)⟩
    · refine (measure_eq_zero_iff_ae_notMem.mp h₀).mono fun x hx => ?_
      refine (ih (fun i => C i.succ) (Fin.snoc (α := fun _ => S) τ x)).mono fun d hd i => ?_
      refine Fin.cases ?_ (fun i => ?_) i
      · exact ⟨fun h => absurd h (by simp),fun _ => hx⟩
      · exact ⟨(hd i).1,fun h => (hd i).2 ((fresh_cons_true_iff_fresh_snoc τ x d i).mp h)⟩

end NonparametricBayes.ReferenceSupport
