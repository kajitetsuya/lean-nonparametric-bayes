/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.MarkedProducts
public import NonparametricBayes.SpeciesSampling.PoissonPicks

/-! # Failures at new times and at known times
GV (2017), Section 13.4, pp. 409–412. An observation is a pair of a time and an indicator of failure. Some times are known in advance. A failure is fresh if its time is not known and no earlier failure has this time. The reference measure of the data puts a point mass on the censoring time, a point mass on every known time and on every earlier failure time, and the measure α on the new times.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.CensoredData
open FinitePoisson WeightedKernels MarkedProducts PoissonPicks

universe u v w

variable {S : Type u} {Y : Type v} [MeasurableSpace S] [MeasurableSpace Y]

/-- The failure at an observation is at a time that is neither known nor the time of an earlier failure. -/
def Fresh {J : Type*} {n : ℕ} (τ : J → S) (d : Fin n → S × Bool) (i : Fin n) : Prop := (d i).2 = true ∧ (∀ k, τ k ≠ (d i).1) ∧ ∀ j < i, ¬((d j).2 = true ∧ (d j).1 = (d i).1)

omit [MeasurableSpace S] in
theorem fresh_zero_iff {K n : ℕ} (τ : Fin K → S) (x : S × Bool) (d : Fin n → S × Bool) :
    Fresh τ (Fin.cons (α := fun _ => S × Bool) x d : Fin (n+1) → S × Bool) 0 ↔ x.2 = true ∧ ∀ k,
      τ k ≠ x.1 := by
  simp only [Fresh,Fin.cons_zero]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,fun j hj => (Fin.not_lt_zero j hj).elim⟩⟩

omit [MeasurableSpace S] in
theorem fresh_succ_iff {K n : ℕ} (τ : Fin K → S) (x : S × Bool) (d : Fin n → S × Bool) (i : Fin n) :
    Fresh τ (Fin.cons (α := fun _ => S × Bool) x d : Fin (n+1) → S × Bool) i.succ ↔ Fresh τ d i ∧
      ¬(x.2 = true ∧ x.1 = (d i).1) := by
  simp only [Fresh,Fin.cons_succ]
  refine ⟨fun h => ⟨⟨h.1,h.2.1,fun j hj => ?_⟩,?_⟩,fun h => ⟨h.1.1,h.1.2.1,fun j => ?_⟩⟩
  · have h₁ := h.2.2 j.succ (Fin.succ_lt_succ_iff.mpr hj)
    simpa only [Fin.cons_succ] using h₁
  · have h₁ := h.2.2 0 (Fin.succ_pos i)
    simpa only [Fin.cons_zero] using h₁
  · refine Fin.cases (fun _ => ?_) (fun j hj => ?_) j
    · simpa only [Fin.cons_zero] using h.2
    · simpa only [Fin.cons_succ] using h.1.2.2 j (Fin.succ_lt_succ_iff.mp hj)

omit [MeasurableSpace S] in
/-- A censored observation does not change the fresh failures. -/
theorem fresh_cons_false_iff_fresh {K n : ℕ} (τ : Fin K → S) (x : S) (d : Fin n → S × Bool)
    (i : Fin n) :
      Fresh τ (Fin.cons (α := fun _ => S × Bool) (x,false) d : Fin (n+1) → S × Bool) i.succ ↔
        Fresh τ d i := by
  rw [fresh_succ_iff]
  simp

omit [MeasurableSpace S] in
/-- A failure at a known time does not change the fresh failures. -/
theorem fresh_cons_true_iff_fresh {K n : ℕ} (τ : Fin K → S) (k : Fin K) (d : Fin n → S × Bool)
    (i : Fin n) :
      Fresh τ (Fin.cons (α := fun _ => S × Bool) (τ k,true) d : Fin (n+1) → S × Bool) i.succ ↔
        Fresh τ d i := by
  rw [fresh_succ_iff]
  exact ⟨fun h => h.1,fun h => ⟨h,fun h' => h.2.1 k h'.2⟩⟩

omit [MeasurableSpace S] in
/-- After a failure at a new time, this time is known. -/
theorem fresh_cons_true_iff_fresh_snoc {K n : ℕ} (τ : Fin K → S) (x : S) (d : Fin n → S × Bool)
    (i : Fin n) :
      Fresh τ (Fin.cons (α := fun _ => S × Bool) (x,true) d : Fin (n+1) → S × Bool) i.succ ↔
        Fresh (Fin.snoc (α := fun _ => S) τ x : Fin (K+1) → S) d i := by
  rw [fresh_succ_iff]
  simp only [Fresh,Fin.forall_fin_succ',Fin.snoc_castSucc,Fin.snoc_last,true_and]
  exact ⟨fun h => ⟨h.1.1,⟨h.1.2.1,h.2⟩,h.1.2.2⟩,fun h => ⟨⟨h.1,h.2.1.1,h.2.2⟩,h.2.1.2⟩⟩

/-- The product of the weights of the failures at the time of a point. -/
def hit {n : ℕ} (b : Fin n → S × Y → ℝ≥0∞) (d : Fin n → S × Bool) (z : S × Y) : ℝ≥0∞ := by
  classical exact ∏ i, if (d i).2 = true ∧ (d i).1 = z.1 then b i z else 1

omit [MeasurableSpace S] [MeasurableSpace Y] in
theorem hit_cons {n : ℕ} (b : Fin (n+1) → S × Y → ℝ≥0∞) (x : S × Bool) (d : Fin n → S × Bool) (z : S × Y) :
    hit b (Fin.cons (α := fun _ => S × Bool) x d) z = (by classical exact if x.2 = true ∧ x.1 = z.1 then b 0 z else 1)*hit (fun i => b i.succ) d z := by
  classical
  simp only [hit]
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]

omit [MeasurableSpace S] [MeasurableSpace Y] in
theorem hit_other_eq {n : ℕ} (b : Fin (n+1) → S × Y → ℝ≥0∞) (x : S × Bool) (d : Fin n → S × Bool)
    (z : S × Y) (h : ¬(x.2 = true ∧ x.1 = z.1)) : hit b (Fin.cons (α := fun _ => S × Bool) x d) z =
      hit (fun i => b i.succ) d z := by
  rw [hit_cons,ite_eq_right h,one_mul]

omit [MeasurableSpace S] [MeasurableSpace Y] in
theorem hit_same_eq {n : ℕ} (b : Fin (n+1) → S × Y → ℝ≥0∞) (d : Fin n → S × Bool) (z : S × Y) :
    hit b (Fin.cons (α := fun _ => S × Bool) (z.1,true) d) z =
      b 0 z*hit (fun i => b i.succ) d z := by
  rw [hit_cons,ite_eq_left ⟨rfl,rfl⟩]

theorem measurable_hit [MeasurableEq S] {n : ℕ} {b : Fin n → S × Y → ℝ≥0∞} (hb : ∀ i, Measurable (b i)) : Measurable fun p : (Fin n → S × Bool) × (S × Y) => hit b p.1 p.2 := by
  classical
  unfold hit
  refine Finset.measurable_fun_prod _ fun i _ => Measurable.ite ?_ ((hb i).comp measurable_snd) measurable_const
  have h₁ : Measurable fun p : (Fin n → S × Bool) × (S × Y) => p.1 i := (measurable_pi_apply i).comp measurable_fst
  exact (h₁.snd (measurableSet_singleton true)).inter (measurableSet_eq_fun h₁.fst measurable_snd.fst)

theorem measurableSet_fresh [MeasurableEq S] {K n : ℕ} (i : Fin n) : MeasurableSet {p : (Fin K → S) × (Fin n → S × Bool) | Fresh p.1 p.2 i} := by
  have h₁ (j : Fin n) : Measurable fun p : (Fin K → S) × (Fin n → S × Bool) => p.2 j := (measurable_pi_apply j).comp measurable_snd
  have h₂ (k : Fin K) : Measurable fun p : (Fin K → S) × (Fin n → S × Bool) => p.1 k := (measurable_pi_apply k).comp measurable_fst
  have h₀ : MeasurableSet {p : (Fin K → S) × (Fin n → S × Bool) | (p.2 i).2 = true} := (h₁ i).snd (measurableSet_singleton true)
  refine h₀.inter (MeasurableSet.inter (s₁ := {p | ∀ k, p.1 k ≠ (p.2 i).1})
    (s₂ := {p | ∀ j < i, ¬((p.2 j).2 = true ∧ (p.2 j).1 = (p.2 i).1)}) ?_ ?_)
  · have h₃ : {p : (Fin K → S) × (Fin n → S × Bool) | ∀ k, p.1 k ≠ (p.2 i).1} = ⋂ k, {p | p.1 k = (p.2 i).1}ᶜ := by ext p; simp
    have h₄ : MeasurableSet {p : (Fin K → S) × (Fin n → S × Bool) | ∀ k, p.1 k ≠ (p.2 i).1} := h₃ ▸ MeasurableSet.iInter fun k => (measurableSet_eq_fun (h₂ k) (h₁ i).fst).compl
    exact h₄
  · have h₃ : {p : (Fin K → S) × (Fin n → S × Bool) | ∀ j < i, ¬((p.2 j).2 = true ∧ (p.2 j).1 = (p.2 i).1)} = ⋂ j, ⋂ (_ : j < i), {p | (p.2 j).2 = true ∧ (p.2 j).1 = (p.2 i).1}ᶜ := by ext p; simp
    have h₄ : MeasurableSet {p : (Fin K → S) × (Fin n → S × Bool) | ∀ j < i, ¬((p.2 j).2 = true ∧ (p.2 j).1 = (p.2 i).1)} := h₃ ▸ MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (((h₁ j).snd (measurableSet_singleton true)).inter (measurableSet_eq_fun (h₁ j).fst (h₁ i).fst)).compl
    exact h₄

/-- The part of the reference law of one observation that does not add a time. -/
def knownStep (K : ℕ) (C : S) : Kernel (Fin K → S) (S × Bool) := Kernel.const _ (Measure.dirac (C,false))+Kernel.sum fun k : Fin K => Kernel.deterministic (fun τ : Fin K → S => (τ k,true)) ((measurable_pi_apply k).prodMk measurable_const)

instance (K : ℕ) (C : S) : IsSFiniteKernel (knownStep K C) := by unfold knownStep; infer_instance

theorem lintegral_knownStep (K : ℕ) (C : S) (τ : Fin K → S) {f : S × Bool → ℝ≥0∞} (hf : Measurable f) : ∫⁻ x, f x ∂knownStep K C τ = f (C,false)+∑ k, f (τ k,true) := by
  have h : knownStep K C τ = Measure.dirac (C,false)+Measure.sum fun k : Fin K => Measure.dirac (τ k,true) := by
    rw [knownStep,add_apply,Kernel.const_apply,Kernel.sum_apply]
    congr 2
  rw [h,lintegral_add_measure,lintegral_dirac' _ hf,lintegral_sum_measure,tsum_fintype]
  congr 1
  exact Finset.sum_congr rfl fun k _ => lintegral_dirac' _ hf

/-- The reference measure of the data, as a kernel in the known times. -/
def reference (α : Measure S) : ∀ {n : ℕ} (_ : Fin n → S) (K : ℕ), Kernel (Fin K → S) (Fin n → S × Bool)
  | 0, _, _ => Kernel.const _ (Measure.dirac Fin.elim0)
  | n+1, C, K =>
    (knownStep K (C 0) ⊗ₖ (reference α (fun i : Fin n => C i.succ) K).comap Prod.fst measurable_fst).map (fun p => Fin.cons (α := fun _ => S × Bool) p.1 p.2)+
      (Kernel.const _ α ⊗ₖ (reference α (fun i : Fin n => C i.succ) (K+1)).comap (fun p : (Fin K → S) × S => Fin.snoc (α := fun _ => S) p.1 p.2) (measurable_snoc K)).map (fun p => Fin.cons (α := fun _ => S × Bool) (p.1,true) p.2)

theorem isSFiniteKernel_reference (α : Measure S) [SFinite α] : ∀ {n : ℕ} (C : Fin n → S) (K : ℕ),
    IsSFiniteKernel (reference α C K)
  | 0, _, _ => by unfold reference; infer_instance
  | n+1, C, K => by
    have := isSFiniteKernel_reference α (fun i : Fin n => C i.succ) K
    have := isSFiniteKernel_reference α (fun i : Fin n => C i.succ) (K+1)
    unfold reference
    infer_instance

instance (α : Measure S) [SFinite α] {n : ℕ} (C : Fin n → S) (K : ℕ) :
    IsSFiniteKernel (reference α C K) := isSFiniteKernel_reference α C K

theorem lintegral_reference_zero (α : Measure S) (C : Fin 0 → S) {K : ℕ} (τ : Fin K → S) (f : (Fin 0 → S × Bool) → ℝ≥0∞) : ∫⁻ d, f d ∂reference α C K τ = f Fin.elim0 := by
  rw [reference,Kernel.const_apply]
  exact lintegral_dirac _ _

/-- The reference measure integrates the first observation, and then the other observations. -/
theorem lintegral_reference_succ (α : Measure S) [SFinite α] {n : ℕ} (C : Fin (n+1) → S) {K : ℕ} (τ : Fin K → S) {f : (Fin (n+1) → S × Bool) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ d, f d ∂reference α C K τ = ∫⁻ d, f (Fin.cons (α := fun _ => S × Bool) (C 0,false) d) ∂reference α (fun i : Fin n => C i.succ) K τ+
      ∑ k, ∫⁻ d, f (Fin.cons (α := fun _ => S × Bool) (τ k,true) d) ∂reference α (fun i : Fin n => C i.succ) K τ+
      ∫⁻ x, ∫⁻ d, f (Fin.cons (α := fun _ => S × Bool) (x,true) d) ∂reference α (fun i : Fin n => C i.succ) (K+1) (Fin.snoc (α := fun _ => S) τ x) ∂α := by
  have m₁ : Measurable fun p : (S × Bool) × (Fin n → S × Bool) => (Fin.cons (α := fun _ => S × Bool) p.1 p.2 : Fin (n+1) → S × Bool) := measurable_cons (S × Bool) n
  have m₂ : Measurable fun p : S × (Fin n → S × Bool) => (Fin.cons (α := fun _ => S × Bool) (p.1,true) p.2 : Fin (n+1) → S × Bool) := m₁.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have m₃ : Measurable fun p : (S × Bool) × (Fin n → S × Bool) => f (Fin.cons (α := fun _ => S × Bool) p.1 p.2) := hf.comp m₁
  have m₄ : Measurable fun p : S × (Fin n → S × Bool) => f (Fin.cons (α := fun _ => S × Bool) (p.1,true) p.2) := hf.comp m₂
  rw [reference,add_apply,lintegral_add_measure,Kernel.lintegral_map _ m₁ _ hf,Kernel.lintegral_map _ m₂ _ hf,Kernel.lintegral_compProd _ _ _ m₃,Kernel.lintegral_compProd _ _ _ m₄]
  simp only [Kernel.comap_apply,Kernel.const_apply]
  rw [lintegral_knownStep _ _ _ m₃.lintegral_prod_right']

end NonparametricBayes.CensoredData
