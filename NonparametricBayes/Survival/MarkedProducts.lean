/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.SpeciesSampling.WeightedKernels

/-! # Products of σ-finite measures with weights
GV (2017), Section 13.4, pp. 410–412. Independent variables stay independent if their product measure is multiplied by a weight in product form. The mean over independent variables is measurable in a parameter of their laws. The measures may be infinite.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.MarkedProducts
open WeightedKernels

universe v w

variable {Y : Type v} {T : Type w} [MeasurableSpace Y] [MeasurableSpace T]

theorem lintegral_cons {K : ℕ} (μ : Fin (K+1) → Measure T) [∀ j, SigmaFinite (μ j)] {f : (Fin (K+1) → T) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂(Measure.pi μ) = ∫⁻ a, ∫⁻ y, f (Fin.cons (α := fun _ => T) a y) ∂(Measure.pi fun j : Fin K => μ j.succ) ∂μ 0 := by
  have h₁ := (measurePreserving_piFinSuccAbove μ 0).symm
  simp only [Fin.succAbove_zero] at h₁
  rw [← h₁.lintegral_comp hf]
  have h₂ : Measurable fun p : T × (Fin K → T) => f (Fin.cons (α := fun _ => T) p.1 p.2) := hf.comp (measurable_cons T K)
  have h₃ (p : T × (Fin K → T)) : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K+1) => T) 0).symm p = Fin.cons (α := fun _ => T) p.1 p.2 := Fin.insertNth_zero' (β := T) p.1 p.2
  simp_rw [h₃]
  exact lintegral_prod (μ := μ 0) (ν := Measure.pi fun j : Fin K => μ j.succ) _ h₂.aemeasurable

/-- Weights in product form and independent points. -/
theorem weighted_pi_eq {K : ℕ} (μ : Fin K → Measure T) [∀ j, SigmaFinite (μ j)]
    (J : Fin K → Measure T) [∀ j, IsProbabilityMeasure (J j)] {w : Fin K → T → ℝ≥0∞}
      (hw : ∀ j, Measurable (w j)) {κ : Fin K → ℝ≥0∞}
    (h : ∀ j, ∀ f : T → ℝ≥0∞, Measurable f → ∫⁻ s, w j s*f s ∂μ j = κ j*∫⁻ s, f s ∂J j) {H : (Fin K → T) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ s, (∏ j, w j (s j))*H s ∂(Measure.pi μ) = (∏ j, κ j)*∫⁻ s, H s ∂(Measure.pi J) := by
  induction K with
  | zero => rw [Measure.pi_of_empty _ Fin.elim0,Measure.pi_of_empty _ Fin.elim0,lintegral_dirac,lintegral_dirac,Fin.prod_univ_zero,Fin.prod_univ_zero]
  | succ K ih =>
    have h₁ : Measurable fun s : Fin (K+1) → T => (∏ j, w j (s j))*H s := (Finset.measurable_fun_prod _ fun j _ => (hw j).comp (measurable_pi_apply j)).mul hH
    have h₂ : Measurable fun p : T × (Fin K → T) => H (Fin.cons (α := fun _ => T) p.1 p.2) := hH.comp (measurable_cons T K)
    have h₃ : Measurable fun a => ∫⁻ s, H (Fin.cons (α := fun _ => T) a s) ∂(Measure.pi fun j : Fin K => J j.succ) := h₂.lintegral_prod_right'
    rw [lintegral_cons μ h₁,lintegral_cons J hH,Fin.prod_univ_succ]
    have h₄ (a : T) : ∫⁻ s, (∏ j, w j ((Fin.cons (α := fun _ => T) a s : Fin (K+1) → T) j))*H (Fin.cons (α := fun _ => T) a s) ∂(Measure.pi fun j : Fin K => μ j.succ) =
        (∏ j : Fin K, κ j.succ)*(w 0 a*∫⁻ s, H (Fin.cons (α := fun _ => T) a s) ∂(Measure.pi fun j : Fin K => J j.succ)) := by
      simp_rw [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,mul_assoc]
      have h₆ : Measurable fun s : Fin K → T => H (Fin.cons (α := fun _ => T) a s) := h₂.comp measurable_prodMk_left
      have h₅ : Measurable fun s : Fin K → T => (∏ j : Fin K, w j.succ (s j))*H (Fin.cons (α := fun _ => T) a s) := (Finset.measurable_fun_prod _ fun j _ => (hw j.succ).comp (measurable_pi_apply j)).mul h₆
      rw [lintegral_const_mul _ h₅,ih (fun j => μ j.succ) (fun j => J j.succ) (fun j => hw j.succ) (fun j => h j.succ) h₆]
      exact mul_left_comm _ _ _
    simp_rw [h₄]
    have h₅ : Measurable fun a => w 0 a*∫⁻ s, H (Fin.cons (α := fun _ => T) a s) ∂(Measure.pi fun j : Fin K => J j.succ) := (hw 0).mul h₃
    rw [lintegral_const_mul _ h₅,h 0 _ h₃,mul_left_comm,← mul_assoc,mul_assoc (κ 0)]

/-- The mean over independent variables is measurable in a parameter. -/
theorem measurable_pi_lift {A : Type (max w v)} [MeasurableSpace A] {K : ℕ} (κ : Fin K → Kernel A Y) [∀ j, IsSFiniteKernel (κ j)] [∀ j p, SigmaFinite (κ j p)] {G : A × (Fin K → Y) → ℝ≥0∞} (hG : Measurable G) :
    Measurable fun p => ∫⁻ s, G (p,s) ∂(Measure.pi fun j => κ j p) := by
  induction K generalizing A with
  | zero =>
    have h (p : A) : ∫⁻ s, G (p,s) ∂(Measure.pi fun j => κ j p) = G (p,Fin.elim0) := by rw [Measure.pi_of_empty _ Fin.elim0,lintegral_dirac]
    simp_rw [h]
    exact hG.comp (measurable_id.prodMk measurable_const)
  | succ K ih =>
    have h (p : A) : ∫⁻ s, G (p,s) ∂(Measure.pi fun j => κ j p) = ∫⁻ a, ∫⁻ s, G (p,Fin.cons (α := fun _ => Y) a s) ∂(Measure.pi fun j : Fin K => κ j.succ p) ∂κ 0 p :=
      lintegral_cons (fun j => κ j p) (f := fun s => G (p,s)) (hG.comp measurable_prodMk_left)
    simp_rw [h]
    have h₁ : Measurable fun q : (A × Y) × (Fin K → Y) => G (q.1.1,Fin.cons (α := fun _ => Y) q.1.2 q.2) := hG.comp (measurable_fst.fst.prodMk ((measurable_cons Y K).comp (measurable_fst.snd.prodMk measurable_snd)))
    let κ' (j : Fin K) : Kernel (A × Y) Y := (κ j.succ).comap Prod.fst measurable_fst
    have h₀ (j : Fin K) (p : A × Y) : SigmaFinite (κ' j p) := by
      change SigmaFinite (κ j.succ p.1)
      infer_instance
    have h₂ : Measurable fun q : A × Y => ∫⁻ s, G (q.1,Fin.cons (α := fun _ => Y) q.2 s) ∂(Measure.pi fun j : Fin K => κ j.succ q.1) := ih (A := A × Y) κ' h₁
    exact h₂.lintegral_kernel_prod_right' (κ := κ 0)

/-- The mean over independent variables is measurable in a parameter. -/
theorem measurable_pi_kernel {A : Type w} [MeasurableSpace A] {K : ℕ} (κ : Fin K → Kernel A Y) [∀ j, IsSFiniteKernel (κ j)] [∀ j p, SigmaFinite (κ j p)] {G : A × (Fin K → Y) → ℝ≥0∞} (hG : Measurable G) :
    Measurable fun p => ∫⁻ s, G (p,s) ∂(Measure.pi fun j => κ j p) := by
  let κ' (j : Fin K) : Kernel (A × PUnit.{v+1}) Y := (κ j).comap Prod.fst measurable_fst
  have h₀ (j : Fin K) (p : A × PUnit.{v+1}) : SigmaFinite (κ' j p) := by
    change SigmaFinite (κ j p.1)
    infer_instance
  have h₁ : Measurable fun q : (A × PUnit.{v+1}) × (Fin K → Y) => G (q.1.1,q.2) := hG.comp (measurable_fst.fst.prodMk measurable_snd)
  have h₂ : Measurable fun p : A × PUnit.{v+1} => ∫⁻ s, G (p.1,s) ∂(Measure.pi fun j => κ j p.1) := measurable_pi_lift.{v,w} (A := A × PUnit.{v+1}) κ' h₁
  have h₃ : Measurable fun p : A => (p,PUnit.unit.{v+1}) := measurable_id.prodMk measurable_const
  exact h₂.comp h₃

end NonparametricBayes.MarkedProducts
