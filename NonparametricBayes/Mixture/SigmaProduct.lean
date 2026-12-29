/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.Product
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! # Product densities over sigma-finite reference measures
GV (2017), Lemmas B.8 and D.6, pp. 523 and 539. Extend the earlier
probability-product identities to non-normalized factors.
-/
@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
namespace NonparametricBayes

theorem lintegral_sigma_fin {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, SigmaFinite (μ i)]
    {f : ∀ i, X i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ) = ∏ i, ∫⁻ y, f i y ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := (measurePreserving_piFinSuccAbove μ 0).symm
    rw [← he.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.prod_univ_succ, Fin.insertNth_zero]
    simp only [Fin.zero_succAbove]
    have : ∀ j : Fin n, SigmaFinite (μ j.succ) := fun j => inferInstanceAs (SigmaFinite (μ (Fin.succ j)))
    let g := fun y : ∀ i : Fin n, X i.succ => ∏ i, f i.succ (y i)
    have hg : Measurable g := Finset.measurable_prod _ fun i _ =>
      (hf i.succ).comp (measurable_pi_apply i)
    change (∫⁻ z, f 0 z.1 * g z.2 ∂(μ 0).prod (Measure.pi (fun j : Fin n => μ j.succ))) = _
    rw [lintegral_prod_mul (hf 0).aemeasurable hg.aemeasurable]
    exact congrArg (_ * ·) (ih (μ := fun i => μ i.succ) (fun i => hf i.succ))

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {P Q : ∀ i, Measure (X i)} [∀ i, SigmaFinite (P i)] [∀ i, SigmaFinite (Q i)]

theorem lintegral_sigma_pi {f : ∀ i, X i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x, ∏ i, f i (x i) ∂Measure.pi P) = ∏ i, ∫⁻ y, f i y ∂P i := by
  let e := (Fintype.equivFin ι).symm
  rw [← (measurePreserving_piCongrLeft P e).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _)]
  simp_rw [← e.prod_comp,MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_apply]
  exact lintegral_sigma_fin (μ := fun i => P (e i)) (fun i => hf (e i))

/-- A coordinatewise change of reference produces the full product law.
No reverse domination is required. -/
theorem pi_withDensity_sigma_eq {f : ∀ i, X i → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    (hd : ∀ i, (Q i).withDensity (f i) = P i) :
    (Measure.pi Q).withDensity (fun x => ∏ i, f i (x i)) = Measure.pi P := by
  classical
  symm
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  let g := fun i => (s i).indicator (f i)
  calc
    _ = ∫⁻ x, ∏ i, g i (x i) ∂Measure.pi Q := by
      refine lintegral_congr fun x => ?_
      by_cases h : ∀ i, x i ∈ s i
      · rw [indicator_of_mem (show x ∈ univ.pi s from fun i _ => h i)]
        exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (h i) (f i)).symm
      · have hh : x ∉ univ.pi s := fun hx => h fun i => hx i (mem_univ i)
        rw [indicator_of_notMem hh]
        push Not at h
        obtain ⟨i, hi⟩ := h
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi (f i))).symm
    _ = _ := by
      rw [lintegral_sigma_pi (f := g) (fun i => (hf i).indicator (hs i))]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← hd i, withDensity_apply _ (hs i)]
      exact lintegral_indicator (hs i) (f i)

/-- Radon–Nikodym representation of a product of absolutely continuous laws. -/
theorem pi_density_eq_sigma (h : ∀ i, P i ≪ Q i) :
    (Measure.pi Q).withDensity (fun x => ∏ i, (P i).rnDeriv (Q i) (x i)) = Measure.pi P :=
  pi_withDensity_sigma_eq (fun i => Measure.measurable_rnDeriv (P i) (Q i))
    (fun i => Measure.withDensity_rnDeriv_eq _ _ (h i))

theorem absolutelyContinuous_pi_sigma (h : ∀ i, P i ≪ Q i) : Measure.pi P ≪ Measure.pi Q := by
  rw [← pi_density_eq_sigma h]
  exact withDensity_absolutelyContinuous _ _

theorem rnDeriv_pi_sigma_ae_eq (h : ∀ i, P i ≪ Q i) :
    (Measure.pi P).rnDeriv (Measure.pi Q) =ᵐ[Measure.pi Q]
      fun x => ∏ i, (P i).rnDeriv (Q i) (x i) := by
  rw [← pi_density_eq_sigma h]
  exact Measure.rnDeriv_withDensity _ (Finset.measurable_prod _ fun i _ =>
    (Measure.measurable_rnDeriv _ _).comp (measurable_pi_apply i))
end NonparametricBayes
