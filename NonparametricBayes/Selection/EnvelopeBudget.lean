/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.TransportTests
public import NonparametricBayes.Fractional.RelativePosterior

/-! # Likelihood envelope budgets on a hyperparameter grid
Rousseau and Szabó, MMLE paper, (2.4)–(2.9), PDF p. 7 and
(2.10), p. 10. The envelope need not integrate to one and
can be any jointly measurable majorant. The untested part
is charged by its integrated mass.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
namespace NonparametricBayes

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]

def envelopeLaw (P : Measure X) (g : X → Θ → ℝ≥0∞) (θ : Θ) :=
  P.withDensity (fun x => g x θ)

def envelopeIntegral (prior : Measure Θ) (B : Set Θ) (g : X → Θ → ℝ≥0∞) (x : X) :=
  ∫⁻ θ in B, g x θ ∂prior

def TestedEvidence (P : Measure X) (f : X → ℝ≥0∞) (α β : ℝ≥0∞) :=
  Measurable f ∧ ∃ φ : X → ℝ≥0∞, Measurable φ ∧ (∀ x, φ x ≤ 1) ∧
    (∫⁻ x, φ x ∂P) ≤ α ∧ (∫⁻ x, (1-φ x)*f x ∂P) ≤ β

variable {P : Measure X} {prior : Measure Θ} [IsProbabilityMeasure prior]
    {g : X → Θ → ℝ≥0∞} {B S : Set Θ}

theorem TestedEvidence.tail_le {f : X → ℝ≥0∞} {α β z : ℝ≥0∞} (h : TestedEvidence P f α β)
    (hz : z ≠ 0) (ht : z ≠ ∞) :
    P {x | z ≤ f x} ≤ α + β/z := by
  obtain ⟨hm,φ,hφ,hb,h₁,h₂⟩ := h
  have he := measurableSet_le (measurable_const (a := z)) hm
  have hh (x) : {x | z ≤ f x}.indicator (1 : X → ℝ≥0∞) x ≤ φ x + z⁻¹*((1-φ x)*f x) := by
    by_cases hx : x ∈ {y | z ≤ f y}
    · rw [indicator_of_mem hx,Pi.one_apply]
      change z ≤ f x at hx
      refine (add_tsub_cancel_of_le (hb x)).ge.trans (add_le_add le_rfl ?_)
      exact (show 1-φ x = z⁻¹*((1-φ x)*z) by
        rw [mul_comm (1-φ x),← mul_assoc,ENNReal.inv_mul_cancel hz ht,one_mul]).le.trans
          (mul_le_mul' le_rfl (mul_le_mul' le_rfl hx))
    rw [indicator_of_notMem hx]
    exact bot_le
  rw [← lintegral_indicator_one he,ENNReal.div_eq_inv_mul]
  refine (lintegral_mono hh).trans ?_
  rw [lintegral_add_left hφ,lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hz)]
  exact add_le_add h₁ (mul_le_mul' le_rfl h₂)

theorem testedEvidence_envelopeIntegral [SFinite P] (hb : MeasurableSet B)
    (hg : Measurable (Function.uncurry g))
    {α β u : ℝ≥0∞} (hT : Testable P (envelopeLaw P g) S α β)
    (hu : (∫⁻ θ in B \ S, envelopeLaw P g θ univ ∂prior) ≤ u)
    (hs : MeasurableSet S) :
    TestedEvidence P (envelopeIntegral prior B g) α (β+u) := by
  obtain ⟨φ,hm,hφ,hα,hβ⟩ := hT
  refine ⟨hg.lintegral_prod_right,φ,hm,hφ,hα,?_⟩
  let v := fun x => 1 - φ x
  have hv : Measurable v := measurable_const.sub hm
  have he (x) : (1-φ x)*envelopeIntegral prior B g x =
      ∫⁻ θ in B, g x θ * v x ∂prior := by
    rw [envelopeIntegral,mul_comm,lintegral_mul_const _ (show Measurable (g x) from hg.comp measurable_prodMk_left)]
  simp_rw [he]
  rw [lintegral_lintegral_swap (show Measurable (Function.uncurry
    (fun x θ => g x θ * v x)) from hg.mul (hv.comp measurable_fst)).aemeasurable]
  have he' (θ) : (∫⁻ x, g x θ*v x ∂P) = ∫⁻ x, v x ∂envelopeLaw P g θ :=
    (lintegral_withDensity_eq_lintegral_mul _ (hg.comp measurable_prodMk_right) hv).symm
  simp_rw [he']
  rw [← lintegral_add_compl _ hs,Measure.restrict_restrict hs,Measure.restrict_restrict hs.compl,
    inter_comm Sᶜ,← Set.sdiff_eq]
  refine add_le_add ?_ (le_trans (lintegral_mono fun θ => ?_) hu)
  · refine (setLIntegral_mono' (hs.inter hb) (g := fun _ => β)
      (fun θ hθ => hβ θ hθ.1)).trans ?_
    rw [setLIntegral_const]
    exact (mul_le_mul' le_rfl prob_le_one).trans_eq (mul_one _)
  exact (lintegral_mono (g := fun _ => 1) fun _ => tsub_le_self).trans_eq lintegral_one

omit [IsProbabilityMeasure prior] in
theorem transported_evidence_le
    (w : X → Θ → ℝ≥0∞) (hw : Measurable (Function.uncurry w))
    (ψ : Θ → Θ) (hψ : Measurable ψ)
    (hg : ∀ x θ, w x (ψ θ) ≤ g x θ)
    (D : Set Θ) (hd : MeasurableSet D)
    (hs : ψ ⁻¹' D ⊆ B) (x : X) :
    (∫⁻ θ in D, w x θ ∂prior.map ψ) ≤ envelopeIntegral prior B g x := by
  rw [setLIntegral_map hd (show Measurable (w x) from hw.comp measurable_prodMk_left) hψ]
  exact (lintegral_mono (fun _ => hg _ _)).trans
    (lintegral_mono' (Measure.restrict_mono hs le_rfl) le_rfl)

end NonparametricBayes
