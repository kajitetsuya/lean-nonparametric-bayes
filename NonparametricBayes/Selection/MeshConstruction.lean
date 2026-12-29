/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.OracleAnchor

/-! # From inner mass, sieves, and transports to a tested mesh
Rousseau and Szabó, arXiv:1504.04814v3, (2.5)–(2.10),
PDF pp. 7–10. The cost of an untested inner region can be
zero by localization or paid from prior mass and envelope size.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
namespace NonparametricBayes

variable {X Θ Λ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    {P : Measure X} [IsProbabilityMeasure P] {prior : Measure Θ} [IsProbabilityMeasure prior]
    {g : X → Θ → ℝ≥0∞} {B S : Set Θ} {d : Θ → ℝ} {e : Θ → Θ → ℝ}
    {ζ c r t : ℝ}

def InnerCharge (prior : Measure Θ) (Q : Θ → Measure X)
    (B S : Set Θ) (d : Θ → ℝ) (r t : ℝ) :=
  ∃ (H : Set Θ) (v : ℝ), MeasurableSet H ∧ prior H ≤ layerDecay (v+t) ∧
    ∀ θ ∈ B ∩ S, d θ ≤ r → θ ∈ H ∧ Q θ univ ≤ ENNReal.ofReal (exp v)

omit [IsProbabilityMeasure prior] in
theorem InnerCharge.empty {Q : Θ → Measure X} (h : ∀ θ ∈ B ∩ S, r < d θ) :
    InnerCharge prior Q B S d r t :=
  ⟨∅,0,MeasurableSet.empty,by simp,fun θ hθ hd => ((h _ hθ).not_ge hd).elim⟩

omit [IsProbabilityMeasure prior] in
theorem InnerCharge.bound_le {Q : Θ → Measure X}
    (h : InnerCharge prior Q B S d r t) (hb : MeasurableSet B)
    (hs : MeasurableSet S) (hd : Measurable d) :
    (∫⁻ θ in B \ {y | y ∈ S ∧ r < d y}, Q θ univ ∂prior) ≤
      (∫⁻ θ in Sᶜ, Q θ univ ∂prior) + layerDecay t := by
  obtain ⟨H,v,_,hp,hi⟩ := h
  let D := B \ {y | y ∈ S ∧ r < d y}
  have hm : MeasurableSet D := hb.inter (hs.inter (measurableSet_lt measurable_const hd)).compl
  rw [← lintegral_add_compl _ hs.compl,compl_compl,
    Measure.restrict_restrict hs.compl,Measure.restrict_restrict hs]
  refine add_le_add (lintegral_mono' (Measure.restrict_mono inter_subset_left le_rfl) le_rfl) ?_
  have hu (θ) (hθ : θ ∈ S ∩ D) :=
    hi θ ⟨hθ.2.1,hθ.1⟩ (le_of_not_gt fun hh => hθ.2.2 ⟨hθ.1,hh⟩)
  refine (setLIntegral_mono' (hs.inter hm) (g := fun _ => ENNReal.ofReal (exp v))
    (fun θ hθ => (hu _ hθ).2)).trans ?_
  rw [setLIntegral_const]
  refine (mul_le_mul' le_rfl ((measure_mono (fun θ hθ => (hu θ hθ).1)).trans hp)).trans_eq ?_
  rw [layerDecay,layerDecay,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,
    show v + -(v+t) = -t by ring]

def MeshComponent (P : Measure X) (prior : Measure Θ)
    (B : Set Θ) (g : X → Θ → ℝ≥0∞) (t : ℝ) :=
  MeasurableSet B ∧ Measurable (Function.uncurry g) ∧
  ∃ (S : Set Θ) (d : Θ → ℝ) (e : Θ → Θ → ℝ) (ζ c r : ℝ),
    MeasurableSet S ∧ Measurable d ∧ 0 ≤ ζ ∧ 0 ≤ c ∧ 0 < r ∧ 2*t ≤ c*r^2 ∧
    TransportBands P (envelopeLaw P g) S d e ζ c r ∧
    (∫⁻ θ in Sᶜ, envelopeLaw P g θ univ ∂prior) ≤ layerDecay t ∧
    InnerCharge prior (envelopeLaw P g) B S d r t

theorem MeshComponent.testedEvidence_envelopeIntegral (h : MeshComponent P prior B g t) (ht : 1 ≤ t)
    :
    TestedEvidence P (envelopeIntegral prior B g) (2*layerDecay t) (3*layerDecay t) := by
  obtain ⟨hb,hg,S,d,e,ζ,c,r,hs,hd,hz,hc,hr,hu,hT,hout,hi⟩ := h
  have hh := (hi.bound_le hb hs hd).trans (add_le_add hout le_rfl)
  have he :=
      NonparametricBayes.testedEvidence_envelopeIntegral hb hg
        (hT.testable_setOf_and_mem hr hc hz ht hu) hh
    (hs.inter (measurableSet_lt measurable_const hd))
  rwa [show layerDecay t+(layerDecay t+layerDecay t) = 3*layerDecay t by ring] at he

/-- A possibly uncountable collection of priors is covered by
representative laws. The transport may be many-to-one. -/
theorem evidenceMesh_of_transports
    {priors : Λ → Measure Θ} (w : X → Θ → ℝ≥0∞) (hw : Measurable (Function.uncurry w))
    (D : Set Λ) (A : Λ → Set Θ) (ha : ∀ a ∈ D, MeasurableSet (A a))
    {k : ℕ} (p : Fin k → Measure Θ) [∀ i, IsProbabilityMeasure (p i)]
    (g : Fin k → X → Θ → ℝ≥0∞) (B : Fin k → Set Θ)
    (ht : 1 ≤ t) (hk : (k:ℝ) ≤ exp (t/4))
    (h : ∀ i, MeshComponent P (p i) (B i) (g i) t)
    (hc : ∀ a ∈ D, ∃ (i : Fin k) (ψ : Θ → Θ), Measurable ψ ∧ priors a = (p i).map ψ ∧
      (∀ x θ, w x (ψ θ) ≤ g i x θ) ∧ ψ ⁻¹' A a ⊆ B i) :
    EvidenceMesh P (fun a x => ∫⁻ θ in A a, w x θ ∂priors a) D t := by
  refine ⟨k,fun i => envelopeIntegral (p i) (B i) (g i),hk,
      fun i => (h i).testedEvidence_envelopeIntegral ht,?_⟩
  intro a hₐ
  obtain ⟨i,ψ,hψ,hp,hg,hs⟩ := hc a hₐ
  refine ⟨i,fun x => ?_⟩
  change (∫⁻ θ in A a, w x θ ∂priors a) ≤ envelopeIntegral (p i) (B i) (g i) x
  rw [hp]
  exact transported_evidence_le w hw ψ hψ hg _ (ha a hₐ) hs x

end NonparametricBayes
