/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.MeshConstruction

/-! # Building the two hyperparameter meshes
Rousseau and Szabó, arXiv:1504.04814v3, Theorem 2.1 and
Corollary 2.1, PDF pp. 7–10. Total marginal likelihoods
only require suppression of the untested inner ball. A
selected posterior tail instead needs control of its pullback.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
namespace NonparametricBayes

variable {X Θ Λ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    {P : Measure X} [IsProbabilityMeasure P]
    {k : ℕ} {D : Set Λ} {t c ζ : ℝ} {d : Θ → ℝ} {e : Θ → Θ → ℝ}
    {prior : Λ → Measure Θ} [∀ a, IsProbabilityMeasure (prior a)]
    {w : X → Θ → ℝ≥0∞} {g : Fin k → X → Θ → ℝ≥0∞}
    {S : Fin k → Set Θ} {r : Fin k → ℝ}

/-- The marginal likelihood of the hyperparameter `a` at the observation `x`. -/
def marginal (prior : Λ → Measure Θ) (w : X → Θ → ℝ≥0∞) (a : Λ) (x : X) :=
  ∫⁻ θ, w x θ ∂prior a

/-- The marginal likelihood of the hyperparameter `a`, restricted to parameters in `D`. -/
def restrictedMarginal (prior : Λ → Measure Θ) (w : X → Θ → ℝ≥0∞)
    (D : Set Θ) (a : Λ) (x : X) := ∫⁻ θ in D, w x θ ∂prior a

theorem bad_evidence_mesh (hw : Measurable (Function.uncurry w))
    (hζ : 0 ≤ ζ) (hc : 0 ≤ c) (hd : Measurable d)
    (ht : 1 ≤ t) (hk : (k:ℝ) ≤ exp (t/4))
    (a : Fin k → Λ) (hg : ∀ i, Measurable (Function.uncurry (g i)))
    (hs : ∀ i, MeasurableSet (S i)) (hr : ∀ i, 0 < r i ∧ 2*t ≤ c*(r i)^2)
    (hb : ∀ i, TransportBands P (envelopeLaw P (g i)) (S i) d e ζ c (r i))
    (hout : ∀ i, (∫⁻ θ in (S i)ᶜ, envelopeLaw P (g i) θ univ ∂prior (a i)) ≤ layerDecay t)
    {N : Fin k → Set Θ} (hn : ∀ i, MeasurableSet (N i))
    (hsep : ∀ i, ∀ θ ∈ S i, θ ∉ N i → r i < d θ)
    {u : Fin k → ℝ} (hm : ∀ i, prior (a i) (N i) ≤ layerDecay (2*u i))
    (hu : ∀ i, t ≤ u i)
    (hnear : ∀ i, ∀ θ ∈ S i ∩ N i, envelopeLaw P (g i) θ univ ≤ ENNReal.ofReal (exp (u i)))
    (hmap : ∀ b ∈ D, ∃ (i : Fin k) (ψ : Θ → Θ), Measurable ψ ∧
      prior b = (prior (a i)).map ψ ∧ ∀ x θ, w x (ψ θ) ≤ g i x θ) :
    EvidenceMesh P (marginal prior w) D t := by
  have h (i) : MeshComponent P (prior (a i)) univ (g i) t := by
    refine ⟨MeasurableSet.univ,hg i,S i,d,e,ζ,c,r i,hs i,hd,hζ,hc,(hr i).1,(hr i).2,
      hb i,hout i,S i ∩ N i,u i,(hs i).inter (hn i),?_,?_⟩
    · exact ((measure_mono inter_subset_right).trans (hm i)).trans
        (transport_decay_mono (by linarith [hu i]))
    intro θ hθ hlow
    have h₁ : θ ∈ S i ∩ N i :=
      ⟨hθ.2,Classical.byContradiction fun hn' => (hsep i θ hθ.2 hn').not_ge hlow⟩
    exact ⟨h₁,hnear i θ h₁⟩
  have hh := evidenceMesh_of_transports (priors := prior) w hw D (fun _ => univ)
    (fun _ _ => MeasurableSet.univ) (fun i => prior (a i)) g (fun _ => univ) ht hk h
    (fun b hb' => by
      obtain ⟨i,ψ,hψ,he,hi⟩ := hmap b hb'
      exact ⟨i,ψ,hψ,he,hi,subset_univ _⟩)
  simp only [setLIntegral_univ] at hh
  exact hh

theorem good_evidence_mesh (hw : Measurable (Function.uncurry w))
    (hζ : 0 ≤ ζ) (hc : 0 ≤ c) (hd : Measurable d)
    (ht : 1 ≤ t) (hk : (k:ℝ) ≤ exp (t/4))
    (a : Fin k → Λ) (hg : ∀ i, Measurable (Function.uncurry (g i)))
    (hs : ∀ i, MeasurableSet (S i)) (hr : ∀ i, 0 < r i ∧ 2*t ≤ c*(r i)^2)
    (hb : ∀ i, TransportBands P (envelopeLaw P (g i)) (S i) d e ζ c (r i))
    (hout : ∀ i, (∫⁻ θ in (S i)ᶜ, envelopeLaw P (g i) θ univ ∂prior (a i)) ≤ layerDecay t)
    {v : ℝ}
    (hmap : ∀ b ∈ D, ∃ (i : Fin k) (ψ : Θ → Θ), Measurable ψ ∧
      prior b = (prior (a i)).map ψ ∧ (∀ x θ, w x (ψ θ) ≤ g i x θ) ∧
      ∀ θ ∈ S i, d θ ≤ r i → d (ψ θ) < v) :
    EvidenceMesh P (restrictedMarginal prior w {θ | v ≤ d θ}) D t := by
  let B := fun i => (S i)ᶜ ∪ {θ | r i < d θ}
  have h (i) : MeshComponent P (prior (a i)) (B i) (g i) t := by
    refine ⟨(hs i).compl.union (measurableSet_lt measurable_const hd),hg i,S i,d,e,ζ,c,r i,
      hs i,hd,hζ,hc,(hr i).1,(hr i).2,hb i,hout i,InnerCharge.empty ?_⟩
    exact fun θ hθ => hθ.1.resolve_left (fun h' => h' hθ.2)
  refine evidenceMesh_of_transports w hw D (fun _ => {θ | v ≤ d θ})
    (fun _ _ => measurableSet_le measurable_const hd) (fun i => prior (a i)) g B ht hk h ?_
  intro b hb'
  obtain ⟨i,ψ,hψ,he,hi,hsmall⟩ := hmap b hb'
  refine ⟨i,ψ,hψ,he,hi,?_⟩
  intro θ hθ
  by_cases hh : θ ∈ S i
  · exact Or.inr (lt_of_not_ge fun hu => (hsmall θ hh hu).not_ge hθ)
  exact Or.inl hh

end NonparametricBayes
