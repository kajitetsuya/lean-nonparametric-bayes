/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.FunctionalLimit
public import NonparametricBayes.Semiparametric.StrictShift

/-! # Strict semiparametric Bernstein–von Mises under independent priors
GV (2017), Corrected Theorem 12.9, pp. 375–376. The same anchor likelihood governs the translated nuisance image and the LAN ratio.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LocalAsymptoticNormality

open scoped Topology

variable {J : Type*} {l : Filter J} {Ω : J → Type*} [∀ j, MeasurableSpace (Ω j)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [MeasurableAdd₂ E]
    {θ c : ℝ} {s I : J → ℝ} {G : ∀ j, Ω j → ℝ} {A : J → Set ℝ}

theorem strict_bernstein_von_mises
    {μ : ∀ j, Measure (Ω j)} [∀ j, IsProbabilityMeasure (μ j)]
    {Q : ∀ j, Kernel (Ω j) (ℝ × E)} [∀ j, IsMarkovKernel (Q j)]
    {π₀ : Measure ℝ} [IsProbabilityMeasure π₀] {Λ : Measure E} [IsProbabilityMeasure Λ]
    {L : ∀ j, Ω j → ℝ × E → ℝ≥0∞} {p : ℝ → ℝ} {V : Set ℝ}
    {S : J → Set E} {b : J → E}
    (hm : ∀ j, Measurable (G j)) (ht : TightScores l μ G)
    (hc : 0 < c) (hI : ∀ᶠ j in l, c ≤ I j) (hs : ∀ᶠ j in l, 0 < s j)
    (hA : ∀ j, MeasurableSet (A j)) (hS : ∀ j, MeasurableSet (S j))
    (hsma : Shrinks l A θ) (hbig : Exhausts l A θ s)
    (hp : Measurable p) (hp' : ContinuousAt p θ) (hp₀ : 0 < p θ) (hV : V ∈ 𝓝 θ)
    (hπ : π₀.restrict V = (volume.restrict V).withDensity (fun z => ENNReal.ofReal (p z)))
    (hvalid : Reliable l μ (fun j x =>
      Measurable (L j x) ∧ (∫⁻ z, L j x z ∂π₀.prod Λ) ∈ Ioo 0 ⊤ ∧
      (∫⁻ y, L j x (θ,y) ∂Λ) ∈ Ioo 0 ⊤ ∧
      Q j x = weightedUpdate (π₀.prod Λ) (L j x) (π₀.prod Λ)))
    (hmass : ∀ t : ℝ, 0 < t → Reliable l μ (fun j x =>
      1-t ≤ (Q j x).real (region (A j) (univ ×ˢ S j))))
    (himage : ∀ t : ℝ, 0 < t → Reliable l μ (fun j x =>
      ImageMass Λ (fun y => L j x (θ,y)) (fun z => plus θ (b j) z '' S j) (A j) t))
    (hlan : ∀ t : ℝ, 0 < t → Reliable l μ (fun j x =>
      ∀ z ∈ A j, LAN Λ (S j) (plus θ (b j) z) (fun y => L j x (z,y))
        (fun y => L j x (θ,y)) (quadratic θ (s j) (I j) (G j x) z)
        (t*weight θ (s j) z)))
    (htransport : ∀ t : ℝ, 0 < t → ∀ᶠ j in l, ∀ z ∈ A j,
      ∃ d : E → ℝ≥0∞, Λ.map (plus θ (b j) z) = Λ.withDensity d ∧
      ∀ᵐ y ∂Λ.restrict (plus θ (b j) z '' S j),
        tilt (-(t*weight θ (s j) z)) ≤ d y ∧ d y ≤ tilt (t*weight θ (s j) z)) :
    Tendsto (fun j => meanTV (μ j) (projected (Q j) measurable_fst)
      (comparison θ (s j) (I j) (hm j))) l (𝓝 0) := by
  refine separated_bernstein_von_mises (μ := μ) (K := fun _ => Kernel.const ℝ Λ) (L := L)
    (M := fun _ => π₀.prod Λ) (S := fun j => univ ×ˢ S j) (Λ := fun _ => Λ)
    (g := fun j x y => L j x (θ,y)) (T := fun j => plus θ (b j))
    (D := fun j z => plus θ (b j) z '' S j)
    hm ht hc hI hs hA (fun j => MeasurableSet.univ.prod (hS j)) hsma hbig hp hp'
    hp₀ hV hπ ?_ ?_ himage ?_ ?_
  · refine hvalid.mono (.of_forall fun j x hx => ?_)
    obtain ⟨hL,he,he',hq⟩ := hx
    rw [ValidRow,Measure.compProd_const,projected,Kernel.map_apply _ measurable_fst,hq]
    exact ⟨hL,hL.comp measurable_prodMk_left,he,he',rfl⟩
  · intro t ht'
    refine (hvalid.and (hmass t ht')).mono (.of_forall fun j x hx => ?_)
    obtain ⟨⟨_,_,_,hq⟩,hr⟩ := hx
    rw [Measure.compProd_const,← hq]
    exact hr
  · intro t ht'
    refine (hlan t ht').mono (.of_forall fun j x hx z hz => ?_)
    have hu : Prod.mk z ⁻¹' (univ ×ˢ S j) = S j := by ext;simp
    rw [Kernel.const_apply,hu]
    exact hx z hz
  intro t ht'
  exact (htransport t ht').mono fun j hj => uniformTransport_const_real (hS j) hj

end NonparametricBayes.LocalAsymptoticNormality
