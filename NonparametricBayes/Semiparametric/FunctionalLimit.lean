/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.FunctionalSlices

/-! # A direct functional Bernstein–von Mises theorem
GV (2017), Corrected Theorem 12.8, pp. 371–373. Condition on the graph of the functional. The supplied conditional prior may be dependent.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LocalAsymptoticNormality

open scoped Topology

variable {J : Type*} {l : Filter J} {Ω : J → Type*} [∀ j, MeasurableSpace (Ω j)]
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {θ c : ℝ} {s I : J → ℝ} {G : ∀ j, Ω j → ℝ} {A : J → Set ℝ}
    {χ : X → ℝ}

/-- The law of the functional `χ` under the kernel `K`. -/
def projected {Z : Type*} [MeasurableSpace Z] (K : Kernel Z X) (_ : Measurable χ) :=
  K.map χ

theorem isMarkovKernel_projected {Z : Type*} [MeasurableSpace Z] (K : Kernel Z X)
    [IsMarkovKernel K] (hχ : Measurable χ) : IsMarkovKernel (projected K hχ) :=
  Kernel.IsMarkovKernel.map K hχ

attribute [instance] isMarkovKernel_projected

theorem functional_bernstein_von_mises
    {μ : ∀ j, Measure (Ω j)} [∀ j, IsProbabilityMeasure (μ j)]
    {Q : ∀ j, Kernel (Ω j) X} [∀ j, IsMarkovKernel (Q j)]
    {ρ : Measure X} [IsProbabilityMeasure ρ] {π₀ : Measure ℝ} [IsProbabilityMeasure π₀]
    {K : Kernel ℝ X} [IsMarkovKernel K]
    {L : ∀ j, Ω j → X → ℝ≥0∞} {Λ : J → Measure Y}
    {g : ∀ j, Ω j → Y → ℝ≥0∞} {p : ℝ → ℝ} {V : Set ℝ}
    {S : J → Set X} {D : J → ℝ → Set Y} {T : J → ℝ → X → Y}
    (hχ : Measurable χ) (hg : GraphPrior ρ χ π₀ K) (hθ : ∀ j, ∀ z ∈ S j, χ z ∈ A j)
    (hm : ∀ j, Measurable (G j)) (ht : TightScores l μ G)
    (hc : 0 < c) (hI : ∀ᶠ j in l, c ≤ I j) (hs : ∀ᶠ j in l, 0 < s j)
    (hA : ∀ j, MeasurableSet (A j)) (hS : ∀ j, MeasurableSet (S j))
    (hsma : Shrinks l A θ) (hbig : Exhausts l A θ s)
    (hp : Measurable p) (hp' : ContinuousAt p θ) (hp₀ : 0 < p θ) (hV : V ∈ 𝓝 θ)
    (hπ : π₀.restrict V = (volume.restrict V).withDensity (fun z => ENNReal.ofReal (p z)))
    (hvalid : Reliable l μ (fun j x =>
      Measurable (L j x) ∧ (∫⁻ z, L j x z ∂ρ) ∈ Ioo 0 ⊤ ∧
      Measurable (g j x) ∧ (∫⁻ y, g j x y ∂Λ j) ∈ Ioo 0 ⊤ ∧ Q j x = weightedUpdate ρ (L j x) ρ))
    (hmass : ∀ t : ℝ, 0 < t → Reliable l μ (fun j x => 1-t ≤ (Q j x).real (S j)))
    (himage : ∀ t : ℝ, 0 < t → Reliable l μ (fun j x =>
      ImageMass (Λ j) (g j x) (D j) (A j) t))
    (hlan : ∀ t : ℝ, 0 < t → Reliable l μ (fun j x =>
      UniformLAN K (univ ×ˢ S j) (T j) (fun z => L j x z.2) (g j x)
        (A j) θ (s j) (I j) (G j x) t))
    (htransport : ∀ t : ℝ, 0 < t → ∀ᶠ j in l,
      UniformTransport K (univ ×ˢ S j) (T j) (Λ j) (D j) (A j) θ (s j) t) :
    Tendsto (fun j => meanTV (μ j) (projected (Q j) hχ)
      (comparison θ (s j) (I j) (hm j))) l (𝓝 0) := by
  refine separated_bernstein_von_mises (μ := μ) (K := fun _ => K) (L := fun j x z => L j x z.2)
    (M := fun _ => π₀ ⊗ₘ K) (S := fun j => univ ×ˢ S j) (Λ := Λ) (g := g) (T := T)
    (D := D) hm ht hc hI hs hA (fun j => MeasurableSet.univ.prod (hS j)) hsma hbig hp hp'
    hp₀ hV hπ ?_ ?_ himage hlan htransport
  · refine hvalid.mono (.of_forall fun j x hx => ?_)
    obtain ⟨hL,he,hgm,he',hq⟩ := hx
    rw [projected,Kernel.map_apply _ hχ,hq]
    exact hg.validRow_map_weightedUpdate hχ hL he hgm he' _ _
  intro t ht'
  refine (hvalid.and (hmass t ht')).mono (.of_forall fun j x hx => ?_)
  obtain ⟨⟨hL,he,_,_,hq⟩,hr⟩ := hx
  rw [hq] at hr
  rw [hg.restriction_eq hχ hL he ρ _ (hA j) (hS j) (hθ j)]
  exact hr

end NonparametricBayes.LocalAsymptoticNormality
