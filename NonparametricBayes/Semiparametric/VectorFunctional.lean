/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.VectorLimit
public import NonparametricBayes.Semiparametric.FunctionalLimit

/-! # A Bernstein–von Mises theorem for vector-valued functionals
GV (2017), Corrected Theorem 12.8, pp. 371–373, for a functional with values in a finite-dimensional inner product space. The posterior laws of the functional converge to normal laws in expected total variation, and so the limit is joint in the coordinates. The conditional prior given the functional is supplied. For a finite prior on a nonempty standard Borel space `graphPrior` gives one. The conditions on the likelihood and the transport concern the chosen version at every point of the window.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LocalAsymptoticNormality.Vector

open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section Graph
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {ρ : Measure X}
    {π₀ : Measure E} [IsFiniteMeasure π₀] {K : Kernel E X} [IsMarkovKernel K]
    {χ : X → E} {f : X → ℝ≥0∞} {Λ : Measure Y} {g : Y → ℝ≥0∞}
    {M : Measure X} {N : Measure (E × X)}

/-- The kernel `K` is the conditional prior given the functional `χ`, whose marginal prior is
`π₀`. -/
def GraphPrior (ρ : Measure X) (χ : X → E) (π₀ : Measure E) [IsFiniteMeasure π₀]
    (K : Kernel E X) [IsMarkovKernel K] :=
  ρ.map (fun z => (χ z,z)) = π₀ ⊗ₘ K

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem graphPrior (ρ : Measure X) [IsFiniteMeasure ρ] [StandardBorelSpace X] [Nonempty X]
    (hχ : Measurable χ) : ∃ K : Kernel E X, ∃ _ : IsMarkovKernel K,
      GraphPrior ρ χ (ρ.map χ) K := by
  let J := ρ.map (fun z => (χ z,z))
  have he : J.fst = ρ.map χ := by
    unfold J
    rw [Measure.fst,Measure.map_map measurable_fst (show Measurable (fun z => (χ z,z)) from hχ.prodMk measurable_id)]
    rfl
  refine ⟨J.condKernel,inferInstance,?_⟩
  have hu := J.disintegrate J.condKernel
  rw [he] at hu
  exact hu.symm

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem GraphPrior.validRow_map_weightedUpdate (h : GraphPrior ρ χ π₀ K) (hχ : Measurable χ)
    (hf : Measurable f)
    (he : (∫⁻ z, f z ∂ρ) ∈ Ioo 0 ⊤) (hg : Measurable g)
    (hv : (∫⁻ z, g z ∂Λ) ∈ Ioo 0 ⊤) (M : Measure X) (N : Measure (E × X)) :
    ValidRow π₀ K ((weightedUpdate ρ f M).map χ) N (fun z => f z.2) Λ g := by
  have hl : Measurable (fun z : E × X => f z.2) := hf.comp measurable_snd
  refine ⟨hl,hg,?_,hv,map_weightedUpdate_eq_map_fst hχ h hf he M N⟩
  unfold GraphPrior at h
  rw [← h,lintegral_map hl (show Measurable (fun z => (χ z,z)) from hχ.prodMk measurable_id)]
  exact he

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem GraphPrior.restriction_eq (h : GraphPrior ρ χ π₀ K) (hχ : Measurable χ) (hf : Measurable f)
    (he : (∫⁻ z, f z ∂ρ) ∈ Ioo 0 ⊤) (M : Measure X) (N : Measure (E × X))
    {A : Set E} {B : Set X} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hB : ∀ z ∈ B, χ z ∈ A) :
    (weightedUpdate (π₀ ⊗ₘ K) (fun z => f z.2) N).real (region A (univ ×ˢ B)) =
      (weightedUpdate ρ f M).real B := by
  let T := fun z => (χ z,z)
  have ht : Measurable T := hχ.prodMk measurable_id
  have hl : Measurable (fun z : E × X => f z.2) := hf.comp measurable_snd
  have hu : (∫⁻ z, f z.2 ∂(π₀ ⊗ₘ K)) ∈ Ioo 0 ⊤ := by
    rw [← show ρ.map T = π₀ ⊗ₘ K from h,lintegral_map hl ht]
    exact he
  have heq : T ⁻¹' region A (univ ×ˢ B) = B := by
    ext z
    exact ⟨fun h => h.1.2,fun h => ⟨⟨mem_univ _,h⟩,hB _ h⟩⟩
  rw [← map_update ht h hl hu M N,measureReal_def,
    Measure.map_apply ht (measurableSet_region ha (MeasurableSet.univ.prod hb)),heq]
  rfl
end Graph

variable {J : Type*} {l : Filter J} {Ω : J → Type*} [∀ j, MeasurableSpace (Ω j)]
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {θ : E} {c : ℝ} {s : J → ℝ} {I : J → Information E} {G : ∀ j, Ω j → E} {A : J → Set E}
    {χ : X → E}

/-- The law of the functional `χ` under the kernel `K`. -/
def projected {Z : Type*} [MeasurableSpace Z] (K : Kernel Z X) (_ : Measurable χ) :=
  K.map χ

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem isMarkovKernel_projected {Z : Type*} [MeasurableSpace Z] (K : Kernel Z X)
    [IsMarkovKernel K] (hχ : Measurable χ) : IsMarkovKernel (projected K hχ) :=
  Kernel.IsMarkovKernel.map K hχ

attribute [instance] isMarkovKernel_projected

theorem functional_bernstein_von_mises
    {μ : ∀ j, Measure (Ω j)} [∀ j, IsProbabilityMeasure (μ j)]
    {Q : ∀ j, Kernel (Ω j) X} [∀ j, IsMarkovKernel (Q j)]
    {ρ : Measure X} [IsProbabilityMeasure ρ] {π₀ : Measure E} [IsProbabilityMeasure π₀]
    {K : Kernel E X} [IsMarkovKernel K]
    {L : ∀ j, Ω j → X → ℝ≥0∞} {Λ : J → Measure Y}
    {g : ∀ j, Ω j → Y → ℝ≥0∞} {p : E → ℝ} {V : Set E}
    {S : J → Set X} {D : J → E → Set Y} {T : J → E → X → Y}
    (hχ : Measurable χ) (hg : GraphPrior ρ χ π₀ K) (hθ : ∀ j, ∀ z ∈ S j, χ z ∈ A j)
    (hm : ∀ j, Measurable (G j)) (ht : TightScores l μ G)
    (hc : 0 < c) (hI : ∀ᶠ j in l, (I j).Floor c) (hs : ∀ᶠ j in l, 0 < s j)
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

end NonparametricBayes.LocalAsymptoticNormality.Vector
end
