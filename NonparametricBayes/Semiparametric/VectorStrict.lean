/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.VectorFunctional
public import NonparametricBayes.Semiparametric.StrictLimit

/-! # Strict semiparametric models with a vector parameter
GV (2017), Corrected Theorem 12.9, pp. 375–376, for a vector parameter with a prior that is independent of the nuisance prior. The shift direction, in applications the least favorable direction, is a continuous linear map from the parameter space to the nuisance space, which may depend on the sample size.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LocalAsymptoticNormality.Vector

open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section Shift
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The shift of the nuisance parameter in the least favorable direction, which is a linear map of the parameter. -/
def plus (θ : E) (b : E →L[ℝ] F) (t : E) (x : F) := x+b (t-θ)

variable [MeasurableSpace F] [MeasurableAdd₂ F] {M : Measure F} {S : Set F} {θ : E} {s t : ℝ} {b : E →L[ℝ] F} {A : Set E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem measurableSet_image_plus (hs : MeasurableSet S) (θ z : E) (b : E →L[ℝ] F) :
    MeasurableSet (plus θ b z '' S) :=
  (MeasurableEquiv.addRight (b (z-θ))).measurableSet_image.mpr hs

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem shift_transport (hS : MeasurableSet S) {d : F → ℝ≥0∞} {z : E} {c : ℝ}
    (hl : M.map (plus θ b z) = M.withDensity d)
    (hd : ∀ᵐ y ∂M.restrict (plus θ b z '' S), tilt (-c) ≤ d y ∧ d y ≤ tilt c) :
    Transport M S (plus θ b z) M (plus θ b z '' S) c := by
  have hi : Function.Injective (plus θ b z) := fun _ _ h => add_right_cancel h
  have he : S =ᵐ[M] plus θ b z ⁻¹' (plus θ b z '' S) :=
    .of_forall fun x => by rw [hi.preimage_image S]
  exact Transport.of_full (measurable_id.add measurable_const)
    (measurableSet_image_plus hS _ _ _) hl he hd

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem uniformTransport_const (hS : MeasurableSet S)
    (h : ∀ z ∈ A, ∃ d : F → ℝ≥0∞, M.map (plus θ b z) = M.withDensity d ∧
      ∀ᵐ y ∂M.restrict (plus θ b z '' S), tilt (-(t*weight θ s z)) ≤ d y ∧
        d y ≤ tilt (t*weight θ s z)) :
    UniformTransport (Kernel.const E M) (univ ×ˢ S) (plus θ b) M
      (fun z => plus θ b z '' S) A θ s t := by
  intro z hz
  obtain ⟨d,hl,hd⟩ := h z hz
  have hu : Prod.mk z ⁻¹' (univ ×ˢ S) = S := by ext;simp
  rw [Kernel.const_apply,hu]
  exact ⟨measurable_id.add measurable_const,shift_transport hS hl hd⟩
end Shift

variable {J : Type*} {l : Filter J} {Ω : J → Type*} [∀ j, MeasurableSpace (Ω j)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [MeasurableAdd₂ F]
    {θ : E} {c : ℝ} {s : J → ℝ} {I : J → Information E} {G : ∀ j, Ω j → E} {A : J → Set E}

theorem strict_bernstein_von_mises
    {μ : ∀ j, Measure (Ω j)} [∀ j, IsProbabilityMeasure (μ j)]
    {Q : ∀ j, Kernel (Ω j) (E × F)} [∀ j, IsMarkovKernel (Q j)]
    {π₀ : Measure E} [IsProbabilityMeasure π₀] {Λ : Measure F} [IsProbabilityMeasure Λ]
    {L : ∀ j, Ω j → E × F → ℝ≥0∞} {p : E → ℝ} {V : Set E}
    {S : J → Set F} {b : J → E →L[ℝ] F}
    (hm : ∀ j, Measurable (G j)) (ht : TightScores l μ G)
    (hc : 0 < c) (hI : ∀ᶠ j in l, (I j).Floor c) (hs : ∀ᶠ j in l, 0 < s j)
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
      ∃ d : F → ℝ≥0∞, Λ.map (plus θ (b j) z) = Λ.withDensity d ∧
      ∀ᵐ y ∂Λ.restrict (plus θ (b j) z '' S j),
        tilt (-(t*weight θ (s j) z)) ≤ d y ∧ d y ≤ tilt (t*weight θ (s j) z)) :
    Tendsto (fun j => meanTV (μ j) (projected (Q j) measurable_fst)
      (comparison θ (s j) (I j) (hm j))) l (𝓝 0) := by
  refine separated_bernstein_von_mises (μ := μ) (K := fun _ => Kernel.const E Λ) (L := L)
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
  exact (htransport t ht').mono fun j hj => uniformTransport_const (hS j) hj

end NonparametricBayes.LocalAsymptoticNormality.Vector
end
