/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.VectorFibers
public import NonparametricBayes.Semiparametric.SeparatedInputs

/-! # The semiparametric Bernstein–von Mises theorem for a vector parameter
GV (2017), Corrected Theorems 12.8 and 12.9, pp. 371–376, for a vector parameter. The conditions on the prior density, the posterior mass, the likelihood, and the transport of the conditional priors are separate, as in `separated_bernstein_von_mises`. The convergence is in expected total variation. The prior and the laws of the scores need not be normal. All directions have the common rate `s`, and the scores are tight on this scale.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LocalAsymptoticNormality.Vector

open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section Limit
/-- The hypotheses of the semiparametric limit at one observation, with error `t`: local prior
density, posterior concentration, score, and information bounds, and likelihood comparisons on the
fibers. -/
def Slices {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (π₀ : Measure E) [IsFiniteMeasure π₀] (K : Kernel E X) [IsMarkovKernel K]
    (Q : Measure E) (L : E × X → ℝ≥0∞) (Λ : Measure Y) (g : Y → ℝ≥0∞)
    (θ : E) (s : ℝ) (I : Information E) (G : E) (c U t : ℝ) : Prop :=
  ∃ (M : Measure (E × X)) (_ : IsProbabilityMeasure M) (A : Set E) (S : Set (E × X))
    (p : E → ℝ≥0∞) (p₀ : ℝ≥0∞),
    0 < s ∧ I.Floor c ∧ ‖G‖ ≤ U ∧ MeasurableSet A ∧ MeasurableSet S ∧ Measurable L ∧
    Measurable p ∧ π₀.restrict A = (volume.restrict A).withDensity p ∧
    (∫⁻ z, L z ∂(π₀ ⊗ₘ K)) ∈ Ioo 0 ⊤ ∧
    Q = (weightedUpdate (π₀ ⊗ₘ K) L M).map Prod.fst ∧
    1-t ≤ (weightedUpdate (π₀ ⊗ₘ K) L M).real (region A S) ∧
    (target θ s I G).real Aᶜ ≤ t ∧ Flat p p₀ A (t/3) ∧
    Measurable g ∧ p₀ * (∫⁻ y, g y ∂Λ) ∈ Ioo 0 ⊤ ∧ FiberBounds K Λ A S L g θ s I G t t

theorem Slices.chart {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {π₀ : Measure E} [IsFiniteMeasure π₀] {K : Kernel E X} [IsMarkovKernel K]
    {Q : Measure E} {L : E × X → ℝ≥0∞} {Λ : Measure Y} {g : Y → ℝ≥0∞}
    {θ G : E} {s c U t : ℝ} {I : Information E} (h : Slices π₀ K Q L Λ g θ s I G c U t) :
    Chart Q θ s I G c U t := by
  obtain ⟨M,hM,A,S,p,p₀,hs,hI,hu,hA,hS,hL,hp,hπ,he,rfl,hl,ht,hf,hg,h₀,hb⟩ := h
  exact fiber_chart hs hI hu hA hS hL hp hπ he hl ht hf hg h₀ hb

/-- A sequence, an array, or a filter of dominated experiments. -/
theorem semiparametric_bernstein_von_mises {J : Type*} {l : Filter J}
    {X Y Ω : J → Type*} [∀ j, MeasurableSpace (X j)] [∀ j, MeasurableSpace (Y j)]
    [∀ j, MeasurableSpace (Ω j)]
    (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]
    (Q : ∀ j, Kernel (Ω j) E) [∀ j, IsMarkovKernel (Q j)]
    (π₀ : J → Measure E) [∀ j, IsFiniteMeasure (π₀ j)]
    (K : ∀ j, Kernel E (X j)) [∀ j, IsMarkovKernel (K j)]
    (L : ∀ j, Ω j → E × X j → ℝ≥0∞) (Λ : ∀ j, Measure (Y j))
    (g : ∀ j, Ω j → Y j → ℝ≥0∞)
    {θ : J → E} {s : J → ℝ} {I : J → Information E} {G : ∀ j, Ω j → E} (hm : ∀ j, Measurable (G j))
    (h : ∀ ε : ℝ, 0 < ε → ∃ c U : ℝ, 0 < c ∧ ∀ t : ℝ, 0 < t → ∀ᶠ j in l,
      (μ j).real {x | ¬ Slices (π₀ j) (K j) (Q j x) (L j x) (Λ j) (g j x)
        (θ j) (s j) (I j) (G j x) c U t} ≤ ε) :
    Tendsto (fun j => meanTV (μ j) (Q j) (comparison (θ j) (s j) (I j) (hm j))) l (𝓝 0) := by
  refine tendsto_meanTV μ Q hm ?_
  intro ε he
  obtain ⟨c,U,hc,h₁⟩ := h ε he
  refine ⟨c,U,hc,fun t ht => ?_⟩
  filter_upwards [h₁ t ht] with j hj
  refine (measureReal_mono ?_).trans hj
  intro x hn hs
  exact hn (Slices.chart hs)
end Limit

section Localization
variable {J : Type*} {l : Filter J} {θ : E} {s : J → ℝ} {I : J → Information E} {A : J → Set E} {c U : ℝ}

/-- The sets `A j` are eventually contained in every neighborhood of `θ`. -/
def Shrinks (l : Filter J) (A : J → Set E) (θ : E) :=
  ∀ V ∈ 𝓝 θ, ∀ᶠ j in l, A j ⊆ V

/-- The sets `A j` eventually contain every bounded set on the local scale `s j`. -/
def Exhausts (l : Filter J) (A : J → Set E) (θ : E) (s : J → ℝ) :=
  ∀ R : ℝ, ∀ᶠ j in l, ∀ t : E, ‖s j • (t-θ)‖ ≤ R → t ∈ A j

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Shrinks.flat (h : Shrinks l A θ) {p : E → ℝ} (hp : ContinuousAt p θ)
    (h₀ : 0 < p θ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ j in l, Flat (fun x => ENNReal.ofReal (p x)) (ENNReal.ofReal (p θ)) (A j) δ :=
  h _ (continuous_flat hp h₀ hd)

theorem Shrinks.eventually_density_eq (h : Shrinks l A θ) {π₀ : Measure E} {V : Set E}
    (hv : V ∈ 𝓝 θ) {p : E → ℝ≥0∞}
    (hp : π₀.restrict V = (volume.restrict V).withDensity p)
    (ha : ∀ j, MeasurableSet (A j)) :
    ∀ᶠ j in l, π₀.restrict (A j) = (volume.restrict (A j)).withDensity p := by
  filter_upwards [h V hv] with j hj
  have he := congrArg (fun μ : Measure E => μ.restrict (A j)) hp
  simpa only [restrict_withDensity (ha j),Measure.restrict_restrict_of_subset hj] using he

theorem Exhausts.eventually_measureReal_target_le (h : Exhausts l A θ s) (hc : 0 < c)
    (hI : ∀ᶠ j in l, (I j).Floor c)
    (hs : ∀ᶠ j in l, 0 < s j) (U : ℝ) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ j in l, ∀ G : E, ‖G‖ ≤ U → (target θ (s j) (I j) G).real (A j)ᶜ ≤ t := by
  have hl : Tendsto (fun r : ℝ => momentBudget E c U / exp (c/8*r)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atTop (by positivity : 0 < c/8)))
  obtain ⟨r,hr⟩ := (hl.eventually (ge_mem_nhds ht)).exists
  filter_upwards [h (√r),hI,hs] with j hj hi hp
  intro G hg
  refine (measureReal_target_le_momentBudget hc hi hg hp θ ?_).trans hr
  intro x hx
  have he := lt_of_not_ge fun h' => hx (hj x h')
  unfold weight
  nlinarith [(sqrt_lt' (by linarith [sqrt_nonneg r] : 0 < ‖s j • (x-θ)‖)).mp he]
end Localization

section Inputs
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {θ G : E} {s c U t : ℝ} {I : Information E} {π₀ : Measure E} [IsFiniteMeasure π₀]
    {K : Kernel E X} [IsMarkovKernel K] {A : Set E} {S : Set (E × X)}
    {p : E → ℝ} {L : E × X → ℝ≥0∞} {Q : Measure E}
    {Λ : Measure Y} {g : Y → ℝ≥0∞} {T : E → X → Y} {D : E → Set Y}
    {M : Measure (E × X)} [IsProbabilityMeasure M]

/-- The likelihoods are measurable with finite and positive evidence, and `Q` is the resulting
marginal posterior. -/
def ValidRow (π₀ : Measure E) [IsFiniteMeasure π₀] (K : Kernel E X) [IsMarkovKernel K]
    (Q : Measure E) (M : Measure (E × X)) (L : E × X → ℝ≥0∞) (Λ : Measure Y)
    (g : Y → ℝ≥0∞) :=
  Measurable L ∧ Measurable g ∧ (∫⁻ z, L z ∂(π₀ ⊗ₘ K)) ∈ Ioo 0 ⊤ ∧
    (∫⁻ y, g y ∂Λ) ∈ Ioo 0 ⊤ ∧ Q = (weightedUpdate (π₀ ⊗ₘ K) L M).map Prod.fst

/-- For every parameter in `A`, the shifted nuisance set `D z` keeps all but a fraction `t` of the
integrated likelihood. -/
def ImageMass (Λ : Measure Y) (g : Y → ℝ≥0∞) (D : E → Set Y) (A : Set E) (t : ℝ) :=
  ∀ z ∈ A, ENNReal.ofReal (1-t)*(∫⁻ y, g y ∂Λ) ≤ ∫⁻ y in D z, g y ∂Λ

/-- The quadratic expansion of the likelihood holds on every slice in `A`, with an error
proportional to the local weight. -/
def UniformLAN (K : Kernel E X) (S : Set (E × X)) (T : E → X → Y)
    (L : E × X → ℝ≥0∞) (g : Y → ℝ≥0∞) (A : Set E) (θ : E) (s : ℝ) (I : Information E) (G : E) (t : ℝ) :=
  ∀ z ∈ A, LAN (K z) (Prod.mk z ⁻¹' S) (T z) (fun x => L (z,x)) g
    (quadratic θ s I G z) (t*weight θ s z)

/-- For every parameter in `A`, the shift `T z` moves the conditional nuisance prior to `Λ` up to
an error proportional to the local weight. -/
def UniformTransport (K : Kernel E X) (S : Set (E × X)) (T : E → X → Y) (Λ : Measure Y)
    (D : E → Set Y) (A : Set E) (θ : E) (s t : ℝ) :=
  ∀ z ∈ A, Measurable (T z) ∧
    Transport (K z) (Prod.mk z ⁻¹' S) (T z) Λ (D z) (t*weight θ s z)

theorem slices_assemble (hv : ValidRow π₀ K Q M L Λ g) (hp : Measurable p) (hp₀ : 0 < p θ)
    (ha : MeasurableSet A) (hS : MeasurableSet S) (hs : 0 < s) (ht : 0 < t) (hi : I.Floor c)
    (hπ : π₀.restrict A = (volume.restrict A).withDensity (fun z => ENNReal.ofReal (p z)))
    (hf : Flat (fun z => ENNReal.ofReal (p z)) (ENNReal.ofReal (p θ)) A (t/3))
    (hG : ‖G‖ ≤ U) (he : (target θ s I G).real Aᶜ ≤ t)
    (hw : 1-t ≤ (weightedUpdate (π₀ ⊗ₘ K) L M).real (region A S))
    (hD : ImageMass Λ g D A t) (hl : UniformLAN K S T L g A θ s I G (t/3))
    (hm : UniformTransport K S T Λ D A θ s (t/3)) :
    Slices π₀ K Q L Λ g θ s I G c U t := by
  obtain ⟨hL,hg,h₀,h₁,hq⟩ := hv
  have he₀ : 0 < ENNReal.ofReal (p θ) := ENNReal.ofReal_pos.mpr hp₀
  refine ⟨M,inferInstance,A,S,_,_,hs,hi,hG,ha,hS,hL,hp.ennreal_ofReal,hπ,h₀,hq,
    hw,he,hf,hg,⟨ENNReal.mul_pos he₀.ne' h₁.1.ne',
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top h₁.2⟩,?_⟩
  intro z hz
  exact ⟨T z,D z,_,_,(hm z hz).1,split_errors_le ht
    (one_le_weight θ s z) le_rfl le_rfl,
    hl z hz,(hm z hz).2,hD z hz⟩
end Inputs

variable {J : Type*} {l : Filter J} {Ω X Y : J → Type*}
    [∀ j, MeasurableSpace (Ω j)] [∀ j, MeasurableSpace (X j)] [∀ j, MeasurableSpace (Y j)]
    {θ : E} {c : ℝ} {s : J → ℝ} {I : J → Information E} {G : ∀ j, Ω j → E} {A : J → Set E}

/-- The scores `G j` are uniformly tight along `l`. -/
def TightScores (l : Filter J) (μ : ∀ j, Measure (Ω j)) (G : ∀ j, Ω j → E) :=
  ∀ ε : ℝ, 0 < ε → ∃ U : ℝ, ∀ᶠ j in l, (μ j).real {x | ¬ ‖G j x‖ ≤ U} ≤ ε

theorem separated_bernstein_von_mises
    {μ : ∀ j, Measure (Ω j)} [∀ j, IsProbabilityMeasure (μ j)]
    {Q : ∀ j, Kernel (Ω j) E} [∀ j, IsMarkovKernel (Q j)]
    {π₀ : Measure E} [IsFiniteMeasure π₀]
    {K : ∀ j, Kernel E (X j)} [∀ j, IsMarkovKernel (K j)]
    {L : ∀ j, Ω j → E × X j → ℝ≥0∞} {Λ : ∀ j, Measure (Y j)}
    {g : ∀ j, Ω j → Y j → ℝ≥0∞} {p : E → ℝ} {V : Set E}
    {M : ∀ j, Measure (E × X j)} [∀ j, IsProbabilityMeasure (M j)]
    {S : ∀ j, Set (E × X j)} {D : ∀ j, E → Set (Y j)} {T : ∀ j, E → X j → Y j}
    (hm : ∀ j, Measurable (G j)) (ht : TightScores l μ G)
    (hc : 0 < c) (hI : ∀ᶠ j in l, (I j).Floor c) (hs : ∀ᶠ j in l, 0 < s j)
    (hA : ∀ j, MeasurableSet (A j)) (hS : ∀ j, MeasurableSet (S j))
    (hsma : Shrinks l A θ) (hbig : Exhausts l A θ s)
    (hp : Measurable p) (hp' : ContinuousAt p θ) (hp₀ : 0 < p θ) (hV : V ∈ 𝓝 θ)
    (hπ : π₀.restrict V = (volume.restrict V).withDensity (fun z => ENNReal.ofReal (p z)))
    (hvalid : Reliable l μ (fun j x => ValidRow π₀ (K j) (Q j x) (M j) (L j x) (Λ j) (g j x)))
    (hmass : ∀ t : ℝ, 0 < t → Reliable l μ (fun j x =>
      1-t ≤ (weightedUpdate (π₀ ⊗ₘ K j) (L j x) (M j)).real (region (A j) (S j))))
    (himage : ∀ t : ℝ, 0 < t → Reliable l μ (fun j x =>
      ImageMass (Λ j) (g j x) (D j) (A j) t))
    (hlan : ∀ t : ℝ, 0 < t → Reliable l μ (fun j x =>
      UniformLAN (K j) (S j) (T j) (L j x) (g j x) (A j) θ (s j) (I j) (G j x) t))
    (htransport : ∀ t : ℝ, 0 < t → ∀ᶠ j in l,
      UniformTransport (K j) (S j) (T j) (Λ j) (D j) (A j) θ (s j) t) :
    Tendsto (fun j => meanTV (μ j) (Q j) (comparison θ (s j) (I j) (hm j))) l (𝓝 0) := by
  refine semiparametric_bernstein_von_mises μ Q (fun _ => π₀) K L Λ g hm ?_
  intro ε he
  obtain ⟨U,hu⟩ := ht _ (half_pos he)
  refine ⟨c,U,hc,fun t ht => ?_⟩
  have ht' : 0 < t/3 := by positivity
  have hgood := hvalid.and ((hmass t ht).and ((himage t ht).and (hlan _ ht')))
  have hb := hgood.add_tight (F := fun j x => ‖G j x‖ ≤ U) he hu
  filter_upwards [hb,hI,hs,hsma.flat hp' hp₀ ht',hsma.eventually_density_eq hV hπ hA,
    hbig.eventually_measureReal_target_le hc hI hs U ht,htransport _ ht'] with j hj hi hp₁ hf hπ' hq
      hr
  refine (measureReal_mono ?_).trans hj
  intro x hn hh
  obtain ⟨⟨hv,hw,hD,hL⟩,hG⟩ := hh
  exact hn (slices_assemble hv hp hp₀ (hA j) (hS j) hp₁ ht hi hπ' hf hG (hq _ hG) hw hD hL hr)

end NonparametricBayes.LocalAsymptoticNormality.Vector
end
