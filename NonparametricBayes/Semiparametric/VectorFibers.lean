/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.VectorChart
public import NonparametricBayes.Semiparametric.FiberBand

/-! # Integrated likelihoods over the fibers of a vector parameter
GV (2017), Theorems 12.8–9, pp. 371–376, for a vector parameter. The arguments are those of `RestrictedMarginal`, `PosteriorRestriction`, and `FiberBand`. The nuisance spaces are arbitrary.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LocalAsymptoticNormality.Vector

open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section Flat
/-- A density that is nearly constant on a set. -/
def Flat (u : E → ℝ≥0∞) (u₀ : ℝ≥0∞) (A : Set E) (y : ℝ) :=
  ∀ t ∈ A, tilt (-y)*u₀ ≤ u t ∧ u t ≤ tilt y*u₀

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_flat {p : E → ℝ} {θ : E}
    (h : ContinuousAt p θ) (hp : 0 < p θ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in nhds θ, tilt (-ε)*ENNReal.ofReal (p θ) ≤ ENNReal.ofReal (p t) ∧
      ENNReal.ofReal (p t) ≤ tilt ε*ENNReal.ofReal (p θ) := by
  have hl : exp (-ε)*p θ < p θ := mul_lt_of_lt_one_left hp
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr he))
  have hu : p θ < exp ε*p θ := lt_mul_of_one_lt_left hp (one_lt_exp_iff.mpr he)
  filter_upwards [h.eventually (le_mem_nhds hl),h.eventually (ge_mem_nhds hu)] with t ht ht'
  rw [tilt,tilt,← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_mul (exp_pos _).le]
  exact ⟨ENNReal.ofReal_le_ofReal ht,ENNReal.ofReal_le_ofReal ht'⟩
end Flat

section Marginal
variable {X : Type*} [MeasurableSpace X]
    {π₀ : Measure E} [IsFiniteMeasure π₀] {K : Kernel E X} [IsMarkovKernel K]
    {S : Set (E × X)} {L : E × X → ℝ≥0∞} {A : Set E} {p : E → ℝ≥0∞}

/-- The part of `S` whose parameter of interest lies in `A`. -/
def region (A : Set E) (S : Set (E × X)) := S ∩ Prod.fst ⁻¹' A

def integrated (K : Kernel E X) (S : Set (E × X)) (L : E × X → ℝ≥0∞) (t : E) :=
  ∫⁻ z in Prod.mk t ⁻¹' S, L (t,z) ∂K t

def retained (p : E → ℝ≥0∞) (K : Kernel E X) (A : Set E) (S : Set (E × X))
    (L : E × X → ℝ≥0∞) := (volume.restrict A).withDensity (p * integrated K S L)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem integrated_eq_lintegral_indicator (K : Kernel E X) (hS : MeasurableSet S) (L : E × X → ℝ≥0∞)
    (t : E) : integrated K S L t = ∫⁻ z, S.indicator L (t,z) ∂K t := by
  rw [integrated,← lintegral_indicator (hS.preimage measurable_prodMk_left)]
  apply lintegral_congr
  intro z
  simp only [indicator,mem_preimage]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem integrated_measurable (K : Kernel E X) [IsSFiniteKernel K] (hS : MeasurableSet S) (hL : Measurable L) :
    Measurable (integrated K S L) := by
  have he := funext (integrated_eq_lintegral_indicator K hS L)
  rw [he]
  exact (hL.indicator hS).lintegral_kernel_prod_right'

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem measurableSet_region (hA : MeasurableSet A) (hS : MeasurableSet S) :
    MeasurableSet (region A S) :=
  hS.inter (hA.preimage measurable_fst)

theorem retained_apply (hA : MeasurableSet A) (hS : MeasurableSet S)
    (hL : Measurable L) (hp : Measurable p)
    (hπ : π₀.restrict A = (volume.restrict A).withDensity p)
    (K : Kernel E X) [IsMarkovKernel K] {B : Set E} (hB : MeasurableSet B) :
    retained p K A S L B =
      ∫⁻ z in region A S ∩ Prod.fst ⁻¹' B, L z ∂(π₀ ⊗ₘ K) := by
  have he : region A S ∩ Prod.fst ⁻¹' B = S ∩ ((B ∩ A) ×ˢ (univ : Set X)) := by
    ext z
    simp [region,and_assoc,and_comm,and_left_comm]
  rw [he,← Measure.restrict_restrict hS,← lintegral_indicator hS,
    Measure.setLIntegral_compProd (hL.indicator hS) (hB.inter hA) MeasurableSet.univ]
  simp only [setLIntegral_univ,← integrated_eq_lintegral_indicator K hS L]
  rw [retained,withDensity_apply _ hB,← Measure.restrict_restrict hB,hπ,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hp (integrated_measurable K hS hL) hB]

theorem isFiniteMeasure_retained (hA : MeasurableSet A) (hS : MeasurableSet S)
    (hL : Measurable L) (hp : Measurable p)
    (hπ : π₀.restrict A = (volume.restrict A).withDensity p)
    (he : (∫⁻ z, L z ∂(π₀ ⊗ₘ K)) < ⊤) :
    IsFiniteMeasure (retained p K A S L) := by
  constructor
  rw [retained_apply hA hS hL hp hπ K MeasurableSet.univ]
  exact (setLIntegral_le_lintegral _ _).trans_lt he
end Marginal

section Restriction
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {π₀ : Measure E} [IsFiniteMeasure π₀] {K : Kernel E X} [IsMarkovKernel K]
    {S : Set (E × X)} {L : E × X → ℝ≥0∞} {A : Set E} {p : E → ℝ≥0∞}
    {d : ℝ}

theorem captures_map_fst (hA : MeasurableSet A) (hS : MeasurableSet S)
    (hL : Measurable L) (hp : Measurable p)
    (hπ : π₀.restrict A = (volume.restrict A).withDensity p)
    (he : (∫⁻ z, L z ∂(π₀ ⊗ₘ K)) ∈ Ioo 0 ⊤)
    {M : Measure (E × X)} [IsProbabilityMeasure M]
    (hl : 1-d ≤ (weightedUpdate (π₀ ⊗ₘ K) L M).real (region A S)) :
    Captures ((weightedUpdate (π₀ ⊗ₘ K) L M).map Prod.fst) (retained p K A S L)
      ((∫⁻ z, L z ∂(π₀ ⊗ₘ K)).toReal)⁻¹ d := by
  refine captures_map measurable_fst hl (by positivity) ?_
  intro B hB
  rw [measureReal_def,weightedUpdate_apply he ((measurableSet_region hA hS).inter
    (hB.preimage measurable_fst)),← retained_apply hA hS hL hp hπ K hB,
    ENNReal.toReal_div,div_eq_inv_mul,measureReal_def]

omit [IsFiniteMeasure π₀] [IsMarkovKernel K] in
omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem map_update {priorY : Measure Y} {g : Y → E × X} (hg : Measurable g)
    (hπ : priorY.map g = π₀ ⊗ₘ K) (hL : Measurable L)
    (he : (∫⁻ z, L z ∂(π₀ ⊗ₘ K)) ∈ Ioo 0 ⊤) (M : Measure Y) (N : Measure (E × X)) :
    (weightedUpdate priorY (L ∘ g) M).map g = weightedUpdate (π₀ ⊗ₘ K) L N := by
  have hu : (∫⁻ z, (L ∘ g) z ∂priorY) = ∫⁻ z, L z ∂(π₀ ⊗ₘ K) := by
    rw [← hπ,lintegral_map hL hg];rfl
  ext B hB
  rw [Measure.map_apply hg hB,weightedUpdate_apply (hu.symm ▸ he) (hB.preimage hg),hu,
    weightedUpdate_apply he hB,← hπ,Measure.restrict_map hg hB,lintegral_map hL hg,lintegral_map hL hg]
  rfl

omit [IsFiniteMeasure π₀] [IsMarkovKernel K] in
omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem map_weightedUpdate_eq_map_fst {priorY : Measure X} {χ : X → E} (hχ : Measurable χ)
    (hπ : priorY.map (fun z => (χ z,z)) = π₀ ⊗ₘ K)
    {f : X → ℝ≥0∞} (hf : Measurable f) (he : (∫⁻ z, f z ∂priorY) ∈ Ioo 0 ⊤)
    (M : Measure X) (N : Measure (E × X)) :
    (weightedUpdate priorY f M).map χ =
      (weightedUpdate (π₀ ⊗ₘ K) (fun z => f z.2) N).map Prod.fst := by
  have hg : Measurable (fun z => (χ z,z)) := hχ.prodMk measurable_id
  have hf' : Measurable (fun z : E × X => f z.2) := hf.comp measurable_snd
  have he' : (∫⁻ z, f z.2 ∂(π₀ ⊗ₘ K)) ∈ Ioo 0 ⊤ := by
    rw [← hπ,lintegral_map hf' hg]
    exact he
  rw [← map_update hg hπ hf' he' M N,Measure.map_map measurable_fst hg]
  rfl
end Restriction

section Bands
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {K : Kernel E X} {Λ : Measure Y} {A : Set E} {S : Set (E × X)}
    {p : E → ℝ≥0∞} {L : E × X → ℝ≥0∞} {g : Y → ℝ≥0∞}
    {θ G : E} {s t κ : ℝ} {I : Information E} {p₀ : ℝ≥0∞}

def FiberBounds (K : Kernel E X) (Λ : Measure Y) (A : Set E) (S : Set (E × X))
    (L : E × X → ℝ≥0∞) (g : Y → ℝ≥0∞) (θ : E) (s : ℝ) (I : Information E) (G : E) (t κ : ℝ) : Prop :=
  ∀ z ∈ A, ∃ (T : X → Y) (D : Set Y) (a b : ℝ),
    Measurable T ∧ a+b+t/3 ≤ t*weight θ s z ∧
    LAN (K z) (Prod.mk z ⁻¹' S) T (fun x => L (z,x)) g (quadratic θ s I G z) a ∧
    Transport (K z) (Prod.mk z ⁻¹' S) T Λ D b ∧
    ENNReal.ofReal (1-κ)*(∫⁻ y, g y ∂Λ) ≤ ∫⁻ y in D, g y ∂Λ

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem FiberBounds.exists_scoreBand_integrated (h : FiberBounds K Λ A S L g θ s I G t κ)
    (hp : Flat p p₀ A (t/3)) (hg : Measurable g)
    (he : p₀ * (∫⁻ y, g y ∂Λ) ∈ Ioo 0 ⊤) :
    ∃ r : ℝ, 0 < r ∧ Vector.scoreBand θ s I G t κ A (p * integrated K S L) r := by
  let z₀ := p₀ * ∫⁻ y, g y ∂Λ
  have h₀ : 0 < z₀⁻¹ := ENNReal.inv_pos.mpr he.2.ne
  have hu : z₀⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr he.1.ne'
  refine ⟨(z₀⁻¹).toReal,ENNReal.toReal_pos h₀.ne' hu,fun z hz => ?_⟩
  obtain ⟨T,D,a,b,hm,hb,hl,ht,hi⟩ := h z hz
  have ha : ENNReal.ofReal (z₀⁻¹).toReal * z₀ = 1 := by
    rw [ENNReal.ofReal_toReal hu,ENNReal.inv_mul_cancel he.1.ne' he.2.ne]
  exact cancel_anchor_bounds ha (multiply_bounds (fiber_estimate hm hg hl ht hi) (hp z hz) hb)

theorem fiber_chart {π₀ : Measure E} [IsFiniteMeasure π₀] [IsMarkovKernel K]
    {M : Measure (E × X)} [IsProbabilityMeasure M] {c U : ℝ}
    (hs : 0 < s) (hI : I.Floor c) (hu : ‖G‖ ≤ U)
    (hA : MeasurableSet A) (hS : MeasurableSet S) (hL : Measurable L) (hp : Measurable p)
    (hπ : π₀.restrict A = (volume.restrict A).withDensity p)
    (he : (∫⁻ z, L z ∂(π₀ ⊗ₘ K)) ∈ Ioo 0 ⊤)
    (hl : 1-t ≤ (weightedUpdate (π₀ ⊗ₘ K) L M).real (region A S))
    (ht : (target θ s I G).real Aᶜ ≤ t)
    (hf : Flat p p₀ A (t/3))
    (hg : Measurable g) (h₀ : p₀ * (∫⁻ y, g y ∂Λ) ∈ Ioo 0 ⊤)
    (h : FiberBounds K Λ A S L g θ s I G t t) :
    Chart ((weightedUpdate (π₀ ⊗ₘ K) L M).map Prod.fst) θ s I G c U t := by
  obtain ⟨r,hr,hb⟩ := h.exists_scoreBand_integrated hf hg h₀
  exact ⟨hs,hI,hu,A,_,r,_,hA,hr,isFiniteMeasure_retained hA hS hL hp hπ he.2,ht,
    captures_map_fst hA hS hL hp hπ he hl,hb⟩
end Bands

end NonparametricBayes.LocalAsymptoticNormality.Vector
end
