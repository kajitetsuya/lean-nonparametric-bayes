/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.SpeciesSampling.DeFinetti
public import NonparametricBayes.DirichletLimit.EnvelopeLaw
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-! # The directing measure of an exchangeable sequence
On a second countable space, the averages of the point masses at independent variables converge weakly almost surely to their common law. An exchangeable sequence in an arbitrary standard Borel space has a directing measure, which is a measurable function of the sequence. Given this measure, the coordinates are independent with this law. Ghosal and van der Vaart (2017) use this form of de Finetti's theorem for Theorem 14.7, p. 440.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.Exchangeable

variable {S : Type*} [MeasurableSpace S]

theorem measureReal_pointAverage_eq_empirical {s : Set S} (hs : MeasurableSet s) (N : ℕ) (x : ℕ → S)
    :
    (pointAverage N x : Measure S).real s = BridgeLimit.empirical (s.indicator fun _ => (1 : ℝ)) (prefixSample (N+1) x) := by
  rw [← integral_pointAverage (measurable_const.indicator hs),integral_indicator_const _ hs,smul_eq_mul,mul_one]

/-- The law of large numbers for the frequency of a set. -/
theorem ae_tendsto_measureReal_pointAverage (P : Measure S) [IsProbabilityMeasure P] {s : Set S}
    (hs : MeasurableSet s) :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => P), Tendsto (fun N => (pointAverage N x : Measure S).real s) atTop (𝓝 (P.real s)) := by
  have h :=
      BridgeLimit.ae_tendsto_empirical (μ := Measure.infinitePi fun _ : ℕ => P)
        (Z := fun i x => x i) (G := s.indicator fun _ => (1 : ℝ))
    (fun i => measurePreserving_eval_infinitePi (fun _ : ℕ => P) i) (iIndepFun_infinitePi (P := fun _ : ℕ => P) (X := fun _ => id) fun _ => measurable_id)
    (measurable_const.indicator hs) ((integrable_const 1).indicator hs)
  filter_upwards [h] with x hx
  rw [integral_indicator_const _ hs,smul_eq_mul,mul_one] at hx
  exact (hx.comp (tendsto_add_atTop_nat 1)).congr fun N =>
      (measureReal_pointAverage_eq_empirical hs N x).symm

/-- On a second countable space, the averages of point masses at independent variables converge weakly to their common law almost surely. -/
theorem ae_tendsto_pointAverage [TopologicalSpace S] [OpensMeasurableSpace S]
    [SecondCountableTopology S] (P : ProbabilityMeasure S) :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => (P : Measure S)), Tendsto (fun N => pointAverage N x) atTop (𝓝 P) := by
  classical
  let I := ↥(countableBasis S)
  let A := fun s : Finset I => ⋂ i ∈ s, (i.val : Set S)
  have hA (s : Finset I) : MeasurableSet (A s) := MeasurableSet.biInter s.countable_toSet fun i _ => (isOpen_of_mem_countableBasis i.property).measurableSet
  have hp : IsPiSystem (range A) := by
    rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ _
    exact ⟨s ∪ t,by ext x; simp [A]; grind⟩
  have h := ae_all_iff.mpr fun s => ae_tendsto_measureReal_pointAverage (P : Measure S) (hA s)
  filter_upwards [h] with x hx
  refine hp.tendsto_probabilityMeasure_of_tendsto_of_mem ?_ ?_ ?_
  · rintro _ ⟨s,rfl⟩
    exact hA s
  · intro U hU y hy
    obtain ⟨V,hV,hyV,hVU⟩ := (isBasis_countableBasis S).exists_subset_of_mem_open hy hU
    refine ⟨A {⟨V,hV⟩},mem_range_self _,?_⟩
    simpa [A] using And.intro ((isOpen_of_mem_countableBasis hV).mem_nhds hyV) hVU
  · rintro _ ⟨s,rfl⟩
    exact NNReal.tendsto_coe.mp (hx s)

/-- The joint law of a random probability measure and a sequence of independent variables with that law. -/
abbrev jointLaw (ν : Measure (ProbabilityMeasure S)) : Measure (ProbabilityMeasure S × (ℕ → S)) := ν ⊗ₘ independentKernel fun _ : ℕ => sampleOnce S

theorem jointLaw_snd (ν : Measure (ProbabilityMeasure S)) [SFinite ν] : (jointLaw ν).map Prod.snd = mixture ν := Measure.snd_compProd ν _

theorem ae_jointLaw {ν : Measure (ProbabilityMeasure S)} [SFinite ν] {p : ProbabilityMeasure S × (ℕ → S) → Prop} (hp : MeasurableSet {z | p z})
    (h : ∀ P : ProbabilityMeasure S, ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => (P : Measure S)), p (P,x)) : ∀ᵐ z ∂jointLaw ν, p z :=
  (Measure.ae_compProd_iff hp).mpr (ae_of_all _ h)

theorem exists_compact_directing [TopologicalSpace S] [CompactSpace S] [MetrizableSpace S]
    [BorelSpace S] (ν : Measure (ProbabilityMeasure S)) [IsProbabilityMeasure ν] :
    ∃ T : (ℕ → S) → ProbabilityMeasure S, Measurable T ∧ (mixture ν).map (fun x => (T x,x)) = jointLaw ν := by
  have hB : BorelSpace (ProbabilityMeasure S) := borelSpace_probabilityMeasure
  have : IsProbabilityMeasure (mixture ν) := isProbabilityMeasure_iidMixture _ _
  have h₁ : ∀ᵐ z ∂jointLaw ν, Tendsto (fun N => pointAverage N z.2) atTop (𝓝 z.1) := by
    refine ae_jointLaw ?_ ae_tendsto_pointAverage
    exact measurableSet_tendsto_fun (fun N => (measurable_pointAverage N).comp measurable_snd) measurable_fst
  have h₂ : ∀ᵐ x ∂mixture ν, ∃ P, Tendsto (fun N => pointAverage N x) atTop (𝓝 P) := by
    let : MetricSpace (ProbabilityMeasure S) := metrizableSpaceMetric _
    rw [← jointLaw_snd]
    refine (ae_map_iff measurable_snd.aemeasurable (measurableSet_exists_tendsto fun N => measurable_pointAverage N)).mpr ?_
    filter_upwards [h₁] with z hz
    exact ⟨z.1,hz⟩
  obtain ⟨T,hT,h⟩ := measurable_limit_of_tendsto_metrizable_ae (fun N => (measurable_pointAverage N).aemeasurable) h₂
  refine ⟨T,hT,?_⟩
  have h₃ : ∀ᵐ z ∂jointLaw ν, (T z.2,z.2) = z := by
    rw [← jointLaw_snd] at h
    filter_upwards [h₁,ae_of_ae_map measurable_snd.aemeasurable h] with z hz hz'
    exact Prod.ext (tendsto_nhds_unique hz' hz) rfl
  have hT' : Measurable fun x : ℕ → S => (T x,x) := hT.prodMk measurable_id
  rw [← jointLaw_snd,Measure.map_map hT' measurable_snd]
  exact (Measure.map_congr h₃).trans Measure.map_id

section Map
variable {R : Type*} [MeasurableSpace R]

/-- The image of a probability measure under a measurable map. -/
def pushLaw {g : R → S} (hg : Measurable g) (P : ProbabilityMeasure R) : ProbabilityMeasure S := ⟨(P : Measure R).map g,(Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance⟩

theorem measurable_pushLaw {g : R → S} (hg : Measurable g) : Measurable (pushLaw hg) :=
  Measurable.subtype_mk ((Measure.measurable_map g hg).comp measurable_subtypeVal)

theorem jointLaw_map {g : R → S} (hg : Measurable g) (ν : Measure (ProbabilityMeasure R)) [SFinite ν] :
    (jointLaw ν).map (fun z => (pushLaw hg z.1,fun i => g (z.2 i))) = jointLaw (ν.map (pushLaw hg)) := by
  have hG : Measurable fun x : ℕ → R => fun i => g (x i) := Measurable.of_eval fun i => hg.comp (measurable_pi_apply i)
  have hp := measurable_pushLaw hg
  refine Measure.ext fun s hs => ?_
  have hm : Measurable fun z : ProbabilityMeasure R × (ℕ → R) => (pushLaw hg z.1,fun i => g (z.2 i)) := (hp.comp measurable_fst).prodMk (hG.comp measurable_snd)
  rw [Measure.map_apply hm hs,Measure.compProd_apply (hm hs),Measure.compProd_apply hs,lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hp]
  refine lintegral_congr fun P => ?_
  have h : independentKernel (fun _ : ℕ => sampleOnce S) (pushLaw hg P) = (independentKernel (fun _ : ℕ => sampleOnce R) P).map fun x i => g (x i) := by
    have h₁ := Measure.infinitePi_map_pi (fun _ : ℕ => (P : Measure R)) (f := fun _ => g) fun _ => hg
    exact h₁.symm
  rw [h,Measure.map_apply hG (measurable_prodMk_left hs)]
  rfl

end Map

/-- De Finetti's theorem. An exchangeable sequence in a standard Borel space has a directing measure. It is a measurable function of the sequence, and given this measure, the coordinates are independent with this law. -/
theorem exists_de_finetti [StandardBorelSpace S] {μ : Measure (ℕ → S)} [IsProbabilityMeasure μ]
    (hμ : IsExchangeable μ) :
    ∃ T : (ℕ → S) → ProbabilityMeasure S, Measurable T ∧ μ.map (fun x => (T x,x)) = jointLaw (μ.map T) := by
  have : Nonempty (ℕ → S) := μ.nonempty_of_neZero
  have : Nonempty S := this.map fun x => x 0
  obtain ⟨a,ha⟩ := exists_measurableEmbedding_real S
  let e : S → unitInterval := unitInterval.sigmoid ∘ a
  have he : MeasurableEmbedding e := measurableEmbedding_sigmoid.comp ha
  obtain ⟨g,hg,hge⟩ := he.exists_measurable_extend measurable_id fun _ => inferInstance
  have hge' (s : S) : g (e s) = s := congrFun hge s
  let E (x : ℕ → S) (i : ℕ) := e (x i)
  have hE : Measurable E := Measurable.of_eval fun i => he.measurable.comp (measurable_pi_apply i)
  have : IsProbabilityMeasure (μ.map E) := (Measure.isProbabilityMeasure_map_iff hE.aemeasurable).mpr inferInstance
  have hx : IsExchangeable (μ.map E) := by
    intro n σ
    let F (x : Fin n → S) (i : Fin n) := e (x i)
    have hF : Measurable F := Measurable.of_eval fun i => he.measurable.comp (measurable_pi_apply i)
    have hs : Measurable fun x : Fin n → S => x ∘ σ := Measurable.of_eval fun j => measurable_pi_apply (σ j)
    have hs' : Measurable fun x : Fin n → unitInterval => x ∘ σ := Measurable.of_eval fun j => measurable_pi_apply (σ j)
    have h₁ : (μ.map E).map (prefixSample n) = (μ.map (prefixSample n)).map F := by
      rw [Measure.map_map (measurable_prefixSample _ n) hE,Measure.map_map hF (measurable_prefixSample _ n)]
      rfl
    rw [h₁,Measure.map_map hs' hF]
    conv_rhs => rw [← hμ n σ,Measure.map_map hF hs]
    rfl
  obtain ⟨ν,hν,h₁⟩ := exists_compact hx
  obtain ⟨T,hT,h₂⟩ := exists_compact_directing ν
  let T' (x : ℕ → S) := pushLaw hg (T (E x))
  have hT' : Measurable T' := (measurable_pushLaw hg).comp (hT.comp hE)
  refine ⟨T',hT',?_⟩
  have hm : Measurable fun z : ProbabilityMeasure unitInterval × (ℕ → unitInterval) => (pushLaw hg z.1,fun i => g (z.2 i)) :=
    ((measurable_pushLaw hg).comp measurable_fst).prodMk (Measurable.of_eval fun i => hg.comp ((measurable_pi_apply i).comp measurable_snd))
  have h₃ : μ.map (fun x => (T' x,x)) = jointLaw (ν.map (pushLaw hg)) := by
    have hT₁ : Measurable fun x : ℕ → unitInterval => (T x,x) := hT.prodMk measurable_id
    rw [← jointLaw_map hg ν,← h₂,← h₁,Measure.map_map hm hT₁,Measure.map_map (hm.comp hT₁) hE]
    congr 1
    funext x
    exact Prod.ext rfl (funext fun i => (hge' (x i)).symm)
  have : IsProbabilityMeasure (ν.map (pushLaw hg)) := (Measure.isProbabilityMeasure_map_iff (measurable_pushLaw hg).aemeasurable).mpr inferInstance
  have h₄ : μ.map T' = ν.map (pushLaw hg) := by
    have h₅ := congrArg (Measure.map Prod.fst) h₃
    have hT₁ : Measurable fun x : ℕ → S => (T' x,x) := hT'.prodMk measurable_id
    rw [Measure.map_map measurable_fst hT₁] at h₅
    exact h₅.trans (Measure.fst_compProd _ _)
  rw [h₃,h₄]

/-- A sequence is exchangeable if and only if its law is a mixture of laws of independent samples. -/
theorem exchangeable_iff_mixture [StandardBorelSpace S] {μ : Measure (ℕ → S)} [IsProbabilityMeasure μ] :
    IsExchangeable μ ↔ ∃ ν : Measure (ProbabilityMeasure S), IsProbabilityMeasure ν ∧ μ = mixture ν := by
  constructor
  · intro h
    obtain ⟨T,hT,he⟩ := exists_de_finetti h
    refine ⟨μ.map T,(Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance,?_⟩
    have hT₁ : Measurable fun x : ℕ → S => (T x,x) := hT.prodMk measurable_id
    rw [← jointLaw_snd,← he,Measure.map_map measurable_snd hT₁]
    exact Measure.map_id.symm
  · rintro ⟨ν,_,rfl⟩
    exact mixture_exchangeable ν

end NonparametricBayes.Exchangeable
