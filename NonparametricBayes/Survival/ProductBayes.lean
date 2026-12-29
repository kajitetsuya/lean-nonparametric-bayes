/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Posterior.Posterior
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Posterior independence for likelihoods that factorize
GV (2017), Theorem 13.15, p. 409, first part of the proof. Let two sub-σ-algebras U and W of the parameter space be independent under the prior, given an event E. Suppose that each observation falls in D or in its complement, that the law of an observation on the complement depends on the parameter through U only, and that its law on D is a U-measurable factor times a law that depends on the parameter through W only. Then U and W are independent under the posterior, given E, for almost all data. No dominating measure is needed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes.ProductBayes

/-- A product of finite measures is a measurable function of the parameter. -/
theorem measurable_pi_law {A X I : Type*} [MeasurableSpace A] [MeasurableSpace X] [Fintype I] {k : I → A → Measure X} [∀ i p, IsFiniteMeasure (k i p)] (hk : ∀ i, Measurable (k i)) : Measurable fun p => Measure.pi fun i => k i p := by
  have h₁ (s : I → Set X) (hs : ∀ i, MeasurableSet (s i)) : Measurable fun p => Measure.pi (fun i => k i p) (Set.pi univ s) := by
    simp only [Measure.pi_pi]
    exact Finset.measurable_fun_prod _ fun i _ => (Measure.measurable_coe (hs i)).comp (hk i)
  refine Measurable.measure_of_isPiSystem generateFrom_pi.symm isPiSystem_pi ?_ ?_
  · rintro _ ⟨s,hs,rfl⟩
    exact h₁ s fun i => hs i (mem_univ i)
  · rw [← pi_univ univ]
    exact h₁ _ fun _ => MeasurableSet.univ

variable {A X : Type*} {U W : MeasurableSpace A} {mA : MeasurableSpace A} [MeasurableSpace X]

theorem normalize_mul {e a b c : ℝ≥0∞} (h₂ : e⁻¹*e = 1) (h : c*e = a*b) : e⁻¹*c = e⁻¹*a*(e⁻¹*b) :=
  calc e⁻¹*c = e⁻¹*(e⁻¹*e)*c := by rw [h₂,mul_one]
    _ = e⁻¹*e⁻¹*(c*e) := by ring
    _ = _ := by rw [h]; ring

theorem unnormalize_mul {e a b c : ℝ≥0∞} (h₂ : e⁻¹*e = 1) (h : e⁻¹*c = e⁻¹*a*(e⁻¹*b)) : c*e = a*b :=
  calc c*e = e⁻¹*e*(c*e) := by rw [h₂,one_mul]
    _ = e*e*(e⁻¹*c) := by ring
    _ = e⁻¹*e*(e⁻¹*e)*(a*b) := by rw [h]; ring
    _ = a*b := by rw [h₂,one_mul,one_mul]

/-- Two σ-algebras are independent given an event E. -/
def Split (U W : MeasurableSpace A) {mA : MeasurableSpace A} (π : Measure A) (E : Set A) : Prop := ∀ G H, MeasurableSet[U] G → MeasurableSet[W] H → π (E ∩ (G ∩ H))*π E = π (E ∩ G)*π (E ∩ H)

theorem Split.indep (hU : U ≤ mA) (hW : W ≤ mA) {π : Measure A} [IsFiniteMeasure π] {E : Set A} (h₀ : π E ≠ 0) (h : Split U W π E) : Indep U W ((π E)⁻¹ • π.restrict E) := by
  refine (Indep_iff _ _ _).mpr fun G H hG hH => ?_
  have hG' : MeasurableSet[mA] G := hU _ hG
  have hH' : MeasurableSet[mA] H := hW _ hH
  have e₁ : (π.restrict E) (G ∩ H) = π (E ∩ (G ∩ H)) := by rw [Measure.restrict_apply (hG'.inter hH'),inter_comm]
  have e₂ : (π.restrict E) G = π (E ∩ G) := by rw [Measure.restrict_apply hG',inter_comm]
  have e₃ : (π.restrict E) H = π (E ∩ H) := by rw [Measure.restrict_apply hH',inter_comm]
  rw [smul_apply,smul_apply,smul_apply,e₁,e₂,e₃]
  exact normalize_mul (ENNReal.inv_mul_cancel h₀ (measure_ne_top π E)) (h G H hG hH)

/-- Independence given an event, for functions. -/
theorem Split.lintegral (hU : U ≤ mA) (hW : W ≤ mA) {π : Measure A} [IsFiniteMeasure π] {E : Set A} (h : Split U W π E)
    {f g : A → ℝ≥0∞} (hf : Measurable[U] f) (hg : Measurable[W] g) : (∫⁻ p in E, f p*g p ∂π)*π E = (∫⁻ p in E, f p ∂π)*∫⁻ p in E, g p ∂π := by
  by_cases h₀ : π E = 0
  · rw [h₀,mul_zero,Measure.restrict_eq_zero.mpr h₀,lintegral_zero_measure,zero_mul]
  have h₃ := lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace hU hW (h.indep hU hW h₀) hf hg
  rw [lintegral_smul_measure,lintegral_smul_measure,lintegral_smul_measure] at h₃
  exact unnormalize_mul (ENNReal.inv_mul_cancel h₀ (measure_ne_top π E)) h₃

/-- The law of the data when the parameter is restricted to an event. -/
def joint (π : Measure A) (K : A → Measure X) (T : Set A) : Measure X := (π.restrict T).bind K

theorem joint_apply {π : Measure A} {K : A → Measure X} (hK : Measurable K) (T : Set A) {B : Set X} (hB : MeasurableSet B) : joint π K T B = ∫⁻ p in T, K p B ∂π := Measure.bind_apply hB hK.aemeasurable

theorem joint_mono {π : Measure A} {K : A → Measure X} (hK : Measurable K) {T T' : Set A} (h : T ⊆ T') : joint π K T ≤ joint π K T' :=
  Measure.le_iff.mpr fun B hB => by
    rw [joint_apply hK T hB,joint_apply hK T' hB]
    exact lintegral_mono_set h

/-- The posterior probabilities are the densities of the joint law. -/
theorem joint_eq_withDensity_bind {π : Measure A} [SFinite π] {K : Kernel A X} [IsSFiniteKernel K]
    {Q : Kernel X A} [IsSFiniteKernel Q] (h : IsPosterior π K Q) {T : Set A} (hT : MeasurableSet T)
      : joint π K T = (K ∘ₘ π).withDensity fun x => Q x T := by
  refine Measure.ext fun B hB => ?_
  have h₁ := congrArg (fun M : Measure (X × A) => M (B ×ˢ T)) h
  have h₂ : Prod.swap ⁻¹' (B ×ˢ T) = T ×ˢ B := by
    ext p
    exact and_comm
  simp only [Measure.map_apply measurable_swap (hB.prod hT),h₂] at h₁
  rw [Measure.compProd_apply_prod hB hT,Measure.compProd_apply_prod hT hB] at h₁
  rw [joint_apply K.measurable T hB,withDensity_apply _ hB]
  exact h₁.symm

/-- If two joint laws are absolutely continuous with densities, then the posterior probabilities are the products of these densities. -/
theorem ae_densities_eq {m L L₁ : Measure X} [IsFiniteMeasure m] {q q₁ f : X → ℝ≥0∞}
    (hq : Measurable q) (hq₁ : Measurable q₁) (hf : Measurable f) (h : L = m.withDensity q)
      (h₁ : L₁ = m.withDensity q₁) (h₂ : L₁ = L.withDensity f) (hi : ∀ x, q₁ x ≤ 1) : ∀ᵐ x ∂m,
        q₁ x = q x*f x := by
  refine (withDensity_eq_iff hq₁.aemeasurable (hq.mul hf).aemeasurable ?_).mp ?_
  · refine ne_top_of_le_ne_top (measure_ne_top m univ) ((lintegral_mono hi).trans ?_)
    rw [lintegral_one]
  · rw [← h₁,h₂,h,withDensity_mul _ hq hf]

section Pattern
variable {n : ℕ} {D : Set X} {K : Fin n → Kernel A X} [∀ i, IsMarkovKernel (K i)] {K₁ K₂ : Fin n → A → Measure X} {S : A → ℝ≥0∞}

/-- The observations that fall in D are those with an index in J. -/
def pattern (D : Set X) (J : Fin n → Prop) : Set (Fin n → X) := {x | ∀ i, x i ∈ D ↔ J i}

theorem measurableSet_pattern (hD : MeasurableSet D) (J : Fin n → Prop) : MeasurableSet (pattern D J) := by
  have h : pattern D J = ⋂ i, {x : Fin n → X | x i ∈ D ↔ J i} := by
    ext x
    simp only [mem_iInter]
    rfl
  rw [h]
  refine MeasurableSet.iInter fun i => ?_
  have h₁ : MeasurableSet {x : Fin n → X | x i ∈ D} := measurable_pi_apply i hD
  by_cases hi : J i
  · simpa only [hi,iff_true] using h₁
  · simp only [hi,iff_false]
    exact h₁.compl

variable [∀ i p, IsFiniteMeasure (K₂ i p)]

/-- On a pattern the law of the data factorizes. -/
theorem measure_pi_pattern_eq (hD : MeasurableSet D) {E : Set A}
    (h₁ : ∀ i p, (K i p).restrict Dᶜ = K₁ i p)
      (h₂ : ∀ i, ∀ p ∈ E, (K i p).restrict D = S p • K₂ i p) (J : Fin n → Prop) [DecidablePred J]
        {p : A} (hp : p ∈ E)
    {B : Set ({i // J i} → X)} {C : Set ({i // ¬J i} → X)} (hB : MeasurableSet B) (hC : MeasurableSet C) :
    Measure.pi (fun i => K i p) (pattern D J ∩ MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => X) J ⁻¹' (B ×ˢ C)) = S p^Fintype.card {i // J i}*Measure.pi (fun i : {i // J i} => K₂ i p) B*Measure.pi (fun i : {i // ¬J i} => K₁ i p) C := by
  let s (i : Fin n) : Set X := if J i then D else Dᶜ
  have hs (i : Fin n) : MeasurableSet (s i) := by
    simp only [s]
    split_ifs
    · exact hD
    · exact hD.compl
  have e₁ : pattern D J = Set.pi univ s := by
    ext x
    refine forall_congr' fun i => ?_
    simp only [s,mem_univ,forall_true_left]
    by_cases hi : J i
    · simp only [hi,iff_true,ite_true]
    · simp only [hi,iff_false,ite_false,mem_compl_iff]
  have hBC := hB.prod hC
  have he := (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => X) J).measurable hBC
  rw [inter_comm,← Measure.restrict_apply he,e₁,Measure.restrict_pi_pi]
  have h₃ := (measurePreserving_piEquivPiSubtypeProd (fun i => (K i p).restrict (s i)) J).measure_preimage hBC.nullMeasurableSet
  refine h₃.trans ?_
  rw [Measure.prod_prod]
  have e₂ : (Measure.pi fun i : {i // J i} => (K i p).restrict (s i)) = S p^Fintype.card {i // J i} • Measure.pi fun i : {i // J i} => K₂ i p := by
    refine Measure.pi_eq fun t _ => ?_
    have h₄ (i : {i // J i}) : (K i p).restrict (s i) (t i) = S p*K₂ i p (t i) := by
      rw [show s i = D from ite_eq_left i.2,h₂ i p hp]
      rfl
    simp only [h₄]
    rw [smul_apply,Measure.pi_pi,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,smul_eq_mul]
  have e₃ : (Measure.pi fun i : {i // ¬J i} => (K i p).restrict (s i)) = Measure.pi fun i : {i // ¬J i} => K₁ i p := by
    congr 1
    funext i
    rw [show s i = Dᶜ from ite_eq_right i.2,h₁]
  rw [e₂,e₃,smul_apply,smul_eq_mul]

variable [∀ i p, IsFiniteMeasure (K₁ i p)]

/-- The law of the observations in D, when the parameter is restricted to an event. -/
def futureLaw (π : Measure A) (K₂ : Fin n → A → Measure X) (J : Fin n → Prop) [DecidablePred J] (T : Set A) : Measure ({i // J i} → X) := joint π (fun p => Measure.pi fun i : {i // J i} => K₂ i p) T

/-- The law of the observations outside D, weighted by the factor. -/
def pastLaw (π : Measure A) (K₁ : Fin n → A → Measure X) (S : A → ℝ≥0∞) (J : Fin n → Prop) [DecidablePred J] (T : Set A) : Measure ({i // ¬J i} → X) := joint (π.withDensity fun p => S p^Fintype.card {i // J i}) (fun p => Measure.pi fun i : {i // ¬J i} => K₁ i p) T

/-- On a pattern the joint law of the data is a product. -/
theorem measure_joint_pattern_eq (hU : U ≤ mA) (hW : W ≤ mA) {π : Measure A} [IsFiniteMeasure π]
    {E : Set A} (hE : MeasurableSet E) (hs : Split U W π E) (hD : MeasurableSet D)
      (hS : Measurable[U] S)
    (hK₁ : ∀ i, Measurable[U] (K₁ i)) (hK₂ : ∀ i, Measurable[W] (K₂ i)) (h₁ : ∀ i p, (K i p).restrict Dᶜ = K₁ i p) (h₂ : ∀ i, ∀ p ∈ E, (K i p).restrict D = S p • K₂ i p)
    (J : Fin n → Prop) [DecidablePred J] {G H : Set A} (hG : MeasurableSet[U] G) (hH : MeasurableSet[W] H) {B : Set ({i // J i} → X)} {C : Set ({i // ¬J i} → X)} (hB : MeasurableSet B) (hC : MeasurableSet C) :
    joint π (fun p => Measure.pi fun i => K i p) (E ∩ (G ∩ H)) (pattern D J ∩ MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => X) J ⁻¹' (B ×ˢ C))*π E = futureLaw π K₂ J (E ∩ H) B*pastLaw π K₁ S J (E ∩ G) C := by
  have hG' : MeasurableSet[mA] G := hU _ hG
  have hH' : MeasurableSet[mA] H := hW _ hH
  have hS' : Measurable[mA] S := hS.mono hU le_rfl
  have hK₁' (i : Fin n) : Measurable[mA] (K₁ i) := (hK₁ i).mono hU le_rfl
  have hK₂' (i : Fin n) : Measurable[mA] (K₂ i) := (hK₂ i).mono hW le_rfl
  let f : A → ℝ≥0∞ := G.indicator fun p => S p^Fintype.card {i // J i}*Measure.pi (fun i : {i // ¬J i} => K₁ i p) C
  let g : A → ℝ≥0∞ := H.indicator fun p => Measure.pi (fun i : {i // J i} => K₂ i p) B
  have mf : Measurable[U] f := by
    have h₃ : Measurable[U] fun p => Measure.pi (fun i : {i // ¬J i} => K₁ i p) C := (Measure.measurable_coe hC).comp (@measurable_pi_law A X _ U _ _ (fun i : {i // ¬J i} => K₁ i) _ fun i => hK₁ i)
    exact ((hS.pow_const _).mul h₃).indicator hG
  have mg : Measurable[W] g := by
    have h₃ : Measurable[W] fun p => Measure.pi (fun i : {i // J i} => K₂ i p) B := (Measure.measurable_coe hB).comp (@measurable_pi_law A X _ W _ _ (fun i : {i // J i} => K₂ i) _ fun i => hK₂ i)
    exact h₃.indicator hH
  have mK : Measurable fun p => Measure.pi fun i => K i p := measurable_pi_law fun i => (K i).measurable
  have m₁ : Measurable fun p => Measure.pi fun i : {i // ¬J i} => K₁ i p := measurable_pi_law fun i => hK₁' i
  have m₂ : Measurable fun p => Measure.pi fun i : {i // J i} => K₂ i p := measurable_pi_law fun i => hK₂' i
  have hZ := (measurableSet_pattern hD J).inter ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => X) J).measurable (hB.prod hC))
  have e₁ : joint π (fun p => Measure.pi fun i => K i p) (E ∩ (G ∩ H)) (pattern D J ∩ MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => X) J ⁻¹' (B ×ˢ C)) = ∫⁻ p in E, f p*g p ∂π := by
    rw [joint_apply mK _ hZ,inter_comm E,← Measure.restrict_restrict (hG'.inter hH'),← lintegral_indicator (hG'.inter hH')]
    refine setLIntegral_congr_fun hE fun p hp => ?_
    by_cases hg : p ∈ G
    · by_cases hh : p ∈ H
      · simp only [f,g,indicator_of_mem hg,indicator_of_mem hh,indicator_of_mem (show p ∈ G ∩ H from ⟨hg,hh⟩)]
        rw [measure_pi_pattern_eq hD h₁ h₂ J hp hB hC]
        ring
      · simp only [g,indicator_of_notMem hh,indicator_of_notMem (show p ∉ G ∩ H from fun h => hh h.2),mul_zero]
    · simp only [f,indicator_of_notMem hg,indicator_of_notMem (show p ∉ G ∩ H from fun h => hg h.1),zero_mul]
  have e₂ : futureLaw π K₂ J (E ∩ H) B = ∫⁻ p in E, g p ∂π := by
    rw [futureLaw,joint_apply m₂ _ hB,inter_comm E,← Measure.restrict_restrict hH',← lintegral_indicator hH']
  have e₃ : pastLaw π K₁ S J (E ∩ G) C = ∫⁻ p in E, f p ∂π := by
    have m₃ : Measurable fun p => Measure.pi (fun i : {i // ¬J i} => K₁ i p) C := (Measure.measurable_coe hC).comp m₁
    rw [pastLaw,joint_apply m₁ _ hC,restrict_withDensity (hE.inter hG'),lintegral_withDensity_eq_lintegral_mul _ (hS'.pow_const _) m₃,inter_comm E,← Measure.restrict_restrict hG',← lintegral_indicator hG']
    rfl
  rw [e₁,e₂,e₃,hs.lintegral hU hW mf mg,mul_comm]

end Pattern

/-- A density relation can be transported along a measurable equivalence. -/
theorem withDensity_transport_eq {X' : Type*} [MeasurableSpace X'] (e : X ≃ᵐ X') {L L' : Measure X}
    {f : X' → ℝ≥0∞} (hf : Measurable f) (h : L'.map e = (L.map e).withDensity f) : L' =
      L.withDensity (f ∘ e) := by
  refine e.map_measurableEquiv_injective (h.trans (Measure.ext_of_lintegral _ fun g hg => ?_))
  rw [lintegral_withDensity_eq_lintegral_mul _ hf hg,lintegral_map (hf.mul hg) e.measurable,lintegral_map hg e.measurable]
  exact (lintegral_withDensity_eq_lintegral_mul L (hf.comp e.measurable) (hg.comp e.measurable)).symm

/-- A measure that is dominated by a finite measure has a measurable density. -/
theorem exists_density {μ ν : Measure X} [IsFiniteMeasure ν] (h : μ ≤ ν) : ∃ f : X → ℝ≥0∞, Measurable f ∧ μ = ν.withDensity f := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_le ν h
  exact ⟨μ.rnDeriv ν,Measure.measurable_rnDeriv μ ν,(Measure.withDensity_rnDeriv_eq μ ν (Measure.absolutelyContinuous_of_le h)).symm⟩

section Posterior
variable {n : ℕ} {D : Set X} {K : Fin n → Kernel A X} [∀ i, IsMarkovKernel (K i)] {K₁ K₂ : Fin n → A → Measure X} {S : A → ℝ≥0∞} [∀ i p, IsFiniteMeasure (K₁ i p)] [∀ i p, IsFiniteMeasure (K₂ i p)]

theorem futureLaw_mono (hW : W ≤ mA) (hK₂ : ∀ i, Measurable[W] (K₂ i)) (π : Measure A) (J : Fin n → Prop) [DecidablePred J] {T T' : Set A} (h : T ⊆ T') : futureLaw π K₂ J T ≤ futureLaw π K₂ J T' :=
  joint_mono (measurable_pi_law fun i : {i // J i} => (hK₂ i).mono hW le_rfl) h

theorem pastLaw_mono (hU : U ≤ mA) (hK₁ : ∀ i, Measurable[U] (K₁ i)) (π : Measure A) (S : A → ℝ≥0∞) (J : Fin n → Prop) [DecidablePred J] {T T' : Set A} (h : T ⊆ T') : pastLaw π K₁ S J T ≤ pastLaw π K₁ S J T' :=
  joint_mono (measurable_pi_law fun i : {i // ¬J i} => (hK₁ i).mono hU le_rfl) h

/-- A joint law is finite if the masses of the laws are at most one. -/
theorem isFiniteMeasure_joint {Z : Type*} [MeasurableSpace Z] {π : Measure A} [IsFiniteMeasure π]
    {F : A → Measure Z} (hF : Measurable F) (h : ∀ p, F p univ ≤ 1) (T : Set A) :
      IsFiniteMeasure (joint π F T) := ⟨by
  rw [joint_apply hF _ MeasurableSet.univ]
  refine lt_of_le_of_lt (lintegral_mono (g := fun _ => 1) h) ?_
  rw [lintegral_one]
  exact measure_lt_top _ _⟩

theorem isFiniteMeasure_futureLaw (hW : W ≤ mA) (hK₂ : ∀ i, Measurable[W] (K₂ i)) (π : Measure A)
    [IsFiniteMeasure π] (hl : ∀ i p, K₂ i p univ ≤ 1) (J : Fin n → Prop) [DecidablePred J]
      (T : Set A) : IsFiniteMeasure (futureLaw π K₂ J T) :=
  isFiniteMeasure_joint (measurable_pi_law fun i : {i // J i} => (hK₂ i).mono hW le_rfl)
      (fun p => by
    rw [Measure.pi_univ]
    exact Finset.prod_le_one fun i _ => hl i p) T

theorem isFiniteMeasure_pastLaw (hU : U ≤ mA) (hK₁ : ∀ i, Measurable[U] (K₁ i)) (π : Measure A)
    [IsFiniteMeasure π] (hl : ∀ i p, K₁ i p univ ≤ 1) (hS₁ : ∀ p, S p ≤ 1) (J : Fin n → Prop)
      [DecidablePred J] (T : Set A) : IsFiniteMeasure (pastLaw π K₁ S J T) := by
  have h₁ : (π.withDensity fun p => S p^Fintype.card {i // J i}) ≤ π := (withDensity_mono (g := fun _ => 1) (ae_of_all _ fun p => pow_le_one (hS₁ p) _)).trans (by rw [withDensity_const,one_smul])
  have : IsFiniteMeasure (π.withDensity fun p => S p^Fintype.card {i // J i}) := isFiniteMeasure_of_le π h₁
  exact isFiniteMeasure_joint (measurable_pi_law fun i : {i // ¬J i} => (hK₁ i).mono hU le_rfl)
      (fun p => by
    rw [Measure.pi_univ]
    exact Finset.prod_le_one fun i _ => hl i p) T

/-- On a pattern the joint laws for smaller events have product densities. -/
theorem restrict_joint_eq_withDensity_restrict (hU : U ≤ mA) (hW : W ≤ mA) {π : Measure A}
    [IsFiniteMeasure π] {E : Set A} (hE : MeasurableSet E) (h₀ : π E ≠ 0) (hs : Split U W π E)
      (hD : MeasurableSet D) (hS : Measurable[U] S)
    (hK₁ : ∀ i, Measurable[U] (K₁ i)) (hK₂ : ∀ i, Measurable[W] (K₂ i)) (h₁ : ∀ i p, (K i p).restrict Dᶜ = K₁ i p) (h₂ : ∀ i, ∀ p ∈ E, (K i p).restrict D = S p • K₂ i p)
    (J : Fin n → Prop) [DecidablePred J] [IsFiniteMeasure (futureLaw π K₂ J E)] [IsFiniteMeasure (pastLaw π K₁ S J E)] {G H : Set A} (hG : MeasurableSet[U] G) (hH : MeasurableSet[W] H)
    {a : ({i // ¬J i} → X) → ℝ≥0∞} {b : ({i // J i} → X) → ℝ≥0∞} (ma : Measurable a) (mb : Measurable b) (ha : pastLaw π K₁ S J (E ∩ G) = (pastLaw π K₁ S J E).withDensity a) (hb : futureLaw π K₂ J (E ∩ H) = (futureLaw π K₂ J E).withDensity b) :
    (joint π (fun p => Measure.pi fun i => K i p) (E ∩ (G ∩ H))).restrict (pattern D J) = ((joint π (fun p => Measure.pi fun i => K i p) E).restrict (pattern D J)).withDensity ((fun z => b z.1*a z.2) ∘ MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => X) J) := by
  have h₃ : (π E)⁻¹*π E = 1 := ENNReal.inv_mul_cancel h₀ (measure_ne_top π E)
  have hP := measurableSet_pattern (n := n) hD J
  have mK : Measurable fun p => Measure.pi fun i => K i p := measurable_pi_law fun i => (K i).measurable
  have key {G H : Set A} (hG : MeasurableSet[U] G) (hH : MeasurableSet[W] H) (hf₁ : IsFiniteMeasure (futureLaw π K₂ J (E ∩ H))) (hf₂ : IsFiniteMeasure (pastLaw π K₁ S J (E ∩ G))) :
      π E • ((joint π (fun p => Measure.pi fun i => K i p) (E ∩ (G ∩ H))).restrict (pattern D J)).map (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => X) J) = (futureLaw π K₂ J (E ∩ H)).prod (pastLaw π K₁ S J (E ∩ G)) := by
    refine (Measure.prod_eq fun B C hB hC => ?_).symm
    have h₄ := measure_joint_pattern_eq hU hW hE hs hD hS hK₁ hK₂ h₁ h₂ J hG hH hB hC
    have hBC := (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => X) J).measurable (hB.prod hC)
    rw [← h₄,smul_apply,Measure.map_apply (MeasurableEquiv.measurable _) (hB.prod hC),Measure.restrict_apply hBC,inter_comm (pattern D J),smul_eq_mul,mul_comm]
  have hfa : IsFiniteMeasure (pastLaw π K₁ S J (E ∩ G)) := isFiniteMeasure_of_le (pastLaw π K₁ S J E) (pastLaw_mono hU hK₁ π S J inter_subset_left)
  have hfb : IsFiniteMeasure (futureLaw π K₂ J (E ∩ H)) := isFiniteMeasure_of_le (futureLaw π K₂ J E) (futureLaw_mono hW hK₂ π J inter_subset_left)
  have h₅ := key hG hH hfb hfa
  have hEu : E ∩ (univ ∩ univ) = E := by rw [inter_univ,inter_univ]
  have h₆ := key (G := univ) (H := univ) (@MeasurableSet.univ A U) (@MeasurableSet.univ A W) (by rw [inter_univ]; infer_instance) (by rw [inter_univ]; infer_instance)
  rw [hEu,inter_univ] at h₆
  have hc : Measurable fun z : ({i // J i} → X) × ({i // ¬J i} → X) => b z.1*a z.2 := (mb.comp measurable_fst).mul (ma.comp measurable_snd)
  refine withDensity_transport_eq _ hc ?_
  rw [ha,hb,prod_withDensity mb ma,← h₆,withDensity_smul_measure] at h₅
  have h₇ := congrArg (fun M => (π E)⁻¹ • M) h₅
  simpa only [smul_smul,h₃,one_smul] using h₇

/-- Independence given E is preserved in the posterior. -/
theorem ae_posterior_split_eq (hU : U ≤ mA) (hW : W ≤ mA) {π : Measure A} [IsFiniteMeasure π]
    {E : Set A} (hE : MeasurableSet E) (hs : Split U W π E) (hD : MeasurableSet D)
      (hS : Measurable[U] S) (hS₁ : ∀ p, S p ≤ 1)
    (hK₁ : ∀ i, Measurable[U] (K₁ i)) (hK₂ : ∀ i, Measurable[W] (K₂ i)) (hl : ∀ i p, K₂ i p univ ≤ 1) (h₁ : ∀ i p, (K i p).restrict Dᶜ = K₁ i p) (h₂ : ∀ i, ∀ p ∈ E, (K i p).restrict D = S p • K₂ i p)
    {Kn : Kernel A (Fin n → X)} [IsMarkovKernel Kn] (hKn : ∀ p, Kn p = Measure.pi fun i => K i p) {Q : Kernel (Fin n → X) A} [IsMarkovKernel Q] (hQ : IsPosterior π Kn Q)
    {G H : Set A} (hG : MeasurableSet[U] G) (hH : MeasurableSet[W] H) : ∀ᵐ x ∂(Kn ∘ₘ π), Q x (E ∩ (G ∩ H))*Q x E = Q x (E ∩ G)*Q x (E ∩ H) := by
  classical
  have hG' : MeasurableSet[mA] G := hU _ hG
  have hH' : MeasurableSet[mA] H := hW _ hH
  have eK : (fun p => Measure.pi fun i => K i p) = Kn := funext fun p => (hKn p).symm
  by_cases h₀ : π E = 0
  · have h₃ := joint_eq_withDensity_bind hQ hE
    have h₄ : joint π Kn E = 0 := by rw [joint,Measure.restrict_eq_zero.mpr h₀,Measure.bind_zero_left]
    rw [h₄] at h₃
    have h₅ := (withDensity_eq_zero_iff (Q.measurable_coe hE).aemeasurable).mp h₃.symm
    filter_upwards [h₅] with x hx
    have h₆ : Q x E = 0 := hx
    rw [h₆,mul_zero,measure_mono_null inter_subset_left h₆,zero_mul]
  have h₃ (J : Fin n → Prop) : ∀ᵐ x ∂(Kn ∘ₘ π).restrict (pattern D J), Q x (E ∩ (G ∩ H))*Q x E = Q x (E ∩ G)*Q x (E ∩ H) := by
    have hP := measurableSet_pattern (n := n) hD J
    have hl₁ (i : Fin n) (p : A) : K₁ i p univ ≤ 1 := by
      rw [← h₁]
      exact (Measure.restrict_apply_le _ _).trans prob_le_one
    have := isFiniteMeasure_futureLaw hW hK₂ π hl J E
    have := isFiniteMeasure_pastLaw hU hK₁ π hl₁ hS₁ J E
    obtain ⟨a,ma,ha⟩ := exists_density (pastLaw_mono hU hK₁ π S J (inter_subset_left (s := E) (t := G)))
    obtain ⟨b,mb,hb⟩ := exists_density (futureLaw_mono hW hK₂ π J (inter_subset_left (s := E) (t := H)))
    have ha' : pastLaw π K₁ S J (E ∩ univ) = (pastLaw π K₁ S J E).withDensity fun _ => 1 := by rw [inter_univ,withDensity_const,one_smul]
    have hb' : futureLaw π K₂ J (E ∩ univ) = (futureLaw π K₂ J E).withDensity fun _ => 1 := by rw [inter_univ,withDensity_const,one_smul]
    have hj {T : Set A} (hT : MeasurableSet T) : (joint π (fun p => Measure.pi fun i => K i p) T).restrict (pattern D J) = ((Kn ∘ₘ π).restrict (pattern D J)).withDensity fun x => Q x T := by
      rw [eK,joint_eq_withDensity_bind hQ hT,restrict_withDensity hP]
    have key {G H : Set A} (hG : MeasurableSet[U] G) (hH : MeasurableSet[W] H) {a : ({i // ¬J i} → X) → ℝ≥0∞} {b : ({i // J i} → X) → ℝ≥0∞} (ma : Measurable a) (mb : Measurable b) (ha : pastLaw π K₁ S J (E ∩ G) = (pastLaw π K₁ S J E).withDensity a) (hb : futureLaw π K₂ J (E ∩ H) = (futureLaw π K₂ J E).withDensity b) :
        ∀ᵐ x ∂(Kn ∘ₘ π).restrict (pattern D J), Q x (E ∩ (G ∩ H)) = Q x E*((fun z => b z.1*a z.2) ∘ MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => X) J) x := by
      have hT : MeasurableSet[mA] (E ∩ (G ∩ H)) := hE.inter ((hU _ hG).inter (hW _ hH))
      have hc : Measurable fun z : ({i // J i} → X) × ({i // ¬J i} → X) => b z.1*a z.2 := (mb.comp measurable_fst).mul (ma.comp measurable_snd)
      exact ae_densities_eq (Q.measurable_coe hE) (Q.measurable_coe hT)
          (hc.comp (MeasurableEquiv.measurable _)) (hj hE) (hj hT)
            (restrict_joint_eq_withDensity_restrict hU hW hE h₀ hs hD hS hK₁ hK₂ h₁ h₂ J hG hH ma mb
              ha hb) fun x => prob_le_one
    filter_upwards [key hG hH ma mb ha hb,key hG (@MeasurableSet.univ A W) ma measurable_const ha hb',key (@MeasurableSet.univ A U) hH measurable_const mb ha' hb] with x r₁ r₂ r₃
    simp only [Function.comp_apply,inter_univ,univ_inter,one_mul,mul_one] at r₁ r₂ r₃
    rw [r₁,r₂,r₃]
    ring
  have h₄ : ∀ᵐ x ∂(Kn ∘ₘ π), ∀ J : Fin n → Prop, x ∈ pattern D J → Q x (E ∩ (G ∩ H))*Q x E = Q x (E ∩ G)*Q x (E ∩ H) := ae_all_iff.mpr fun J => (ae_restrict_iff' (measurableSet_pattern hD J)).mp (h₃ J)
  exact h₄.mono fun x hx => hx (fun i => x i ∈ D) fun _ => Iff.rfl

end Posterior

end NonparametricBayes.ProductBayes
