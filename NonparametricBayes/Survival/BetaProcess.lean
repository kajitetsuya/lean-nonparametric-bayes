/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.HazardProcess
public import NonparametricBayes.Survival.BetaMarks

/-! # The beta process
GV (2017), Definition 13.3, p. 399, and Theorem 13.5, p. 400. The beta process with parameters (c,Λ) has the intensity c(x)s⁻¹(1-s)^(c(x)-1) Λᶜ(dx) ds, where Λᶜ is the part of Λ without atoms, and independent jumps with the laws Be(c(x)Λ{x}, c(x)(1-Λ{x})) at the atoms x of Λ. The posterior given right censored data is the beta process with the parameters c+Y and (c+Y)⁻¹(c dΛ+dN).
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes.BetaProcess
open FinitePoisson HazardSums CensoredData SurvivalDraw KnownJumps ProcessLaw SurvivalConjugacy HazardMarks CoxFormulas HazardProcess BetaMarks

/-- The atoms of a measure. -/
def atoms (L : Measure ℝ) : Set ℝ := {x | L {x} ≠ 0}

/-- The part of a measure without atoms. -/
def smooth (L : Measure ℝ) : Measure ℝ := L.restrict (atoms L)ᶜ

instance (L : Measure ℝ) [SFinite L] : SFinite (smooth L) := by unfold smooth; infer_instance

instance (L : Measure ℝ) [SigmaFinite L] : SigmaFinite (smooth L) := by unfold smooth; infer_instance

/-- The law of the jump of a beta process at time x. -/
def atomMark (c : ℝ → ℝ) (L : Measure ℝ) (x : ℝ) : Measure ℝ := betaMark (c x*L.real {x}) (c x*(1-L.real {x}))

instance (c : ℝ → ℝ) (L : Measure ℝ) (x : ℝ) : IsProbabilityMeasure (atomMark c L x) := by unfold atomMark; infer_instance

/-- The law of the beta process with parameters c and L, as the law of the random measure with the points (x,s), where s is the jump at time x. -/
def betaProcess (c : ℝ → ℝ) (L : Measure ℝ) [SFinite L] : Measure (Measure (ℝ × ℝ)) := processLaw (fun x : atoms L => (x : ℝ)) (fun x => atomMark c L x) (smooth L ⊗ₘ betaKernel c)

instance (c : ℝ → ℝ) (L : Measure ℝ) [SFinite L] : SFinite (betaProcess c L) := by unfold betaProcess; infer_instance

/-- The parameter is the cumulative hazard measure of a time: it has finite mass up to every time, its atoms have mass at most one, and there are finitely many atoms up to every time. A hazard that is infinite at a finite time is excluded. -/
structure IsHazard (L : Measure ℝ) : Prop where
  finite : ∀ t : ℝ, L (Iic t) ≠ ⊤
  atom_le : ∀ x, L {x} ≤ 1
  locallyFinite : ∀ t : ℝ, (atoms L ∩ Iic t).Finite

theorem IsHazard.countable {L : Measure ℝ} (h : IsHazard L) : (atoms L).Countable := by
  have h₁ : atoms L = ⋃ k : ℕ, atoms L ∩ Iic (k : ℝ) := by
    have h₂ : (⋃ k : ℕ, Iic (k : ℝ)) = univ := eq_univ_of_forall fun x => mem_iUnion.mpr (exists_nat_ge x)
    rw [← inter_iUnion,h₂,inter_univ]
  rw [h₁]
  exact countable_iUnion fun k => (h.locallyFinite k).countable

theorem IsHazard.sigmaFinite {L : Measure ℝ} (h : IsHazard L) : SigmaFinite L :=
  ⟨⟨{ set := fun k : ℕ => Iic (k : ℝ), set_mem := fun _ => mem_univ _, finite := fun k => (h.finite k).lt_top, spanning := eq_univ_of_forall fun x => mem_iUnion.mpr (exists_nat_ge x) }⟩⟩

instance (L : Measure ℝ) : NullSingletonClass (smooth L) := ⟨fun x => by
  rw [smooth,Measure.restrict_apply (measurableSet_singleton x)]
  by_cases hx : L {x} = 0
  · exact measure_mono_null inter_subset_left hx
  · have h₁ : ({x} : Set ℝ) ∩ (atoms L)ᶜ = ∅ := by
      ext y
      simp only [mem_inter_iff,mem_singleton_iff,mem_compl_iff,mem_empty_iff_false,iff_false,not_and,not_not]
      rintro rfl
      exact hx
    rw [h₁,measure_empty]⟩

theorem atoms_locallyFinite {L : Measure ℝ} (h : IsHazard L) : CountableJumps.LocallyFinite fun x : atoms L => (x : ℝ) := fun t => by
  refine Set.Finite.of_finite_image ((h.locallyFinite t).subset ?_) Subtype.val_injective.injOn
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x.2,hx⟩

/-- The mean of the jumps up to time t is finite. -/
theorem lintegral_compProd_smooth_ne_top {c : ℝ → ℝ} (hc : Measurable c) (hc₀ : ∀ x, 0 < c x)
    {L : Measure ℝ} [SFinite L] (h : IsHazard L) (t : ℝ) : ∫⁻ z,
      {z : ℝ × ℝ | z.1 ≤ t}.indicator (chance logJump) z ∂(smooth L ⊗ₘ betaKernel c) ≠ ⊤ := by
  have hm : Measurable ({z : ℝ × ℝ | z.1 ≤ t}.indicator (chance logJump)) := (measurable_chance measurable_logJump).indicator (measurableSet_upto t)
  have h₁ (x : ℝ) : ∫⁻ s, {z : ℝ × ℝ | z.1 ≤ t}.indicator (chance logJump) (x,s) ∂betaKernel c x = (Iic t).indicator 1 x := by
    by_cases hx : x ≤ t
    · rw [indicator_of_mem (s := Iic t) hx,Pi.one_apply,← lintegral_betaKernel_eq_one hc (hc₀ x)]
      refine lintegral_congr_ae ((ae_betaKernel_unit_mem_Icc hc x).mono fun s hs => ?_)
      exact (indicator_of_mem (s := {z : ℝ × ℝ | z.1 ≤ t}) (a := (x,s)) hx _).trans (chance_self (z := (x,s)) hs)
    · rw [indicator_of_notMem (s := Iic t) hx]
      have h₂ (s : ℝ) : {z : ℝ × ℝ | z.1 ≤ t}.indicator (chance logJump) (x,s) = 0 := indicator_of_notMem (s := {z : ℝ × ℝ | z.1 ≤ t}) (a := (x,s)) hx _
      simp only [h₂,lintegral_zero]
  rw [Measure.lintegral_compProd hm]
  simp only [h₁]
  rw [lintegral_indicator_one measurableSet_Iic]
  exact ne_top_of_le_ne_top (h.finite t) (Measure.restrict_apply_le _ _)

theorem lintegral_betaKernel {c : ℝ → ℝ} (hc : Measurable c) (x : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) : ∫⁻ s, f s ∂betaKernel c x = ∫⁻ s, betaDensity c (x,s)*f s := by
  have hm : Measurable (Function.uncurry fun x s => betaDensity c (x,s)) := measurable_betaDensity hc
  rw [betaKernel,Kernel.withDensity_apply _ hm,Kernel.const_apply]
  exact lintegral_withDensity_eq_lintegral_mul _ ((measurable_betaDensity hc).comp measurable_prodMk_left) hf

theorem sigmaFinite_intensity {c : ℝ → ℝ} (hc : Measurable c) (L : Measure ℝ) [SigmaFinite L] : SigmaFinite (L ⊗ₘ betaKernel c) := by
  have h₁ : L ⊗ₘ betaKernel c = (L.prod volume).withDensity (betaDensity c) := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have h₂ : Measurable fun z : ℝ × ℝ => betaDensity c z*f z := (measurable_betaDensity hc).mul hf
    rw [Measure.lintegral_compProd hf,lintegral_withDensity_eq_lintegral_mul _ (measurable_betaDensity hc) hf]
    refine Eq.trans ?_ (lintegral_prod _ h₂.aemeasurable).symm
    refine lintegral_congr fun x => ?_
    exact lintegral_betaKernel hc x (hf.comp measurable_prodMk_left)
  rw [h₁]
  exact SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun z => (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (kernelDensity_lt_top _ _ _)).ne)

variable {n : ℕ}

/-- The first parameter of the posterior: c+Y. -/
def newScale (c : ℝ → ℝ) (d : Fin n → ℝ × Bool) (x : ℝ) : ℝ := c x+atRisk d x

open Classical in
/-- The counting measure N of the observed failures. -/
def failureCount (d : Fin n → ℝ × Bool) : Measure ℝ := ∑ i, if (d i).2 = true then Measure.dirac (d i).1 else 0

/-- The second parameter of the posterior: (c+Y)⁻¹(c dΛ+dN). -/
def newHazard (c : ℝ → ℝ) (L : Measure ℝ) (d : Fin n → ℝ × Bool) : Measure ℝ := (L.withDensity (fun x => ENNReal.ofReal (c x))+failureCount d).withDensity fun x => (ENNReal.ofReal (newScale c d x))⁻¹

theorem measurable_atRisk (d : Fin n → ℝ × Bool) : Measurable fun x => (atRisk d x : ℝ) := by
  classical
  have h₁ : (fun x => (atRisk d x : ℝ)) = fun x => ∑ i, (Iic (d i).1).indicator (fun _ => (1 : ℝ)) x := by
    funext x
    rw [atRisk,Finset.card_filter,Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : x ≤ (d i).1
    · rw [ite_eq_left h,indicator_of_mem (s := Iic (d i).1) h,Nat.cast_one]
    · rw [ite_eq_right h,indicator_of_notMem (s := Iic (d i).1) h,Nat.cast_zero]
  rw [h₁]
  exact Finset.measurable_fun_sum _ fun i _ => measurable_const.indicator measurableSet_Iic

theorem measurable_newScale {c : ℝ → ℝ} (hc : Measurable c) (d : Fin n → ℝ × Bool) : Measurable (newScale c d) := hc.add (measurable_atRisk d)

theorem newScale_pos {c : ℝ → ℝ} (hc₀ : ∀ x, 0 < c x) (d : Fin n → ℝ × Bool) (x : ℝ) : 0 < newScale c d x := add_pos_of_pos_of_nonneg (hc₀ x) (Nat.cast_nonneg _)

theorem failureCount_apply (d : Fin n → ℝ × Bool) {A : Set ℝ} (hA : MeasurableSet A) : failureCount d A = ∑ i, by classical exact if (d i).2 = true ∧ (d i).1 ∈ A then 1 else 0 := by
  classical
  rw [failureCount,sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : (d i).2 = true
  · rw [ite_eq_left h,Measure.dirac_apply' _ hA]
    by_cases h' : (d i).1 ∈ A
    · rw [indicator_of_mem h',ite_eq_left ⟨h,h'⟩,Pi.one_apply]
    · rw [indicator_of_notMem h',ite_eq_right fun q => h' q.2]
  · rw [ite_eq_right h,ite_eq_right fun q => h q.1,FunLike.coe_zero,Pi.zero_apply]

theorem failureCount_singleton (d : Fin n → ℝ × Bool) (x : ℝ) : failureCount d {x} = deaths d x := by
  classical
  rw [failureCount_apply d (measurableSet_singleton x),deaths,Finset.card_filter,Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mem_singleton_iff,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

instance (d : Fin n → ℝ × Bool) : IsFiniteMeasure (failureCount d) := ⟨by
  classical
  rw [failureCount_apply d MeasurableSet.univ]
  refine ENNReal.sum_lt_top.mpr fun i _ => ?_
  split_ifs
  · exact ENNReal.one_lt_top
  · exact ENNReal.zero_lt_top⟩

instance (c : ℝ → ℝ) (L : Measure ℝ) [SFinite L] (d : Fin n → ℝ × Bool) : SFinite (newHazard c L d) := by unfold newHazard; infer_instance

theorem newHazard_singleton (c : ℝ → ℝ) (L : Measure ℝ) (d : Fin n → ℝ × Bool) (x : ℝ) : newHazard c L d {x} = (ENNReal.ofReal (newScale c d x))⁻¹*(ENNReal.ofReal (c x)*L {x}+deaths d x) := by
  rw [newHazard,withDensity_apply _ (measurableSet_singleton x),lintegral_singleton,add_apply,withDensity_apply _ (measurableSet_singleton x),lintegral_singleton,failureCount_singleton]

theorem newScale_eq {c : ℝ → ℝ} (hc₀ : ∀ x, 0 < c x) {L : Measure ℝ} (h : IsHazard L)
    (d : Fin n → ℝ × Bool) (x : ℝ) : newScale c d x*(newHazard c L d).real {x} =
      c x*L.real {x}+deaths d x := by
  have h₁ : ENNReal.ofReal (c x)*L {x} ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (h.atom_le x))
  rw [Measure.real,newHazard_singleton,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal (newScale_pos hc₀ d x).le,mul_inv_cancel_left₀ (newScale_pos hc₀ d x).ne',ENNReal.toReal_add h₁ (ENNReal.natCast_ne_top _),ENNReal.toReal_mul,ENNReal.toReal_ofReal (hc₀ x).le,ENNReal.toReal_natCast]
  rfl

theorem deaths_pos_iff {d : Fin n → ℝ × Bool} {x : ℝ} : 0 < deaths d x ↔ ∃ i, (d i).2 = true ∧
    (d i).1 = x := by
  classical
  rw [deaths,Finset.card_pos]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i,(Finset.mem_filter.mp hi).2⟩
  · rintro ⟨i,hi⟩
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩

/-- The atoms of the new hazard measure are the atoms of the old one and the failure times. -/
theorem atoms_new_eq {c : ℝ → ℝ} (hc₀ : ∀ x, 0 < c x) (L : Measure ℝ) (d : Fin n → ℝ × Bool) :
    atoms (newHazard c L d) = atoms L ∪ {x | 0 < deaths d x} := by
  ext x
  change newHazard c L d {x} ≠ 0 ↔ L {x} ≠ 0 ∨ 0 < deaths d x
  rw [newHazard_singleton,mul_ne_zero_iff]
  have h₁ : (ENNReal.ofReal (newScale c d x))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  have h₂ : ENNReal.ofReal (c x) ≠ 0 := (ENNReal.ofReal_pos.mpr (hc₀ x)).ne'
  simp only [h₁,ne_eq,not_false_eq_true,true_and,add_eq_zero,mul_eq_zero,h₂,false_or,Nat.cast_eq_zero,not_and_or,Nat.pos_iff_ne_zero]

/-- The fixed times of the posterior are the atoms of the new hazard measure. -/
theorem range_newTimes {c : ℝ → ℝ} (hc₀ : ∀ x, 0 < c x) (L : Measure ℝ) (d : Fin n → ℝ × Bool) : range (newTimes (fun x : atoms L => (x : ℝ)) d) = atoms (newHazard c L d) := by
  rw [atoms_new_eq hc₀,newTimes,Sum.elim_range,Subtype.range_coe]
  ext x
  constructor
  · rintro (h | ⟨i,rfl⟩)
    · exact Or.inl h
    · exact Or.inr (deaths_pos_iff.mpr ⟨i,i.2.1,rfl⟩)
  · rintro (h | h)
    · exact Or.inl h
    · by_cases hx : x ∈ atoms L
      · exact Or.inl hx
      · classical
        obtain ⟨i,hi⟩ := deaths_pos_iff.mp h
        have hs : (Finset.univ.filter fun i => (d i).2 = true ∧ (d i).1 = x).Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩
        let k := (Finset.univ.filter fun i => (d i).2 = true ∧ (d i).1 = x).min' hs
        have hk : (d k).2 = true ∧ (d k).1 = x := (Finset.mem_filter.mp (Finset.min'_mem _ hs)).2
        refine Or.inr ⟨⟨k,hk.1,fun j hj => hx ?_,fun j hj hj' => ?_⟩,hk.2⟩
        · have h₁ : (j : ℝ) = x := hj.trans hk.2
          exact h₁ ▸ j.2
        · refine absurd (Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj'.1,?_⟩)) (not_le.mpr hj)
          exact hj'.2.trans hk.2

/-- The law of the process does not depend on the names of the fixed times. -/
theorem process_reindex_eq {K Y : Type*} [Countable K] [MeasurableSpace Y] {σ : K → ℝ}
    (hσ : Function.Injective σ) {A : Set ℝ} (hA : range σ = A) (M : ℝ → Measure Y)
      [∀ x, IsProbabilityMeasure (M x)] (μ : Measure (ℝ × Y)) [SFinite μ] :
    processLaw σ (fun k => M (σ k)) μ = processLaw (fun x : A => (x : ℝ)) (fun x => M x) μ := by
  subst hA
  let e : K ≃ range σ := Equiv.ofInjective σ hσ
  have : Countable (range σ) := e.symm.injective.countable
  have h₁ : (Measure.infinitePi fun x : range σ => M x).map (fun ω k => ω (e k)) = Measure.infinitePi fun k => M (σ k) := Measure.map_infinitePi_infinitePi_of_inj (P := fun x : range σ => M x) (f := e) e.injective
  have hm : Measurable fun (ω : range σ → Y) (k : K) => ω (e k) := Measurable.of_eval fun k => measurable_pi_apply _
  have h₂ (ω : range σ → Y) : jumps σ (fun k => ω (e k)) = jumps (fun x : range σ => (x : ℝ)) ω := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_jumps _ _ hf,lintegral_jumps _ _ hf]
    exact e.tsum_eq fun x : range σ => f ((x : ℝ),ω x)
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have m₁ : Measurable fun s : K → Y => ∫⁻ N, f (jumps σ s+N) ∂PoissonProcess.law μ := (hf.comp (measurable_process σ)).lintegral_prod_right'
  rw [lintegral_process _ _ _ hf,lintegral_process _ _ _ hf,← h₁,lintegral_map m₁ hm]
  simp only [h₂]

end NonparametricBayes.BetaProcess
