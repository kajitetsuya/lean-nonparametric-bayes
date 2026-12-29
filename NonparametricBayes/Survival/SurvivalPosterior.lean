/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.SurvivalFormula
public import NonparametricBayes.Survival.FixedHazards
public import NonparametricBayes.Survival.DominatedPosterior

/-! # The posterior for right censored data
GV (2017), Theorem 13.15, p. 409, and Theorem 13.32, p. 424. The prior is the law of a parameter θ and of a random measure, which consists of fixed points with marks that depend on θ and of an independent Poisson process with the intensity α(dx)ρ(x,dy). Given both, observation i has the survival function exp(-A_i(t)), where A_i(t) is the sum of the jump sizes a_i(θ,x,y) over the points with x ≤ t, and it is censored at the time C_i. The posterior is a mixture over θ of laws of the same form, and it does not depend on the censoring times other than through the data.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes.SurvivalPosterior
open FinitePoisson HazardSums CensoredLaws WeightedKernels MarkedProducts PoissonPicks CensoredData CensoredPicks SurvivalWeights PoissonTilt SurvivalDraw SurvivalFormula ReferenceSupport DominatedPosterior

variable {Θ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Y] {n m : ℕ} {a : Fin n → Θ × (ℝ × Y) → ℝ≥0∞}

/-- The mean of an integral with respect to a Poisson process. -/
theorem mean_integral_eq {X : Type*} [MeasurableSpace X] (ν : Measure X) [SFinite ν] {f : X → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ N, ∫⁻ x, f x ∂N ∂PoissonProcess.law ν = ∫⁻ x, f x ∂ν := by
  rw [PoissonProcess.law,
      lintegral_map (Measure.measurable_lintegral hf)
        PoissonProcess.measurable_sum,PoissonProcess.lintegral_parts_eq_lintegral_law ν
          (F := fun p => f p.1) (hf.comp measurable_fst)]
  simp only [lintegral_const,measure_univ,mul_one]

/-- An intensity with a base measure without atoms has no mass at a fixed time. -/
theorem measure_compProd_eq_zero {α : Measure ℝ} [SFinite α] [NullSingletonClass α] {ρ : Kernel ℝ Y}
    [IsSFiniteKernel ρ] (x : ℝ) : (α ⊗ₘ ρ) {z | z.1 = x} = 0 := by
  have hs : MeasurableSet {z : ℝ × Y | z.1 = x} := measurable_fst (measurableSet_singleton x)
  rw [Measure.compProd_apply hs]
  refine (lintegral_congr_ae ((measure_eq_zero_iff_ae_notMem.mp (measure_singleton (μ := α) x)).mono fun t ht => ?_)).trans lintegral_zero
  have h : Prod.mk t ⁻¹' {z : ℝ × Y | z.1 = x} = ∅ := eq_empty_of_forall_notMem fun y hy => ht hy
  rw [h,measure_empty]

section Fixed
variable (ν : Measure (ℝ × Y)) [SFinite ν] {b : ℝ × Y → ℝ≥0∞} (hb : Measurable b) {C : ℝ} (hf : ∫⁻ z, {z : ℝ × Y | z.1 ≤ C}.indicator (chance b) z ∂ν ≠ ⊤)
include hb hf

theorem ae_size_law_lt : ∀ᵐ N ∂PoissonProcess.law ν, size (hazard b C) N < ⊤ := by
  refine ae_lt_top (measurable_size (measurable_hazard hb C)) ?_
  have h₁ : ∫⁻ N, size (hazard b C) N ∂PoissonProcess.law ν = ∫⁻ z, (hazard b C z : ℝ≥0∞) ∂ν :=
      mean_integral_eq ν (measurable_hazard hb C).coe_nnreal_ennreal
  rw [h₁]
  simp_rw [coe_hazard]
  exact hf

theorem ae_size_total_lt (y : Fin m → ℝ × Y) : ∀ᵐ N ∂PoissonProcess.law ν,
    size (hazard b C) (points y+N) < ⊤ := by
  refine (ae_size_law_lt ν hb hf).mono fun N hN => ?_
  rw [size,lintegral_add_measure,lintegral_points _ (measurable_hazard hb C).coe_nnreal_ennreal]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.sum_lt_top.mpr fun k _ => ENNReal.coe_lt_top,hN⟩

end Fixed

/-- The prior law of the parameter and the random measure. -/
def prior (Pi : Measure Θ) (τ : Fin m → ℝ) (x : Θ → Fin m → Y) (ν : Measure (ℝ × Y)) [SFinite ν] : Measure (Θ × Measure (ℝ × Y)) := (Pi.prod (PoissonProcess.law ν)).map fun q => (q.1,points (fixedPoints τ x q.1)+q.2)

instance (Pi : Measure Θ) [SFinite Pi] (τ : Fin m → ℝ) (x : Θ → Fin m → Y) (ν : Measure (ℝ × Y)) [SFinite ν] : SFinite (prior Pi τ x ν) := by unfold prior; infer_instance

theorem measurable_total {τ : Fin m → ℝ} {x : Θ → Fin m → Y} (hx : Measurable x) : Measurable fun q : Θ × Measure (ℝ × Y) => (q.1,points (fixedPoints τ x q.1)+q.2) :=
  measurable_fst.prodMk (((measurable_points m).comp ((measurable_fixedPoints τ hx).comp measurable_fst)).add measurable_snd)

theorem isProbabilityMeasure_prior (Pi : Measure Θ) [IsProbabilityMeasure Pi] (τ : Fin m → ℝ)
    {x : Θ → Fin m → Y} (hx : Measurable x) (ν : Measure (ℝ × Y)) [SFinite ν] :
      IsProbabilityMeasure (prior Pi τ x ν) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_total hx).aemeasurable).mpr inferInstance

/-- The law of the observations with censoring times C, given the parameter and the random measure. -/
def experiment {A : Type*} [MeasurableSpace A] (P : Fin n → Kernel A EReal) [∀ i, IsMarkovKernel (P i)] (C : Fin n → ℝ) : Kernel A (Fin n → ℝ × Bool) :=
  have (i : Fin n) : IsMarkovKernel ((P i).map (observe (C i))) := Kernel.IsMarkovKernel.map _ (measurable_observe.comp measurable_prodMk_left)
  finiteExperiment fun i => (P i).map (observe (C i))

theorem experiment_apply {A : Type*} [MeasurableSpace A] (P : Fin n → Kernel A EReal) [∀ i, IsMarkovKernel (P i)] (C : Fin n → ℝ) (p : A) : experiment P C p = Measure.pi fun i => (P i p).map (observe (C i)) := by
  have h (i : Fin n) : ((P i).map (observe (C i))) p = (P i p).map (observe (C i)) := Kernel.map_apply _ (measurable_observe.comp measurable_prodMk_left) p
  change (Measure.pi fun i => ((P i).map (observe (C i))) p) = _
  simp_rw [h]

instance {A : Type*} [MeasurableSpace A] (P : Fin n → Kernel A EReal) [∀ i, IsMarkovKernel (P i)] (C : Fin n → ℝ) : IsMarkovKernel (experiment P C) := by
  have (i : Fin n) : IsMarkovKernel ((P i).map (observe (C i))) := Kernel.IsMarkovKernel.map _ (measurable_observe.comp measurable_prodMk_left)
  unfold experiment
  infer_instance

/-- At every time before the censoring time, the survival function of observation i is exp(-A_i) almost surely. -/
def IsModel (a : Fin n → Θ × (ℝ × Y) → ℝ≥0∞) (π : Measure (Θ × Measure (ℝ × Y))) (P : Fin n → Kernel (Θ × Measure (ℝ × Y)) EReal) (C : Fin n → ℝ) : Prop :=
  ∀ i, ∀ t ≤ C i, ∀ᵐ p ∂π, P i p (Ioi (t : EReal)) = expNeg (through (fun z => a i (p.1,z)) p.2 t)

theorem IsModel.ae_hasSurvival_snd {π : Measure (Θ × Measure (ℝ × Y))}
    {P : Fin n → Kernel (Θ × Measure (ℝ × Y)) EReal} {C : Fin n → ℝ} (h : IsModel a π P C) :
      ∀ᵐ p ∂π, ∀ i, HasSurvival (fun z => a i (p.1,z)) p.2 (P i p) (C i) :=
  ae_all_iff.mpr fun i => (h i (C i) le_rfl).and (ae_all_iff.mpr fun q => by
    by_cases hq : (q : ℝ) ≤ C i
    · exact (h i q hq).mono fun p hp _ => hp
    · exact ae_of_all _ fun p hp => (hq hp).elim)

section Main
variable {α : Measure ℝ} [SigmaFinite α] [NullSingletonClass α] {ρ : Kernel ℝ Y} [IsSFiniteKernel ρ] [∀ x, SigmaFinite (ρ x)] [SigmaFinite (α ⊗ₘ ρ)]
  {τ : Fin m → ℝ} (hτ : Function.Injective τ) {x : Θ → Fin m → Y} (hx : Measurable x) (ha : ∀ i, Measurable (a i)) (P : Fin n → Kernel (Θ × Measure (ℝ × Y)) EReal) [∀ i, IsMarkovKernel (P i)] (C : Fin n → ℝ)

omit [∀ x, SigmaFinite (ρ x)] [SigmaFinite (α ⊗ₘ ρ)] in
include hτ ha in
/-- The law of the data, given the random measure, is the bare law times the survival factors. -/
theorem ae_lintegral_experiment_points_eq {θ : Θ}
    (hf : ∀ i, ∀ t : ℝ, ∫⁻ z,
      {z : ℝ × Y | z.1 ≤ t}.indicator (chance fun z => a i (θ,z)) z ∂(α ⊗ₘ ρ) ≠ ⊤)
    (hP : ∀ᵐ ω ∂PoissonProcess.parts (α ⊗ₘ ρ), ∀ i, HasSurvival (fun z => a i (θ,z)) (points (fixedPoints τ x θ)+Measure.sum ω) (P i (θ,points (fixedPoints τ x θ)+Measure.sum ω)) (C i))
    {f : (Fin n → ℝ × Bool) × Measure (ℝ × Y) → ℝ≥0∞} (hF : Measurable f) :
    ∀ᵐ ω ∂PoissonProcess.parts (α ⊗ₘ ρ), ∫⁻ d, f (d,points (fixedPoints τ x θ)+Measure.sum ω) ∂experiment P C (θ,points (fixedPoints τ x θ)+Measure.sum ω) =
      ∫⁻ d, factors a C θ (d,points (fixedPoints τ x θ)+Measure.sum ω)*f (d,points (fixedPoints τ x θ)+Measure.sum ω) ∂(Measure.pi fun i => bare (measurable_hazard ((ha i).comp measurable_prodMk_left : Measurable fun z => a i (θ,z)) (C i)) (C i) (points (fixedPoints τ x θ)+Measure.sum ω)) := by
  have hb (i : Fin n) : Measurable fun z => a i (θ,z) := (ha i).comp measurable_prodMk_left
  have h₁ (i : Fin n) (t : ℝ) :=
      FixedHazards.ae_ae_identity_eq_one (hb i) (α ⊗ₘ ρ) measure_compProd_eq_zero
        (fixedPoints τ x θ) hτ t (hf i t)
  have h₂ : ∀ᵐ ω ∂PoissonProcess.parts (α ⊗ₘ ρ), ∀ i, size (hazard (fun z => a i (θ,z)) (C i)) (points (fixedPoints τ x θ)+Measure.sum ω) < ⊤ :=
    ae_all_iff.mpr fun i => ae_of_ae_map PoissonProcess.measurable_sum.aemeasurable
      (ae_size_total_lt (α ⊗ₘ ρ) (hb i) (hf i (C i)) (fixedPoints τ x θ))
  filter_upwards
      [hP,h₂,ae_all_iff.mpr (PoissonProcess.ae_part_lt (α ⊗ₘ ρ)),ae_all_iff.mpr fun i => h₁ i (C i),
        ae_all_iff.mpr fun i => ae_all_iff.mpr fun q : ℚ => h₁ i q] with ω h₃ h₄ h₅ h₆ h₇
  have (j : ℕ) : IsFiniteMeasure (ω j) := ⟨h₅ j⟩
  have : SFinite (points (fixedPoints τ x θ)) := by unfold points; infer_instance
  have hm (i : Fin n) : Measurable (observe (C i)) := measurable_observe.comp measurable_prodMk_left
  have (i : Fin n) : IsProbabilityMeasure ((P i (θ,points (fixedPoints τ x θ)+Measure.sum ω)).map (observe (C i))) := (Measure.isProbabilityMeasure_map_iff (hm i).aemeasurable).mpr inferInstance
  have h₈ :=
      weighted_pi_eq
        (fun i => bare (measurable_hazard (hb i) (C i)) (C i)
          (points (fixedPoints τ x θ)+Measure.sum ω))
            (fun i => (P i (θ,points (fixedPoints τ x θ)+Measure.sum ω)).map (observe (C i)))
    (w := fun i e => factor (fun z => a i (θ,z)) (C i) (e,points (fixedPoints τ x θ)+Measure.sum ω)) (fun i => (measurable_factor (hb i) (C i)).comp measurable_prodMk_right) (κ := fun _ => 1)
    (fun i g hg => by rw [one_mul]; exact lintegral_bare_eq (hb i) (h₃ i) (h₆ i) (h₇ i) (h₄ i) hg)
      (H := fun d => f (d,points (fixedPoints τ x θ)+Measure.sum ω))
        (hF.comp measurable_prodMk_right)
  rw [experiment_apply]
  rw [Finset.prod_const_one,one_mul] at h₈
  exact h₈.symm

include hτ in
/-- The joint law of the data and the random measure for a fixed parameter. -/
theorem conditional_law_eq (y₀ : Y) {θ : Θ}
    (hf : ∀ i, ∀ t : ℝ, ∫⁻ z,
      {z : ℝ × Y | z.1 ≤ t}.indicator (chance fun z => a i (θ,z)) z ∂(α ⊗ₘ ρ) ≠ ⊤)
    (hP : ∀ᵐ ω ∂PoissonProcess.parts (α ⊗ₘ ρ), ∀ i, HasSurvival (fun z => a i (θ,z)) (points (fixedPoints τ x θ)+Measure.sum ω) (P i (θ,points (fixedPoints τ x θ)+Measure.sum ω)) (C i))
    {F : (Fin n → ℝ × Bool) × Θ × Measure (ℝ × Y) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ N, ∫⁻ d, F (d,θ,points (fixedPoints τ x θ)+N) ∂experiment P C (θ,points (fixedPoints τ x θ)+N) ∂PoissonProcess.law (α ⊗ₘ ρ) =
      ∫⁻ d, evidence τ ρ y₀ (α ⊗ₘ ρ) a x (d,θ)*∫⁻ q, F (d,q) ∂draw τ ρ y₀ (α ⊗ₘ ρ) hx ha (d,θ) ∂(reference α C m τ).restrict {d | Legal C d} := by
  have hb (i : Fin n) : Measurable fun z => a i (θ,z) := (ha i).comp measurable_prodMk_left
  have hF₁ : Measurable fun p : (Fin n → ℝ × Bool) × Measure (ℝ × Y) => F (p.1,θ,p.2) := hF.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hF₂ : Measurable fun p : (Fin n → ℝ × Bool) × Measure (ℝ × Y) => factors a C θ p*F (p.1,θ,p.2) := (measurable_factors ha C θ).mul hF₁
  have ht : Measurable fun N : Measure (ℝ × Y) => points (fixedPoints τ x θ)+N := measurable_const.add measurable_id
  have m₁ : Measurable fun N : Measure (ℝ × Y) => ∫⁻ d, F (d,θ,points (fixedPoints τ x θ)+N) ∂experiment P C (θ,points (fixedPoints τ x θ)+N) := by
    have h : Measurable fun p : Θ × Measure (ℝ × Y) => ∫⁻ d, F (d,p) ∂experiment P C p := (hF.comp measurable_swap).lintegral_kernel_prod_right'
    exact h.comp (measurable_const.prodMk ht)
  have m₂ : Measurable fun N : Measure (ℝ × Y) => ∫⁻ d, factors a C θ (d,points (fixedPoints τ x θ)+N)*F (d,θ,points (fixedPoints τ x θ)+N) ∂(Measure.pi fun i => bare (measurable_hazard (hb i) (C i)) (C i) (points (fixedPoints τ x θ)+N)) := by
    have h : Measurable fun p : (Unit × Measure (ℝ × Y)) × (Fin n → ℝ × Bool) => factors a C θ (p.2,p.1.2)*F (p.2,θ,p.1.2) := hF₂.comp (measurable_snd.prodMk measurable_fst.snd)
    exact (measurable_product (fun i => measurable_hazard (hb i) (C i)) C h).comp (measurable_const.prodMk ht : Measurable fun N : Measure (ℝ × Y) => ((),points (fixedPoints τ x θ)+N))
  have h₁ : ∫⁻ N, ∫⁻ d, F (d,θ,points (fixedPoints τ x θ)+N) ∂experiment P C (θ,points (fixedPoints τ x θ)+N) ∂PoissonProcess.law (α ⊗ₘ ρ) = jointMean (α ⊗ₘ ρ) (fun i => measurable_hazard (hb i) (C i)) C (fun p => factors a C θ p*F (p.1,θ,p.2)) (fixedPoints τ x θ) := by
    rw [jointMean,PoissonProcess.law,lintegral_map m₁ PoissonProcess.measurable_sum,lintegral_map m₂ PoissonProcess.measurable_sum]
    exact lintegral_congr_ae (ae_lintegral_experiment_points_eq hτ ha P C hf hP hF₁)
  rw [h₁,jointMean_eq (y₀ := y₀) _ (fun i => ae_size_law_lt (α ⊗ₘ ρ) (hb i) (hf i (C i))) C hF₂
      (fixedPoints τ x θ) hτ,← lintegral_indicator (measurableSet_legal C)]
  refine lintegral_congr_ae
      ((ae_regular (measurableSet_badTimes ρ ha C θ)
        (measure_badTimes_eq_zero ρ ha fun i => hf i (C i)) C τ).mono fun d hd => ?_)
  by_cases h : Legal C d
  · rw [indicator_of_mem (s := {d | Legal C d}) h]
    exact cell_eq τ ρ y₀ (α ⊗ₘ ρ) ha hx hd h hF
  · rw [indicator_of_notMem (s := {d | Legal C d}) h]
    exact cell_illegal_eq_zero ρ y₀ (α ⊗ₘ ρ) h θ (fixedPoints τ x θ) F

/-- The posterior law of the parameter and the random measure. The parameter has the density proportional to the evidence, and given the parameter the random measure is the posterior draw. -/
def posterior (Pi : Measure Θ) [SFinite Pi] (θ₀ : Θ) (y₀ : Y) (τ : Fin m → ℝ) (α : Measure ℝ) (ρ : Kernel ℝ Y) [IsSFiniteKernel ρ] [SFinite α] {x : Θ → Fin m → Y} (hx : Measurable x) (ha : ∀ i, Measurable (a i)) : Kernel (Fin n → ℝ × Bool) (Θ × Measure (ℝ × Y)) :=
  mixture Pi (measurable_evidence τ ρ y₀ (α ⊗ₘ ρ) hx ha) θ₀ (draw τ ρ y₀ (α ⊗ₘ ρ) hx ha)

instance (Pi : Measure Θ) [SFinite Pi] (θ₀ : Θ) (y₀ : Y) (τ : Fin m → ℝ) (α : Measure ℝ) (ρ : Kernel ℝ Y) [IsSFiniteKernel ρ] [SFinite α] {x : Θ → Fin m → Y} (hx : Measurable x) (ha : ∀ i, Measurable (a i)) : IsMarkovKernel (posterior Pi θ₀ y₀ τ α ρ hx ha) := by
  unfold posterior
  infer_instance

include hτ in
/-- The posterior for right censored data with given censoring times. -/
theorem isPosterior (Pi : Measure Θ) [IsProbabilityMeasure Pi] (θ₀ : Θ) (y₀ : Y) (hf : ∀ᵐ θ ∂Pi, ∀ i, ∀ t : ℝ, ∫⁻ z, {z : ℝ × Y | z.1 ≤ t}.indicator (chance fun z => a i (θ,z)) z ∂(α ⊗ₘ ρ) ≠ ⊤)
    (hP : IsModel a (prior Pi τ x (α ⊗ₘ ρ)) P C) : IsPosterior (prior Pi τ x (α ⊗ₘ ρ)) (experiment P C) (posterior Pi θ₀ y₀ τ α ρ hx ha) := by
  have := isProbabilityMeasure_prior Pi τ hx (α ⊗ₘ ρ)
  refine posterior_of_joint (M := (reference α C m τ).restrict {d | Legal C d}) _ θ₀ _ fun F hF => ?_
  have hP₁ : ∀ᵐ θ ∂Pi, ∀ᵐ ω ∂PoissonProcess.parts (α ⊗ₘ ρ), ∀ i, HasSurvival (fun z => a i (θ,z)) (points (fixedPoints τ x θ)+Measure.sum ω) (P i (θ,points (fixedPoints τ x θ)+Measure.sum ω)) (C i) := by
    have h₁ : ∀ᵐ q ∂Pi.prod (PoissonProcess.law (α ⊗ₘ ρ)), ∀ i,
        HasSurvival (fun z => a i (q.1,z)) (points (fixedPoints τ x q.1)+q.2)
          (P i (q.1,points (fixedPoints τ x q.1)+q.2)) (C i) :=
            ae_of_ae_map (measurable_total hx).aemeasurable hP.ae_hasSurvival_snd
    exact (Measure.ae_ae_of_ae_prod h₁).mono fun θ hθ => ae_of_ae_map PoissonProcess.measurable_sum.aemeasurable hθ
  have m₁ : Measurable fun p : Θ × Measure (ℝ × Y) => ∫⁻ d, F (d,p) ∂experiment P C p := (hF.comp measurable_swap).lintegral_kernel_prod_right'
  have m₂ : Measurable fun q : Θ × Measure (ℝ × Y) => ∫⁻ d, F (d,q.1,points (fixedPoints τ x q.1)+q.2) ∂experiment P C (q.1,points (fixedPoints τ x q.1)+q.2) := m₁.comp (measurable_total hx)
  have m₃ : Measurable fun p : (Fin n → ℝ × Bool) × Θ => evidence τ ρ y₀ (α ⊗ₘ ρ) a x p*∫⁻ q, F (p.1,q) ∂draw τ ρ y₀ (α ⊗ₘ ρ) hx ha p := by
    have h : Measurable fun q : ((Fin n → ℝ × Bool) × Θ) × (Θ × Measure (ℝ × Y)) => F (q.1.1,q.2) := hF.comp (measurable_fst.fst.prodMk measurable_snd)
    exact (measurable_evidence τ ρ y₀ (α ⊗ₘ ρ) hx ha).mul h.lintegral_kernel_prod_right'
  have h₃ := lintegral_lintegral_swap (μ := (reference α C m τ).restrict {d | Legal C d}) (ν := Pi) (f := fun d θ => evidence τ ρ y₀ (α ⊗ₘ ρ) a x (d,θ)*∫⁻ q, F (d,q) ∂draw τ ρ y₀ (α ⊗ₘ ρ) hx ha (d,θ)) m₃.aemeasurable
  rw [prior,lintegral_map m₁ (measurable_total hx),lintegral_prod _ m₂.aemeasurable,h₃]
  refine lintegral_congr_ae ?_
  filter_upwards [hf,hP₁] with θ h₁ h₂
  exact conditional_law_eq hτ hx ha P C y₀ h₁ h₂ hF

end Main

end NonparametricBayes.SurvivalPosterior
