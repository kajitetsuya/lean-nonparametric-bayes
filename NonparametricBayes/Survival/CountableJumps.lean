/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.KnownJumps
public import NonparametricBayes.Survival.CoordinateTilt
public import NonparametricBayes.Survival.SurvivalPosterior

/-! # The posterior for right censored data with countably many fixed jump times
GV (2017), Theorem 13.5, p. 400, Theorem 13.15, p. 409, and Theorem 13.32, p. 424. The random measure of the prior consists of points with independent marks at a countable family of fixed times and of an independent Poisson process with the intensity α(dx)ρ(x,dy). Only finitely many fixed times lie before any given time. The posterior has the same form. The laws of the marks at the fixed times are weighted by the likelihood, a mark is added at every new failure time, and the intensity is tilted.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes.CountableJumps
open FinitePoisson HazardSums CensoredLaws WeightedKernels CensoredData CensoredPicks SurvivalWeights PoissonTilt PoissonKernels SurvivalDraw SurvivalFormula ReferenceSupport DominatedPosterior SurvivalPosterior KnownJumps

variable {J Θ Y : Type*} [Countable J] [MeasurableSpace Θ] [MeasurableSpace Y] {n : ℕ} {a : Fin n → Θ × (ℝ × Y) → ℝ≥0∞}

/-- The prior law of the parameter and the random measure. -/
def prior (Pi : Measure Θ) (τ : J → ℝ) (B : J → Measure Y) [∀ j, IsProbabilityMeasure (B j)] (ν : Measure (ℝ × Y)) [SFinite ν] : Measure (Θ × Measure (ℝ × Y)) :=
  (Pi.prod ((Measure.infinitePi B).prod (PoissonProcess.law ν))).map fun q => (q.1,jumps τ q.2.1+q.2.2)

instance (Pi : Measure Θ) [SFinite Pi] (τ : J → ℝ) (B : J → Measure Y) [∀ j, IsProbabilityMeasure (B j)] (ν : Measure (ℝ × Y)) [SFinite ν] : SFinite (prior Pi τ B ν) := by unfold prior; infer_instance

theorem measurable_total (τ : J → ℝ) : Measurable fun q : Θ × (J → Y) × Measure (ℝ × Y) => (q.1,jumps τ q.2.1+q.2.2) :=
  measurable_fst.prodMk (((measurable_jumps τ).comp measurable_snd.fst).add measurable_snd.snd)

theorem isProbabilityMeasure_prior (Pi : Measure Θ) [IsProbabilityMeasure Pi] (τ : J → ℝ)
    (B : J → Measure Y) [∀ j, IsProbabilityMeasure (B j)] (ν : Measure (ℝ × Y)) [SFinite ν] :
      IsProbabilityMeasure (prior Pi τ B ν) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_total τ).aemeasurable).mpr inferInstance

theorem measurable_subst {T U V W : Type*} [MeasurableSpace T] [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace W] {f : T → U → V} (hf : Measurable fun q : T × U => f q.1 q.2) {g : W → T} (hg : Measurable g) {h : W → U} (hh : Measurable h) : Measurable fun w => f (g w) (h w) := hf.comp (hg.prodMk hh)

/-- Only finitely many fixed times lie before any given time. -/
def LocallyFinite (τ : J → ℝ) : Prop := ∀ t : ℝ, {j | τ j ≤ t}.Finite

omit [Countable J] in
/-- Fixed times after all recorded times do not change the fresh failures. -/
theorem fresh_iff_fresh {τ : J → ℝ} {K : Finset J} {c : ℝ} (hK : ∀ j ∉ K, c < τ j)
    {d : Fin n → ℝ × Bool} (hd : ∀ i, (d i).1 ≤ c) (i : Fin n) : Fresh (fun k => τ (pick K k)) d i ↔
      Fresh τ d i := by
  refine and_congr_right fun _ => and_congr_left fun _ => ⟨fun h j => ?_,fun h k => h (pick K k)⟩
  by_cases hj : j ∈ K
  · have h₁ := h (K.equivFin ⟨j,hj⟩)
    simpa only [pick,Equiv.symm_apply_apply] using h₁
  · exact fun h₁ => ((hK j hj).trans_eq h₁).not_ge (hd i)

omit [Countable J] in
theorem added_pick_eq {τ : J → ℝ} {K : Finset J} {d : Fin n → ℝ × Bool}
    (h : ∀ i, Fresh (fun k => τ (pick K k)) d i ↔ Fresh τ d i) (s : Fin n → Y) :
      added (fun k => τ (pick K k)) d s = added τ d s := by
  classical
  unfold added
  simp only [h]

section Fresh
variable {ρ : Kernel ℝ Y} [IsSFiniteKernel ρ] {τ : J → ℝ} (ha : ∀ i, Measurable (a i)) (ν : Measure (ℝ × Y)) [SFinite ν]

/-- The mean over the marks at the fresh failures and the Poisson process, for given marks at the fixed times. -/
def freshMean (ha : ∀ i, Measurable (a i)) (y₀ : Y) (τ : J → ℝ) (ν : Measure (ℝ × Y)) [SFinite ν] (ρ : Kernel ℝ Y) [IsSFiniteKernel ρ] (F : (Fin n → ℝ × Bool) × Θ × Measure (ℝ × Y) → ℝ≥0∞) (p : Input Θ n) (s : J → Y) : ℝ≥0∞ :=
  ∫⁻ r, F (p.1,p.2,jumps τ s+added τ p.1 r.1+r.2) ∂freshDraw τ ρ y₀ ν ha p

theorem measurable_freshMean (y₀ : Y) (τ : J → ℝ) {F : (Fin n → ℝ × Bool) × Θ × Measure (ℝ × Y) → ℝ≥0∞} (hF : Measurable F) : Measurable fun q : Input Θ n × (J → Y) => freshMean ha y₀ τ ν ρ F q.1 q.2 := by
  have h₁ : Measurable fun q : (Input Θ n × (J → Y)) × ((Fin n → Y) × Measure (ℝ × Y)) => added τ q.1.1.1 q.2.1 := (measurable_addedMarks τ).comp (measurable_fst.fst.fst.prodMk measurable_snd.fst)
  have h₂ : Measurable fun q : (Input Θ n × (J → Y)) × ((Fin n → Y) × Measure (ℝ × Y)) => F (q.1.1.1,q.1.1.2,jumps τ q.1.2+added τ q.1.1.1 q.2.1+q.2.2) :=
    hF.comp (measurable_fst.fst.fst.prodMk (measurable_fst.fst.snd.prodMk ((((measurable_jumps τ).comp measurable_fst.snd).add h₁).add measurable_snd.snd)))
  exact h₂.lintegral_kernel_prod_right' (κ := (freshDraw τ ρ y₀ ν ha).comap Prod.fst measurable_fst)

/-- For given marks at the fixed times, the integrand depends on the later marks only through the random measure. -/
theorem integrand_eq (y₀ : Y) {K : Finset J} {c : ℝ} (hK : ∀ j ∉ K, c < τ j) {F : (Fin n → ℝ × Bool) × Θ × Measure (ℝ × Y) → ℝ≥0∞} (hF : Measurable F) (θ : Θ) (s : J → Y) {d : Fin n → ℝ × Bool} (hd : ∀ i, (d i).1 ≤ c) :
    SurvivalDraw.evidence (fun k => τ (pick K k)) ρ y₀ ν a (fun _ k => s (pick K k)) (d,θ)*∫⁻ q, F (d,q.1,tail τ K s+q.2) ∂SurvivalDraw.draw (fun k => τ (pick K k)) ρ y₀ ν (measurable_const : Measurable fun (_ : Θ) k => s (pick K k)) ha (d,θ) =
      (∏ j ∈ K, markWeight a ((d,θ),(τ j,s j)))*(freshEvidence τ ρ y₀ ν a (d,θ)*freshMean ha y₀ τ ν ρ F (d,θ) s) := by
  have h₁ := fresh_iff_fresh hK hd
  have h₂ : SurvivalDraw.evidence (fun k => τ (pick K k)) ρ y₀ ν a (fun _ k => s (pick K k)) (d,θ) = (∏ j ∈ K, markWeight a ((d,θ),(τ j,s j)))*freshEvidence τ ρ y₀ ν a (d,θ) := by
    unfold SurvivalDraw.evidence freshEvidence
    rw [← prod_pick K fun j => markWeight a ((d,θ),(τ j,s j)),Finset.prod_congr rfl fun i _ => markMass_congr (a := a) (fun k => τ (pick K k)) ρ y₀ (p := (d,θ)) h₁ i]
    rfl
  have m₁ : Measurable fun q : Θ × Measure (ℝ × Y) => F (d,q.1,tail τ K s+q.2) := hF.comp (measurable_const.prodMk (measurable_fst.prodMk (measurable_const.add measurable_snd)))
  have m₂ : Measurable fun r : (Fin n → Y) × Measure (ℝ × Y) => F (d,θ,jumps τ s+added τ d r.1+r.2) := by
    have h : Measurable fun r : (Fin n → Y) × Measure (ℝ × Y) => added τ d r.1 := (measurable_addedMarks τ).comp (measurable_const.prodMk measurable_fst)
    exact hF.comp (measurable_const.prodMk (measurable_const.prodMk ((measurable_const.add h).add measurable_snd)))
  have h₃ : freshMean ha y₀ τ ν ρ F (d,θ) s = ∫⁻ u, ∫⁻ N, F (d,θ,jumps τ s+added τ d u+N) ∂tiltKernel ν (measurable_riskSum ha) (d,θ) ∂markDraw τ ρ y₀ ha (d,θ) := by
    unfold freshMean freshDraw
    rw [Kernel.prod_apply]
    exact lintegral_prod _ m₂.aemeasurable
  rw [h₂,mul_assoc,h₃,SurvivalDraw.lintegral_draw _ ρ y₀ ν _ ha (d,θ) m₁,markDraw_congr (fun k => τ (pick K k)) ρ y₀ ha (p := (d,θ)) h₁]
  congr 2
  refine lintegral_congr fun u => lintegral_congr fun N => ?_
  have h₄ : tail τ K s+(points (fixedPoints (fun k => τ (pick K k)) (fun (_ : Θ) k => s (pick K k)) θ)+added (fun k => τ (pick K k)) d u+N) = jumps τ s+added τ d u+N := by
    rw [added_pick_eq h₁,jumps_eq τ K s,← add_assoc,← add_assoc]
    rfl
  exact congrArg (fun M => F (d,θ,M)) h₄

theorem measurable_integrand (y₀ : Y) (K : Finset J) (θ : Θ) {F : (Fin n → ℝ × Bool) × Θ × Measure (ℝ × Y) → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun q : (J → Y) × (Fin n → ℝ × Bool) => (∏ j ∈ K, markWeight a ((q.2,θ),(τ j,q.1 j)))*(freshEvidence τ ρ y₀ ν a (q.2,θ)*freshMean ha y₀ τ ν ρ F (q.2,θ) q.1) := by
  have m₁ : Measurable fun q : (J → Y) × (Fin n → ℝ × Bool) => ((q.2,θ) : Input Θ n) := measurable_snd.prodMk measurable_const
  have m₂ (j : J) : Measurable fun q : (J → Y) × (Fin n → ℝ × Bool) => markWeight a ((q.2,θ),(τ j,q.1 j)) :=
    measurable_subst (f := fun (p : Input Θ n) y => markWeight a (p,(τ j,y))) (measurable_knownWeight τ ha j) m₁ ((measurable_pi_apply j).comp measurable_fst)
  have m₃ : Measurable fun q : (J → Y) × (Fin n → ℝ × Bool) => freshMean ha y₀ τ ν ρ F (q.2,θ) q.1 := measurable_subst (measurable_freshMean ha ν y₀ τ hF) m₁ measurable_fst
  have m₄ : Measurable fun q : (J → Y) × (Fin n → ℝ × Bool) => freshEvidence τ ρ y₀ ν a (q.2,θ) := (measurable_freshEvidence τ ρ y₀ ν ha).comp m₁
  exact (Finset.measurable_fun_prod _ fun j _ => m₂ j).mul (m₄.mul m₃)

end Fresh

section Main
variable {α : Measure ℝ} [SigmaFinite α] [NullSingletonClass α] {ρ : Kernel ℝ Y} [IsSFiniteKernel ρ] [∀ x, SigmaFinite (ρ x)] [SigmaFinite (α ⊗ₘ ρ)]
  {τ : J → ℝ} (hτ : Function.Injective τ) (ha : ∀ i, Measurable (a i)) (P : Fin n → Kernel (Θ × Measure (ℝ × Y)) EReal) [∀ i, IsMarkovKernel (P i)] (C : Fin n → ℝ)

/-- The reference measure for the data, with the fixed times in K. -/
def base (α : Measure ℝ) (τ : J → ℝ) (C : Fin n → ℝ) (K : Finset J) : Measure (Fin n → ℝ × Bool) := (reference α C K.card fun k => τ (pick K k)).restrict {d | Legal C d}

instance (α : Measure ℝ) [SFinite α] (τ : J → ℝ) (C : Fin n → ℝ) (K : Finset J) : SFinite (base α τ C K) := by unfold base; infer_instance

omit [Countable J] [NullSingletonClass α] in
/-- All recorded times are at most the censoring times. -/
theorem ae_base_le (K : Finset J) {c : ℝ} (hc : ∀ i, C i ≤ c) : ∀ᵐ d ∂base α τ C K, ∀ i, (d i).1 ≤
    c := by
  have h₁ := ae_regular (α := α) (A := ∅) MeasurableSet.empty measure_empty C fun k => τ (pick K k)
  filter_upwards [ae_restrict_of_ae h₁,ae_restrict_mem (measurableSet_legal C)] with d hd hl i
  cases h : (d i).2 with
  | false => exact ((hd i).1 h).le.trans (hc i)
  | true => exact (hl i h).trans (hc i)

include hτ in
/-- The joint law of the data and the random measure for a fixed parameter and fixed marks. -/
theorem lintegral_law_eq_lintegral_base (y₀ : Y) {K : Finset J} {c : ℝ} (hK : ∀ j ∉ K, c < τ j)
    (hc : ∀ i, C i ≤ c) {θ : Θ} (s : J → Y)
    (hf : ∀ i, ∀ t : ℝ, ∫⁻ z, {z : ℝ × Y | z.1 ≤ t}.indicator (chance fun z => a i (θ,z)) z ∂(α ⊗ₘ ρ) ≠ ⊤)
    (hP : ∀ᵐ ω ∂PoissonProcess.parts (α ⊗ₘ ρ), ∀ i, HasSurvival (fun z => a i (θ,z)) (jumps τ s+Measure.sum ω) (P i (θ,jumps τ s+Measure.sum ω)) (C i))
    {F : (Fin n → ℝ × Bool) × Θ × Measure (ℝ × Y) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ N, ∫⁻ d, F (d,θ,jumps τ s+N) ∂experiment P C (θ,jumps τ s+N) ∂PoissonProcess.law (α ⊗ₘ ρ) =
      ∫⁻ d, (∏ j ∈ K, markWeight a ((d,θ),(τ j,s j)))*(freshEvidence τ ρ y₀ (α ⊗ₘ ρ) a (d,θ)*freshMean ha y₀ τ (α ⊗ₘ ρ) ρ F (d,θ) s) ∂base α τ C K := by
  have hx : Measurable fun (_ : Θ) k => s (pick K k) := measurable_const
  have hm : Measurable fun p : Θ × Measure (ℝ × Y) => (p.1,tail τ K s+p.2) := measurable_fst.prodMk (measurable_const.add measurable_snd)
  have e (N : Measure (ℝ × Y)) : tail τ K s+(points (fixedPoints (fun k => τ (pick K k)) (fun (_ : Θ) k => s (pick K k)) θ)+N) = jumps τ s+N := by
    rw [jumps_eq τ K s,add_assoc]
    rfl
  have hτ' : Function.Injective fun k => τ (pick K k) := hτ.comp (pick_injective K)
  have h₁ :=
      SurvivalPosterior.conditional_law_eq (a := a) (α := α) (ρ := ρ) hτ' hx ha
        (fun i => (P i).comap (fun p => (p.1,tail τ K s+p.2)) hm) C y₀ (θ := θ) hf
          (hP.mono fun ω hω i => by
    have hb : Measurable fun z => a i (θ,z) := (ha i).comp measurable_prodMk_left
    have h₂ (t : ℝ) (ht : t ≤ C i) :=
        through_tail_eq τ hK s hb (ht.trans (hc i))
          (points (fixedPoints (fun k => τ (pick K k)) (fun (_ : Θ) k => s (pick K k))
            θ)+Measure.sum ω)
    simp only [e] at h₂
    refine ⟨?_,fun q hq => ?_⟩
    · rw [Kernel.comap_apply,← h₂ (C i) le_rfl]
      simp only [e]
      exact (hω i).1
    · rw [Kernel.comap_apply,← h₂ q hq]
      simp only [e]
      exact (hω i).2 q hq) (F := fun q => F (q.1,q.2.1,tail τ K s+q.2.2)) (hF.comp (measurable_fst.prodMk (hm.comp measurable_snd)))
  have h₃ (N : Measure (ℝ × Y)) : experiment (fun i => (P i).comap (fun p => (p.1,tail τ K s+p.2)) hm) C (θ,points (fixedPoints (fun k => τ (pick K k)) (fun (_ : Θ) k => s (pick K k)) θ)+N) = experiment P C (θ,jumps τ s+N) := by
    rw [experiment_apply,experiment_apply]
    simp only [Kernel.comap_apply,e]
  simp only [h₃,e] at h₁
  exact h₁.trans
      (lintegral_congr_ae
        ((ae_base_le C K hc).mono fun d hd => integrand_eq ha (α ⊗ₘ ρ) y₀ hK hF θ s hd))

variable (B : J → Measure Y) [∀ j, IsProbabilityMeasure (B j)]

omit [∀ x, SigmaFinite (ρ x)] in
/-- The independent marks at the fixed times are integrated out. -/
theorem lintegral_infinitePi_eq_evidence (y₀ : Y) {K : Finset J} {c : ℝ} (hK : ∀ j ∉ K, c < τ j)
    (θ : Θ) {d : Fin n → ℝ × Bool} (hd : ∀ i, (d i).1 ≤ c) (ν : Measure (ℝ × Y)) [SFinite ν]
      {F : (Fin n → ℝ × Bool) × Θ × Measure (ℝ × Y) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ s, (∏ j ∈ K, markWeight a ((d,θ),(τ j,s j)))*(freshEvidence τ ρ y₀ ν a (d,θ)*freshMean ha y₀ τ ν ρ F (d,θ) s) ∂Measure.infinitePi B = KnownJumps.evidence τ B ρ y₀ ν a (d,θ)*∫⁻ q, F (d,q) ∂draw τ B ρ y₀ ν ha (d,θ) := by
  have m₁ : Measurable fun s : J → Y => freshMean ha y₀ τ ν ρ F (d,θ) s := measurable_subst (measurable_freshMean ha ν y₀ τ hF) measurable_const measurable_id
  have m₂ (j : J) : Measurable fun y => markWeight a ((d,θ),(τ j,y)) := measurable_subst (f := fun (p : Input Θ n) y => markWeight a (p,(τ j,y))) (measurable_knownWeight τ ha j) measurable_const measurable_id
  have h₁ :=
      CoordinateTilt.lintegral_infinitePi_eq (B := B) (B' := fun j => knownMark τ B y₀ ha j (d,θ))
        (w := fun j y => markWeight a ((d,θ),(τ j,y))) (c := fun j => knownMass τ B a j (d,θ))
          (K := K) m₂
    (fun j _ => ne_top_of_le_ne_top ENNReal.one_ne_top (knownMass_le τ B j (d,θ)))
      (fun j _ f hf => lintegral_known τ B y₀ ha j (d,θ) hf)
        (fun j hj => (knownMass_eq_one_and_knownMark_eq τ B y₀ ha hd θ (hK j hj)).2)
          (m₁.const_mul (freshEvidence τ ρ y₀ ν a (d,θ)))
  have m₃ : Measurable fun q : Θ × Measure (ℝ × Y) => F (d,q) := hF.comp measurable_prodMk_left
  rw [h₁,lintegral_const_mul _ m₁,lintegral_draw τ B ρ y₀ ν ha (d,θ) m₃,KnownJumps.evidence,knownFactor_eq τ B hd θ hK,mul_assoc]
  rfl

include hτ in
/-- The joint law of the data and the random measure for a fixed parameter. -/
theorem lintegral_infinitePi_eq_lintegral_base (y₀ : Y) {K : Finset J} {c : ℝ}
    (hK : ∀ j ∉ K, c < τ j) (hc : ∀ i, C i ≤ c) {θ : Θ}
    (hf : ∀ i, ∀ t : ℝ, ∫⁻ z, {z : ℝ × Y | z.1 ≤ t}.indicator (chance fun z => a i (θ,z)) z ∂(α ⊗ₘ ρ) ≠ ⊤)
    (hP : ∀ᵐ s ∂Measure.infinitePi B, ∀ᵐ ω ∂PoissonProcess.parts (α ⊗ₘ ρ), ∀ i, HasSurvival (fun z => a i (θ,z)) (jumps τ s+Measure.sum ω) (P i (θ,jumps τ s+Measure.sum ω)) (C i))
    {F : (Fin n → ℝ × Bool) × Θ × Measure (ℝ × Y) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ s, ∫⁻ N, ∫⁻ d, F (d,θ,jumps τ s+N) ∂experiment P C (θ,jumps τ s+N) ∂PoissonProcess.law (α ⊗ₘ ρ) ∂Measure.infinitePi B =
      ∫⁻ d, KnownJumps.evidence τ B ρ y₀ (α ⊗ₘ ρ) a (d,θ)*∫⁻ q, F (d,q) ∂draw τ B ρ y₀ (α ⊗ₘ ρ) ha (d,θ) ∂base α τ C K := by
  have m := measurable_integrand (τ := τ) (ρ := ρ) ha (α ⊗ₘ ρ) y₀ K θ hF
  have h₁ := lintegral_lintegral_swap (μ := Measure.infinitePi B) (ν := base α τ C K) (f := fun s d => (∏ j ∈ K, markWeight a ((d,θ),(τ j,s j)))*(freshEvidence τ ρ y₀ (α ⊗ₘ ρ) a (d,θ)*freshMean ha y₀ τ (α ⊗ₘ ρ) ρ F (d,θ) s)) m.aemeasurable
  refine (lintegral_congr_ae
      (hP.mono fun s hs => lintegral_law_eq_lintegral_base hτ ha P C y₀ hK hc s hf hs hF)).trans
        (h₁.trans ?_)
  exact lintegral_congr_ae
      ((ae_base_le C K hc).mono fun d hd => lintegral_infinitePi_eq_evidence ha B y₀ hK θ hd
        (α ⊗ₘ ρ) hF)

end Main

section Covariates
variable {V : Type*} [MeasurableSpace V] {a : Fin n → (Θ × V) × (ℝ × Y) → ℝ≥0∞}

theorem posterior_congr {A X : Type*} [MeasurableSpace A] [MeasurableSpace X] {π : Measure A} [SFinite π] {K : Kernel A X} [IsSFiniteKernel K] {Q Q' : Kernel X A} [IsSFiniteKernel Q] [IsSFiniteKernel Q'] (h : Q = Q') (h' : IsPosterior π K Q') : IsPosterior π K Q := by
  subst h
  exact h'

theorem measurable_arrange : Measurable fun p : (V × (Fin n → ℝ × Bool)) × Θ => ((p.1.2,p.2,p.1.1) : Input (Θ × V) n) := measurable_fst.snd.prodMk (measurable_snd.prodMk measurable_fst.fst)

/-- The posterior draw, given the covariates, the data, and the parameter. -/
def covariateDraw (y₀ : Y) (τ : J → ℝ) (B : J → Measure Y) [∀ j, IsProbabilityMeasure (B j)] (ν : Measure (ℝ × Y)) [SFinite ν] (ρ : Kernel ℝ Y) [IsSFiniteKernel ρ] (ha : ∀ i, Measurable (a i)) : Kernel ((V × (Fin n → ℝ × Bool)) × Θ) (Θ × Measure (ℝ × Y)) :=
  ((draw τ B ρ y₀ ν ha).map fun q : (Θ × V) × Measure (ℝ × Y) => (q.1.1,q.2)).comap _ measurable_arrange

theorem measurable_forget : Measurable fun q : (Θ × V) × Measure (ℝ × Y) => (q.1.1,q.2) := measurable_fst.fst.prodMk measurable_snd

instance (y₀ : Y) (τ : J → ℝ) (B : J → Measure Y) [∀ j, IsProbabilityMeasure (B j)] (ν : Measure (ℝ × Y)) [SFinite ν] (ρ : Kernel ℝ Y) [IsSFiniteKernel ρ] (ha : ∀ i, Measurable (a i)) : IsMarkovKernel (covariateDraw y₀ τ B ν ρ ha) := by
  unfold covariateDraw
  have := Kernel.IsMarkovKernel.map (draw τ B ρ y₀ ν ha) measurable_forget
  infer_instance

/-- The posterior law of the parameter and the random measure, given the covariates and the data. The parameter has the density proportional to the evidence, and given the parameter the random measure is the posterior draw. -/
def posterior (Pi : Measure Θ) [SFinite Pi] (θ₀ : Θ) (y₀ : Y) (τ : J → ℝ) (B : J → Measure Y) [∀ j, IsProbabilityMeasure (B j)] (ν : Measure (ℝ × Y)) [SFinite ν] (ρ : Kernel ℝ Y) [IsSFiniteKernel ρ] (ha : ∀ i, Measurable (a i)) : Kernel (V × (Fin n → ℝ × Bool)) (Θ × Measure (ℝ × Y)) :=
  mixture Pi ((measurable_evidence τ B ρ y₀ ν ha).comp measurable_arrange) θ₀ (covariateDraw y₀ τ B ν ρ ha)

instance (Pi : Measure Θ) [SFinite Pi] (θ₀ : Θ) (y₀ : Y) (τ : J → ℝ) (B : J → Measure Y) [∀ j, IsProbabilityMeasure (B j)] (ν : Measure (ℝ × Y)) [SFinite ν] (ρ : Kernel ℝ Y) [IsSFiniteKernel ρ] (ha : ∀ i, Measurable (a i)) : IsMarkovKernel (posterior Pi θ₀ y₀ τ B ν ρ ha) := by
  unfold posterior
  infer_instance

variable {α : Measure ℝ} [SigmaFinite α] [NullSingletonClass α] {ρ : Kernel ℝ Y} [IsSFiniteKernel ρ] [∀ x, SigmaFinite (ρ x)] [SigmaFinite (α ⊗ₘ ρ)]
  {τ : J → ℝ} (hτ : Function.Injective τ) (ha : ∀ i, Measurable (a i)) (P : Fin n → Kernel (Θ × Measure (ℝ × Y)) EReal) [∀ i, IsMarkovKernel (P i)] (C : Fin n → ℝ) (B : J → Measure Y) [∀ j, IsProbabilityMeasure (B j)]

include hτ in
/-- The posterior for right censored data with given covariates and censoring times. -/
theorem isPosterior (hl : LocallyFinite τ) (Pi : Measure Θ) [IsProbabilityMeasure Pi] (θ₀ : Θ) (y₀ : Y) (v : V)
    (hf : ∀ᵐ θ ∂Pi, ∀ i, ∀ t : ℝ, ∫⁻ z, {z : ℝ × Y | z.1 ≤ t}.indicator (chance fun z => a i ((θ,v),z)) z ∂(α ⊗ₘ ρ) ≠ ⊤)
    (hP : IsModel (fun i q => a i ((q.1,v),q.2)) (prior Pi τ B (α ⊗ₘ ρ)) P C) :
    IsPosterior (prior Pi τ B (α ⊗ₘ ρ)) (experiment P C) ((posterior Pi θ₀ y₀ τ B (α ⊗ₘ ρ) ρ ha).comap (fun d => (v,d)) measurable_prodMk_left) := by
  have := isProbabilityMeasure_prior Pi τ B (α ⊗ₘ ρ)
  obtain ⟨c,hc⟩ : ∃ c, ∀ i, C i ≤ c := (Set.finite_range C).bddAbove.imp fun c hc i => hc (mem_range_self i)
  have hK : ∀ j ∉ (hl c).toFinset, c < τ j := fun j hj => not_le.mp fun h => hj ((hl c).mem_toFinset.mpr h)
  have m₀ : Measurable fun p : (Fin n → ℝ × Bool) × Θ => ((p.1,p.2,v) : Input (Θ × V) n) := measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  have hE : Measurable fun p : (Fin n → ℝ × Bool) × Θ => KnownJumps.evidence τ B ρ y₀ (α ⊗ₘ ρ) a (p.1,p.2,v) := (measurable_evidence τ B ρ y₀ (α ⊗ₘ ρ) ha).comp m₀
  refine posterior_congr (comap_mixture_eq_mixture Pi _ θ₀ _ measurable_prodMk_left hE) ?_
  refine posterior_of_joint (M := base α τ C (hl c).toFinset) _ θ₀ _ fun F hF => ?_
  have hP₁ : ∀ᵐ θ ∂Pi, ∀ᵐ s ∂Measure.infinitePi B, ∀ᵐ ω ∂PoissonProcess.parts (α ⊗ₘ ρ), ∀ i, HasSurvival (fun z => a i ((θ,v),z)) (jumps τ s+Measure.sum ω) (P i (θ,jumps τ s+Measure.sum ω)) (C i) := by
    have h₁ : ∀ᵐ q ∂Pi.prod ((Measure.infinitePi B).prod (PoissonProcess.law (α ⊗ₘ ρ))), ∀ i,
        HasSurvival (fun z => a i ((q.1,v),z)) (jumps τ q.2.1+q.2.2) (P i (q.1,jumps τ q.2.1+q.2.2))
          (C i) := ae_of_ae_map (measurable_total τ).aemeasurable hP.ae_hasSurvival_snd
    exact (Measure.ae_ae_of_ae_prod h₁).mono fun θ hθ => (Measure.ae_ae_of_ae_prod hθ).mono fun s hs => ae_of_ae_map PoissonProcess.measurable_sum.aemeasurable hs
  have hF₁ : Measurable fun q : (Fin n → ℝ × Bool) × (Θ × V) × Measure (ℝ × Y) => F (q.1,q.2.1.1,q.2.2) := hF.comp (measurable_fst.prodMk (measurable_forget.comp measurable_snd))
  have hL (d : Fin n → ℝ × Bool) (θ : Θ) : ∫⁻ q, F (d,q) ∂covariateDraw y₀ τ B (α ⊗ₘ ρ) ρ ha ((v,d),θ) = ∫⁻ q, F (d,q.1.1,q.2) ∂draw τ B ρ y₀ (α ⊗ₘ ρ) ha (d,θ,v) := by
    rw [covariateDraw,Kernel.comap_apply]
    exact Kernel.lintegral_map _ measurable_forget _ (hF.comp measurable_prodMk_left)
  simp only [Kernel.comap_apply,hL]
  have m₁ : Measurable fun p : Θ × Measure (ℝ × Y) => ∫⁻ d, F (d,p) ∂experiment P C p := (hF.comp measurable_swap).lintegral_kernel_prod_right'
  have m₂ : Measurable fun q : Θ × (J → Y) × Measure (ℝ × Y) => ∫⁻ d, F (d,q.1,jumps τ q.2.1+q.2.2) ∂experiment P C (q.1,jumps τ q.2.1+q.2.2) := m₁.comp (measurable_total τ)
  have m₃ : Measurable fun p : (Fin n → ℝ × Bool) × Θ => KnownJumps.evidence τ B ρ y₀ (α ⊗ₘ ρ) a (p.1,p.2,v)*∫⁻ q, F (p.1,q.1.1,q.2) ∂draw τ B ρ y₀ (α ⊗ₘ ρ) ha (p.1,p.2,v) := by
    have h : Measurable fun q : (Input (Θ × V) n) × ((Θ × V) × Measure (ℝ × Y)) => F (q.1.1,q.2.1.1,q.2.2) := hF₁.comp (measurable_fst.fst.prodMk measurable_snd)
    exact hE.mul (h.lintegral_kernel_prod_right'.comp m₀)
  have h₃ := lintegral_lintegral_swap (μ := base α τ C (hl c).toFinset) (ν := Pi) (f := fun d θ => KnownJumps.evidence τ B ρ y₀ (α ⊗ₘ ρ) a (d,θ,v)*∫⁻ q, F (d,q.1.1,q.2) ∂draw τ B ρ y₀ (α ⊗ₘ ρ) ha (d,θ,v)) m₃.aemeasurable
  rw [prior,lintegral_map m₁ (measurable_total τ),lintegral_prod _ m₂.aemeasurable]
  refine Eq.trans (lintegral_congr_ae ?_) h₃.symm
  filter_upwards [hf,hP₁] with θ h₁ h₂
  have m₄ : Measurable fun q : (J → Y) × Measure (ℝ × Y) => ∫⁻ d, F (d,θ,jumps τ q.1+q.2) ∂experiment P C (θ,jumps τ q.1+q.2) := m₂.comp measurable_prodMk_left
  have h₄ :=
      lintegral_infinitePi_eq_lintegral_base hτ ha
        (fun i => (P i).comap (fun q : (Θ × V) × Measure (ℝ × Y) => (q.1.1,q.2)) measurable_forget)
          C B y₀ hK hc (θ := (θ,v)) h₁ h₂ hF₁
  have h₅ (N : Measure (ℝ × Y)) : experiment (fun i => (P i).comap (fun q : (Θ × V) × Measure (ℝ × Y) => (q.1.1,q.2)) measurable_forget) C ((θ,v),N) = experiment P C (θ,N) := by
    rw [experiment_apply,experiment_apply]
    rfl
  simp only [h₅] at h₄
  exact (lintegral_prod _ m₄.aemeasurable).trans h₄

end Covariates

end NonparametricBayes.CountableJumps
