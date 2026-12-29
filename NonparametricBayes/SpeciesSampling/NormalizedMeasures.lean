/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.SpeciesSampling.PoissonPicks
public import NonparametricBayes.SpeciesSampling.StickHeads

/-! # Normalized completely random measures
GV (2017), Definition 14.55, p. 482. A measure on pairs of a location and a jump size gives a measure on the locations, with the jump sizes as weights. It is divided by its total mass. An independent sample from the normalized measure is a sequence of picks with weights equal to the jump sizes.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.NormalizedMeasures
open PoissonPicks SpeciesSampling

variable {S : Type*} [MeasurableSpace S]

/-- The jump size of a marked point. -/
abbrev jump (z : S × ℝ≥0) : ℝ≥0 := z.2

theorem measurable_jump : Measurable (jump (S := S)) := measurable_snd

/-- The sum of the jump sizes. -/
abbrev total (N : Measure (S × ℝ≥0)) : ℝ≥0∞ := size jump N

/-- The measure on the locations with the jump sizes as weights. It is discrete if N is a sum of point masses. -/
def jumpMeasure (N : Measure (S × ℝ≥0)) : Measure S := (N.withDensity fun z => (jump z : ℝ≥0∞)).map Prod.fst

theorem lintegral_jumpMeasure (N : Measure (S × ℝ≥0)) {f : S → ℝ≥0∞} (hf : Measurable f) : ∫⁻ x, f x ∂jumpMeasure N = ∫⁻ z, z.2*f z.1 ∂N := by
  have h : Measurable fun z : S × ℝ≥0 => f z.1 := hf.comp measurable_fst
  rw [jumpMeasure,lintegral_map hf measurable_fst,lintegral_withDensity_eq_lintegral_mul _ measurable_jump.coe_nnreal_ennreal h]
  rfl

/-- The Laplace functional of a completely random measure without fixed atoms and without a deterministic part, GV (2017), display (J.6), p. 599. -/
theorem lintegral_law_eq_expNeg (ν : Measure (S × ℝ≥0)) [SFinite ν] {f : S → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ N, FinitePoisson.expNeg (∫⁻ x, f x ∂jumpMeasure N) ∂PoissonProcess.law ν = FinitePoisson.expNeg (∫⁻ z, 1-FinitePoisson.expNeg (z.2*f z.1) ∂ν) := by
  simp_rw [lintegral_jumpMeasure _ hf]
  exact PoissonProcess.lintegral_law_eq_expNeg ν
      (measurable_snd.coe_nnreal_ennreal.mul (hf.comp measurable_fst))

theorem measurable_jumpMeasure : Measurable (jumpMeasure (S := S)) := (Measure.measurable_map _ measurable_fst).comp (measurable_weighted measurable_jump)

variable [Nonempty S]

/-- The normalized measure. If the total mass is zero or infinite, the value is a fixed point mass. -/
def normalize (N : Measure (S × ℝ≥0)) : ProbabilityMeasure S := orElse ((total N)⁻¹ • jumpMeasure N,⟨Measure.dirac (Classical.arbitrary S),inferInstance⟩)

theorem measurable_normalize : Measurable (normalize (S := S)) := by
  refine measurable_orElse.comp (Measurable.prodMk ?_ measurable_const)
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  simp only [smul_apply,smul_eq_mul]
  exact (measurable_size measurable_jump).inv.mul ((Measure.measurable_coe hA).comp measurable_jumpMeasure)

theorem normalize_coe {N : Measure (S × ℝ≥0)} (h₀ : total N ≠ 0) (h₁ : total N ≠ ⊤) : (normalize N : Measure S) = (total N)⁻¹ • jumpMeasure N := by
  refine orElse_coe ?_ _
  have h := lintegral_jumpMeasure N (measurable_const (a := (1 : ℝ≥0∞)))
  simp only [lintegral_one,mul_one] at h
  rw [smul_apply,h,smul_eq_mul]
  exact ENNReal.inv_mul_cancel h₀ h₁

theorem lintegral_normalize {N : Measure (S × ℝ≥0)} (h₀ : total N ≠ 0) (h₁ : total N ≠ ⊤) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(normalize N : Measure S) = (total N)⁻¹*∫⁻ z, f z.1 ∂sized measurable_jump N := by
  have h : Measurable fun z : S × ℝ≥0 => f z.1 := hf.comp measurable_fst
  rw [normalize_coe h₀ h₁,lintegral_smul_measure,lintegral_jumpMeasure N hf,smul_eq_mul,lintegral_sized measurable_jump h₁.lt_top h]

omit [MeasurableSpace S] [Nonempty S] in
theorem fst_snoc {n : ℕ} (z : Fin n → S × ℝ≥0) (y : S × ℝ≥0) : (fun i => ((Fin.snoc (α := fun _ => S × ℝ≥0) z y : Fin (n+1) → S × ℝ≥0) i).1) = Fin.snoc (α := fun _ => S) (fun i => (z i).1) y.1 := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [Fin.snoc_last]
  · simp only [Fin.snoc_castSucc]

theorem picks_const {Z : Type*} [MeasurableSpace Z] {u : Z → ℝ≥0} (hu : Measurable u) {c : ℝ≥0∞} (hc : c ≠ ⊤) {n : ℕ} (F : (Fin n → Z) → ℝ≥0∞) (N : Measure Z) : picks hu (fun z => c*F z) N = c*picks hu F N := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [picks]
    simp_rw [lintegral_const_mul' c _ hc]
    exact ih _

omit [Nonempty S] in
theorem lintegral_pi_snoc (P : Measure S) [IsProbabilityMeasure P] {n : ℕ} {F : (Fin (n+1) → S) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂(Measure.pi fun _ : Fin (n+1) => P) = ∫⁻ x, ∫⁻ a, F (Fin.snoc (α := fun _ => S) x a) ∂P ∂(Measure.pi fun _ : Fin n => P) := by
  have h₁ := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => P) (Fin.last n)).symm
  rw [← h₁.lintegral_comp hF]
  have h₂ (p : S × (Fin n → S)) : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => S) (Fin.last n)).symm p = Fin.snoc (α := fun _ => S) p.2 p.1 := Fin.insertNth_last' (β := S) p.1 p.2
  simp_rw [h₂]
  exact lintegral_prod_symm' _ (hF.comp ((measurable_snoc n).comp measurable_swap))

/-- Independent draws from the normalized measure are picks with weights equal to the jump sizes. -/
theorem lintegral_pi_normalize_eq {N : Measure (S × ℝ≥0)} (h₀ : total N ≠ 0) (h₁ : total N ≠ ⊤)
    {n : ℕ} {F : (Fin n → S) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂(Measure.pi fun _ : Fin n => (normalize N : Measure S)) = (total N)⁻¹^n*picks measurable_jump (fun z => F fun i => (z i).1) N := by
  induction n with
  | zero =>
    rw [Measure.pi_of_empty _ Fin.elim0,lintegral_dirac,pow_zero,one_mul]
    exact congrArg F (Subsingleton.elim _ _)
  | succ n ih =>
    have h₂ : Measurable fun p : (Fin n → S) × S => F (Fin.snoc (α := fun _ => S) p.1 p.2) := hF.comp (measurable_snoc n)
    rw [lintegral_pi_snoc _ hF,ih (Measurable.lintegral_prod_right' h₂)]
    have h₃ (z : Fin n → S × ℝ≥0) : ∫⁻ a, F (Fin.snoc (α := fun _ => S) (fun i => (z i).1) a) ∂(normalize N : Measure S) = (total N)⁻¹*∫⁻ y, F (fun i => ((Fin.snoc (α := fun _ => S × ℝ≥0) z y : Fin (n+1) → S × ℝ≥0) i).1) ∂sized measurable_jump N := by
      simp_rw [fst_snoc]
      exact lintegral_normalize h₀ h₁ (h₂.comp measurable_prodMk_left)
    simp_rw [h₃]
    rw [picks_const _ (ENNReal.inv_ne_top.mpr h₀),← mul_assoc,← pow_succ]
    rfl

/-- The law of a normalized completely random measure with the given intensity. -/
def ncrmLaw (ν : Measure (S × ℝ≥0)) [SFinite ν] : Measure (ProbabilityMeasure S) := (PoissonProcess.law ν).map normalize

instance (ν : Measure (S × ℝ≥0)) [SFinite ν] : IsProbabilityMeasure (ncrmLaw ν) := (Measure.isProbabilityMeasure_map_iff measurable_normalize.aemeasurable).mpr inferInstance

/-- The joint mean of the random measure and an independent sample, as a sum over the ties in the sample. -/
theorem lintegral_ncrmLaw_eq {ν : Measure (S × ℝ≥0)} [SigmaFinite ν]
    (h₀ : ∀ᵐ N ∂PoissonProcess.law ν, total N ≠ 0) (h₁ : ∀ᵐ N ∂PoissonProcess.law ν, total N ≠ ⊤)
      {n : ℕ} {F : (Fin n → S) × ProbabilityMeasure S → ℝ≥0∞} (hF : Measurable F)
        (hm : Measurable fun P : ProbabilityMeasure S => ∫⁻ x,
          F (x,P) ∂(Measure.pi fun _ : Fin n => (P : Measure S))) :
    ∫⁻ P, ∫⁻ x, F (x,P) ∂(Measure.pi fun _ : Fin n => (P : Measure S)) ∂ncrmLaw ν =
      ∑' c : Fin n → ℕ, {c | IsPath c}.indicator (fun c => part jump ν (fun p => (total p.2)⁻¹^n*F (fun i => (p.1 i).1,normalize p.2)) (height c) c) c := by
  have hG : Measurable fun p : (Fin n → S × ℝ≥0) × Measure (S × ℝ≥0) => (total p.2)⁻¹^n*F (fun i => (p.1 i).1,normalize p.2) := by
    refine Measurable.mul (((measurable_size measurable_jump).comp measurable_snd).inv.pow_const n) (hF.comp (Measurable.prodMk ?_ (measurable_normalize.comp measurable_snd)))
    exact Measurable.of_eval fun i => measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)
  rw [← picks_sum_eq measurable_jump (h₁.mono fun N hN => hN.lt_top) hG,ncrmLaw,
      lintegral_map hm measurable_normalize]
  refine lintegral_congr_ae ?_
  filter_upwards [h₀,h₁] with N hN hN'
  have h₂ : Measurable fun x : Fin n → S => F (x,normalize N) := hF.comp measurable_prodMk_right
  rw [lintegral_pi_normalize_eq hN hN' h₂,
      picks_const _ (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hN))]

end NonparametricBayes.NormalizedMeasures
