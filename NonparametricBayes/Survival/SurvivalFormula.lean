/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.SurvivalDraw
public import NonparametricBayes.Survival.ReferenceSupport

/-! # The likelihood of censored data for a fixed parameter
GV (2017), Section 13.4, pp. 409–412, and Section 13.6, pp. 424–426. For every data point in the support of the reference measure, the mean over the marks and the Poisson process is the evidence times the mean under the posterior draw.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes.SurvivalFormula
open FinitePoisson HazardSums WeightedKernels MarkedProducts CensoredData CensoredPicks SurvivalWeights PoissonTilt PoissonKernels SurvivalDraw ReferenceSupport

variable {Θ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Y] {n m : ℕ} {a : Fin n → Θ × (ℝ × Y) → ℝ≥0∞}

/-- All failures are recorded before their censoring times. -/
def Legal (C : Fin n → ℝ) (d : Fin n → ℝ × Bool) : Prop := ∀ i, (d i).2 = true → (d i).1 ≤ C i

theorem measurableSet_legal (C : Fin n → ℝ) : MeasurableSet {d | Legal C d} := by
  have h (i : Fin n) : MeasurableSet {d : Fin n → ℝ × Bool | (d i).2 = true → (d i).1 ≤ C i} := by
    have m : Measurable fun d : Fin n → ℝ × Bool => d i := measurable_pi_apply i
    have h₁ : MeasurableSet {d : Fin n → ℝ × Bool | (d i).2 = true} := m.snd (measurableSet_singleton true)
    exact h₁.imp (measurableSet_le m.fst measurable_const)
  have h' : {d | Legal C d} = ⋂ i, {d : Fin n → ℝ × Bool | (d i).2 = true → (d i).1 ≤ C i} := by
    ext d
    simp only [mem_iInter]
    rfl
  rw [h']
  exact MeasurableSet.iInter h

/-- The product of the survival factors. -/
def factors (a : Fin n → Θ × (ℝ × Y) → ℝ≥0∞) (C : Fin n → ℝ) (θ : Θ) (p : (Fin n → ℝ × Bool) × Measure (ℝ × Y)) : ℝ≥0∞ := ∏ i, factor (fun z => a i (θ,z)) (C i) (p.1 i,p.2)

theorem measurable_factors (ha : ∀ i, Measurable (a i)) (C : Fin n → ℝ) (θ : Θ) : Measurable (factors a C θ) := by
  refine Finset.measurable_fun_prod _ fun i _ => ?_
  have h₁ : Measurable fun z => a i (θ,z) := (ha i).comp measurable_prodMk_left
  exact (measurable_factor h₁ (C i)).comp (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)

theorem factors_eq_expNeg (ha : ∀ i, Measurable (a i)) {C : Fin n → ℝ} {d : Fin n → ℝ × Bool}
    (h : Legal C d) (h' : ∀ i, (d i).2 = false → (d i).1 = C i) (θ : Θ) (N : Measure (ℝ × Y)) :
    factors a C θ (d,N) = expNeg (∫⁻ z, riskSum a ((d,θ),z) ∂N) := by
  classical
  have h₁ (i : Fin n) : Measurable (riskSize (fun z => a i (θ,z)) (d i)) := by
    have h₂ : MeasurableSet {z : ℝ × Y | AtRisk (d i) z.1} := (measurable_const.prodMk measurable_fst : Measurable fun z : ℝ × Y => (d i,z.1)) measurableSet_atRisk
    exact Measurable.ite h₂ ((ha i).comp measurable_prodMk_left) measurable_const
  unfold riskSum
  rw [lintegral_finsetSum _ fun i _ => h₁ i,expNeg_sum]
  exact Finset.prod_congr rfl fun i _ => factor_eq (h i) (h' i) N

omit [MeasurableSpace Θ] in
theorem factors_eq_zero {C : Fin n → ℝ} {d : Fin n → ℝ × Bool} (h : ¬Legal C d) (θ : Θ)
    (N : Measure (ℝ × Y)) : factors a C θ (d,N) = 0 := by
  classical
  simp only [Legal,not_forall] at h
  obtain ⟨i,h₁,h₂⟩ := h
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp only [factor]
  rw [ite_eq_left h₁,ite_eq_right h₂]

/-- The failure probabilities up to the censoring times. -/
def hazards (a : Fin n → Θ × (ℝ × Y) → ℝ≥0∞) (C : Fin n → ℝ) (θ : Θ) (i : Fin n) (z : ℝ × Y) : ℝ≥0∞ := hazard (fun z => a i (θ,z)) (C i) z

omit [MeasurableSpace Θ] [MeasurableSpace Y] in
theorem hit_eq_hits {C : Fin n → ℝ} {d : Fin n → ℝ × Bool} (h : Legal C d) (θ : Θ) (z : ℝ × Y) :
    hit (hazards a C θ) d z = hits a ((d,θ),z) := by
  classical
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h₁ : (d i).2 = true ∧ (d i).1 = z.1
  · rw [ite_eq_left h₁,ite_eq_left h₁,hazards,coe_hazard]
    exact indicator_of_mem (s := {z : ℝ × Y | z.1 ≤ C i}) (show z.1 ≤ C i from h₁.2 ▸ h i h₁.1) _
  · rw [ite_eq_right h₁,ite_eq_right h₁]

omit [MeasurableSpace Θ] [MeasurableSpace Y] in
/-- A failure bounds the likelihood of the mark by one of its factors. -/
theorem markWeight_le {d : Fin n → ℝ × Bool} {i : Fin n} (h : (d i).2 = true) (θ : Θ) (s : Y) : markWeight a ((d,θ),((d i).1,s)) ≤ chance (fun z => a i (θ,z)) ((d i).1,s) := by
  classical
  refine (mul_le_of_le_one_right' (expNeg_le_one _)).trans ?_
  unfold hits hit
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),ite_eq_left ⟨h,rfl⟩]
  refine mul_le_of_le_one_right' (Finset.prod_le_one fun j _ => ?_)
  split_ifs
  · exact chance_le_one _
  · exact le_rfl

variable (τ : Fin m → ℝ) (ρ : Kernel ℝ Y) (y₀ : Y)

/-- The times at which a normalizing constant can be infinite. -/
def badTimes (a : Fin n → Θ × (ℝ × Y) → ℝ≥0∞) (C : Fin n → ℝ) (θ : Θ) : Set ℝ := ⋃ i, {x | x ≤ C i ∧ ∫⁻ s, chance (fun z => a i (θ,z)) (x,s) ∂ρ x = ⊤}

theorem measurable_chanceMass [IsSFiniteKernel ρ] (ha : ∀ i, Measurable (a i)) (θ : Θ) (i : Fin n) : Measurable fun x => ∫⁻ s, chance (fun z => a i (θ,z)) (x,s) ∂ρ x := by
  have h₁ : Measurable (chance fun z => a i (θ,z)) := measurable_chance ((ha i).comp measurable_prodMk_left)
  exact h₁.lintegral_kernel_prod_right'

theorem measurableSet_badTimes [IsSFiniteKernel ρ] (ha : ∀ i, Measurable (a i)) (C : Fin n → ℝ) (θ : Θ) : MeasurableSet (badTimes ρ a C θ) :=
  MeasurableSet.iUnion fun i => (measurableSet_le measurable_id measurable_const).inter (measurable_chanceMass ρ ha θ i (measurableSet_singleton ⊤))

theorem measure_badTimes_eq_zero {α : Measure ℝ} [SFinite α] [IsSFiniteKernel ρ]
    (ha : ∀ i, Measurable (a i)) {C : Fin n → ℝ} {θ : Θ}
    (hf : ∀ i, ∫⁻ z, {z : ℝ × Y | z.1 ≤ C i}.indicator (chance fun z => a i (θ,z)) z ∂(α ⊗ₘ ρ) ≠ ⊤) : α (badTimes ρ a C θ) = 0 := by
  refine measure_iUnion_null fun i => ?_
  have h₁ : Measurable ({z : ℝ × Y | z.1 ≤ C i}.indicator (chance fun z => a i (θ,z))) := (measurable_chance ((ha i).comp measurable_prodMk_left)).indicator (measurableSet_upto (C i))
  have h₂ := hf i
  rw [Measure.lintegral_compProd h₁] at h₂
  have h₃ := ae_lt_top h₁.lintegral_kernel_prod_right' h₂
  refine measure_mono_null ?_ h₃
  intro x hx h₄
  refine (show ∫⁻ s, {z : ℝ × Y | z.1 ≤ C i}.indicator (chance fun z => a i (θ,z)) (x,s) ∂ρ x < ⊤ from h₄).ne ?_
  rw [← hx.2]
  exact lintegral_congr fun s => indicator_of_mem (s := {z : ℝ × Y | z.1 ≤ C i}) hx.1 _

theorem markMass_ne_top {C : Fin n → ℝ} {d : Fin n → ℝ × Bool} (h : Legal C d) {θ : Θ} (hA : ∀ i, Fresh τ d i → (d i).1 ∉ badTimes ρ a C θ) (i : Fin n) : markMass τ ρ y₀ a i (d,θ) ≠ ⊤ := by
  classical
  have h₀ : markMass τ ρ y₀ a i (d,θ) = ∫⁻ s, freshWeight τ a i ((d,θ),s) ∂markLaw ρ y₀ i (τ,d) := by rw [← baseMark_eq (Θ := Θ) τ ρ y₀ i (d,θ)]; rfl
  rw [h₀]
  by_cases h₁ : Fresh τ d i
  · rw [markLaw_eq_fst ρ y₀ h₁]
    have h₂ (s : Y) : freshWeight τ a i ((d,θ),s) = markWeight a ((d,θ),((d i).1,s)) := ite_eq_left h₁
    simp_rw [h₂]
    refine ne_top_of_le_ne_top (fun h₃ => hA i h₁ (mem_iUnion.mpr ⟨i,h i h₁.1,h₃⟩)) (lintegral_mono fun s => markWeight_le h₁.1 θ s)
  · have h₂ (s : Y) : freshWeight τ a i ((d,θ),s) = 1 := ite_eq_right h₁
    simp_rw [h₂]
    rw [markLaw_of_not ρ y₀ h₁,lintegral_one,measure_univ]
    exact ENNReal.one_ne_top

variable (ν : Measure (ℝ × Y)) [SFinite ν]

omit [MeasurableSpace Θ] in
theorem expNeg_eq_prod {d : Fin n → ℝ × Bool} (s : Fin n → Y) {g : ℝ × Y → ℝ≥0∞} (hg : Measurable g)
    : expNeg (∫⁻ z, g z ∂added τ d s) = ∏ i,
      (by classical exact if Fresh τ d i then expNeg (g ((d i).1,s i)) else 1) := by
  classical
  unfold added
  rw [lintegral_finsetSum_measure,expNeg_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [lintegral_dirac' _ hg]
  · rw [lintegral_zero_measure,expNeg_zero]

/-- The weights of the failures times the survival factors at the points, for given marks. -/
theorem weight_mul_expNeg_eq_prod (ha : ∀ i, Measurable (a i)) {C : Fin n → ℝ}
    {d : Fin n → ℝ × Bool} (h : Legal C d) (θ : Θ) (y : Fin m → ℝ × Y) (hy : (fun k => (y k).1) = τ)
      (s : Fin n → Y) :
    CensoredPicks.weight (hazards a C θ) y d s*(expNeg (∫⁻ z, riskSum a ((d,θ),z) ∂points y)*expNeg (∫⁻ z, riskSum a ((d,θ),z) ∂added τ d s)) = (∏ k, markWeight a ((d,θ),y k))*∏ i, freshWeight τ a i ((d,θ),s i) := by
  classical
  have hg : Measurable fun z => riskSum a ((d,θ),z) := (measurable_riskSum ha).comp measurable_prodMk_left
  rw [lintegral_points _ hg,expNeg_sum,expNeg_eq_prod τ s hg]
  unfold CensoredPicks.weight
  rw [hy,mul_mul_mul_comm,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  congr 1
  · refine Finset.prod_congr rfl fun k _ => ?_
    rw [hit_eq_hits h]
    rfl
  · refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h₁ : Fresh τ d i
    · simp only [freshWeight,h₁,ite_true]
      rw [hit_eq_hits h]
      rfl
    · simp only [freshWeight,h₁,ite_false,one_mul]

/-- The mean over the marks and the Poisson process, at a data point in the support of the reference measure. -/
theorem cell_eq [IsSFiniteKernel ρ] [∀ x, SigmaFinite (ρ x)] (ha : ∀ i, Measurable (a i)) {x : Θ → Fin m → Y} (hx : Measurable x) {C : Fin n → ℝ} {d : Fin n → ℝ × Bool} {θ : Θ} (hr : Regular C (badTimes ρ a C θ) τ d) (h : Legal C d)
    {F : ((Fin n → ℝ × Bool) × Θ × Measure (ℝ × Y)) → ℝ≥0∞} (hF : Measurable F) :
    cell ρ y₀ ν (hazards a C θ) (fun p => factors a C θ p*F (p.1,θ,p.2)) (fixedPoints τ x θ) d = evidence τ ρ y₀ ν a x (d,θ)*∫⁻ q, F (d,q) ∂draw τ ρ y₀ ν hx ha (d,θ) := by
  have hF' : Measurable fun q : Θ × Measure (ℝ × Y) => F (d,q) := hF.comp measurable_prodMk_left
  let H (s : Fin n → Y) : ℝ≥0∞ := ∫⁻ N, F (d,θ,points (fixedPoints τ x θ)+added τ d s+N) ∂tiltKernel ν (measurable_riskSum ha) (d,θ)
  have hH : Measurable H := by
    have h₁ : Measurable fun s : Fin n → Y => added τ d s := (measurable_added m n).comp (measurable_prodMk_left (x := (τ,d)))
    have h₂ : Measurable fun q : (Fin n → Y) × Measure (ℝ × Y) => F (d,θ,points (fixedPoints τ x θ)+added τ d q.1+q.2) := hF'.comp (measurable_const.prodMk ((measurable_const.add (h₁.comp measurable_fst)).add measurable_snd))
    exact h₂.lintegral_prod_right'
  have hg : Measurable fun z => riskSum a ((d,θ),z) := (measurable_riskSum ha).comp measurable_prodMk_left
  have h₁ (s : Fin n → Y) : CensoredPicks.weight (hazards a C θ) (fixedPoints τ x θ) d s*∫⁻ N, factors a C θ (d,points (fixedPoints τ x θ)+added τ d s+N)*F (d,θ,points (fixedPoints τ x θ)+added τ d s+N) ∂PoissonProcess.law ν =
      (∏ k, markWeight a ((d,θ),fixedPoints τ x θ k))*expNeg (exponent ν fun z => riskSum a ((d,θ),z))*((∏ i, freshWeight τ a i ((d,θ),s i))*H s) := by
    have m₁ : Measurable fun N : Measure (ℝ × Y) => F (d,θ,points (fixedPoints τ x θ)+added τ d s+N) := hF'.comp (measurable_const.prodMk (measurable_const.add measurable_id))
    have m₂ : Measurable fun N : Measure (ℝ × Y) => expNeg (∫⁻ z, riskSum a ((d,θ),z) ∂N)*F (d,θ,points (fixedPoints τ x θ)+added τ d s+N) := (measurable_expNeg.comp (Measure.measurable_lintegral hg)).mul m₁
    simp_rw [factors_eq_expNeg ha h (fun i => (hr i).1) θ,lintegral_add_measure,expNeg_add,
        mul_assoc]
    rw [lintegral_const_mul _ (m₂.const_mul _),lintegral_const_mul _ m₂,lintegral_tiltKernel (measurable_riskSum ha) (d,θ) m₁]
    have h₂ := weight_mul_expNeg_eq_prod τ ha h θ (fixedPoints τ x θ) rfl s
    calc _ = CensoredPicks.weight (hazards a C θ) (fixedPoints τ x θ) d s*(expNeg (∫⁻ z, riskSum a ((d,θ),z) ∂points (fixedPoints τ x θ))*expNeg (∫⁻ z, riskSum a ((d,θ),z) ∂added τ d s))*(expNeg (exponent ν fun z => riskSum a ((d,θ),z))*H s) := by simp only [mul_assoc]; rfl
      _ = _ := by rw [h₂]; ring
  have h₃ : cell ρ y₀ ν (hazards a C θ) (fun p => factors a C θ p*F (p.1,θ,p.2)) (fixedPoints τ x θ) d = ∫⁻ s, (∏ k, markWeight a ((d,θ),fixedPoints τ x θ k))*expNeg (exponent ν fun z => riskSum a ((d,θ),z))*((∏ i, freshWeight τ a i ((d,θ),s i))*H s) ∂(Measure.pi fun i => baseMark τ ρ y₀ Θ i (d,θ)) := by
    simp_rw [baseMark_eq]
    exact lintegral_congr h₁
  have m₃ : Measurable fun s : Fin n → Y => (∏ i, freshWeight τ a i ((d,θ),s i))*H s := (Finset.measurable_fun_prod _ fun i _ => ((measurable_freshWeight τ ha i).comp measurable_prodMk_left).comp (measurable_pi_apply i)).mul hH
  have h₄ :=
      weighted_pi_eq (fun i => baseMark τ ρ y₀ Θ i (d,θ))
        (fun i => normalized (baseMark τ ρ y₀ Θ i) (measurable_freshWeight τ ha i) y₀ (d,θ))
          (w := fun i s => freshWeight τ a i ((d,θ),s))
            (fun i => (measurable_freshWeight τ ha i).comp measurable_prodMk_left)
              (κ := fun i => markMass τ ρ y₀ a i (d,θ))
    (fun i f hf => lintegral_weight (measurable_freshWeight τ ha i) y₀ (markMass_ne_top τ ρ y₀ h (fun i => (hr i).2) i) hf) hH
  rw [h₃,lintegral_const_mul _ m₃,h₄,lintegral_draw τ ρ y₀ ν hx ha (d,θ) hF']
  simp only [evidence,mul_assoc]
  rfl

omit [MeasurableSpace Θ] in
theorem cell_illegal_eq_zero {C : Fin n → ℝ} {d : Fin n → ℝ × Bool} (h : ¬Legal C d) (θ : Θ)
    (y : Fin m → ℝ × Y) (F : ((Fin n → ℝ × Bool) × Θ × Measure (ℝ × Y)) → ℝ≥0∞) :
      cell ρ y₀ ν (hazards a C θ) (fun p => factors a C θ p*F (p.1,θ,p.2)) y d = 0 := by
  unfold cell
  simp_rw [factors_eq_zero h,zero_mul,lintegral_zero,mul_zero,lintegral_zero]

end NonparametricBayes.SurvivalFormula
