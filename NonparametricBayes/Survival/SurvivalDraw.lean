/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.SurvivalWeights
public import NonparametricBayes.Survival.PoissonKernels

/-! # The posterior draw for censored data
GV (2017), Theorem 13.15, p. 409, and Theorem 13.32, p. 424. The draw consists of the fixed points, of independent marks at the fresh failure times, and of a Poisson process with a tilted intensity. Observation i has the jump sizes a_i(θ,x,y), so that the parameter θ can contain regression coefficients and the marks at fixed times. All laws are kernels in the data and in θ.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes.SurvivalDraw
open FinitePoisson HazardSums WeightedKernels CensoredData CensoredPicks SurvivalWeights PoissonTilt PoissonKernels

variable {Θ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Y] {n m : ℕ} {a : Fin n → Θ × (ℝ × Y) → ℝ≥0∞}

/-- The data and the parameter. -/
abbrev Input (Θ : Type*) (n : ℕ) := (Fin n → ℝ × Bool) × Θ

/-- The sum of the jump sizes over the observations at risk. -/
def riskSum (a : Fin n → Θ × (ℝ × Y) → ℝ≥0∞) (q : Input Θ n × (ℝ × Y)) : ℝ≥0∞ := ∑ i, riskSize (fun z => a i (q.1.2,z)) (q.1.1 i) q.2

theorem measurable_riskSum (ha : ∀ i, Measurable (a i)) : Measurable (riskSum a) := by
  classical
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  have h₁ : Measurable fun q : Input Θ n × (ℝ × Y) => (q.1.1 i,q.2.1) := ((measurable_pi_apply i).comp measurable_fst.fst).prodMk measurable_snd.fst
  exact Measurable.ite (h₁ measurableSet_atRisk) ((ha i).comp (measurable_fst.snd.prodMk measurable_snd)) measurable_const

/-- The product of the failure probabilities at a point. -/
def hits (a : Fin n → Θ × (ℝ × Y) → ℝ≥0∞) (q : Input Θ n × (ℝ × Y)) : ℝ≥0∞ := hit (fun i => chance fun z => a i (q.1.2,z)) q.1.1 q.2

theorem measurable_hits (ha : ∀ i, Measurable (a i)) : Measurable (hits a) := by
  classical
  unfold hits hit
  refine Finset.measurable_fun_prod _ fun i _ => ?_
  have h₁ : Measurable fun q : Input Θ n × (ℝ × Y) => q.1.1 i := (measurable_pi_apply i).comp measurable_fst.fst
  refine Measurable.ite ((h₁.snd (measurableSet_singleton true)).inter (measurableSet_eq_fun h₁.fst measurable_snd.fst)) ?_ measurable_const
  exact measurable_const.sub (measurable_expNeg.comp ((ha i).comp (measurable_fst.snd.prodMk measurable_snd)))

/-- The likelihood of the mark at a point. -/
def markWeight (a : Fin n → Θ × (ℝ × Y) → ℝ≥0∞) (q : Input Θ n × (ℝ × Y)) : ℝ≥0∞ := hits a q*expNeg (riskSum a q)

theorem measurable_markWeight (ha : ∀ i, Measurable (a i)) : Measurable (markWeight a) := (measurable_hits ha).mul (measurable_expNeg.comp (measurable_riskSum ha))

section Fresh
variable {J : Type*} [Countable J] (τ : J → ℝ)

open Classical in
/-- The likelihood of the mark at observation i, which is one if the observation is not a fresh failure. -/
def freshWeight (a : Fin n → Θ × (ℝ × Y) → ℝ≥0∞) (i : Fin n) (q : Input Θ n × Y) : ℝ≥0∞ := if Fresh τ q.1.1 i then markWeight a (q.1,((q.1.1 i).1,q.2)) else 1

/-- The data for which observation i is a fresh failure. -/
theorem measurableSet_freshData (i : Fin n) : MeasurableSet {d : Fin n → ℝ × Bool | Fresh τ d i} := by
  have m (j : Fin n) : Measurable fun d : Fin n → ℝ × Bool => d j := measurable_pi_apply j
  have h₁ : MeasurableSet {d : Fin n → ℝ × Bool | (d i).2 = true} := (m i).snd (measurableSet_singleton true)
  have h₂ : MeasurableSet {d : Fin n → ℝ × Bool | ∀ k, τ k ≠ (d i).1} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun k => (measurableSet_eq_fun measurable_const (m i).fst).compl
  have h₃ : MeasurableSet {d : Fin n → ℝ × Bool | ∀ j < i, ¬((d j).2 = true ∧ (d j).1 = (d i).1)} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (((m j).snd (measurableSet_singleton true)).inter (measurableSet_eq_fun (m j).fst (m i).fst)).compl
  exact h₁.inter (h₂.inter h₃)

theorem measurableSet_freshInput (i : Fin n) : MeasurableSet {p : Input Θ n | Fresh τ p.1 i} := measurable_fst (measurableSet_freshData τ i)

theorem measurable_freshWeight (ha : ∀ i, Measurable (a i)) (i : Fin n) : Measurable (freshWeight τ a i) := by
  classical
  refine Measurable.ite (measurable_fst (measurableSet_freshInput τ i)) ((measurable_markWeight ha).comp ?_) measurable_const
  exact measurable_fst.prodMk (((measurable_pi_apply i).comp measurable_fst.fst).fst.prodMk measurable_snd)

/-- The random measure that is added at the fresh failure times. -/
theorem measurable_addedMarks : Measurable fun p : (Fin n → ℝ × Bool) × (Fin n → Y) => added τ p.1 p.2 := by
  classical
  unfold added
  refine Finset.measurable_fun_sum _ fun i _ => Measurable.ite (measurable_fst (measurableSet_freshData τ i)) (Measure.measurable_dirac.comp ?_) measurable_const
  exact ((measurable_pi_apply i).comp measurable_fst).fst.prodMk ((measurable_pi_apply i).comp measurable_snd)

variable (ρ : Kernel ℝ Y) (y₀ : Y)

/-- The base law of the mark at observation i, which is trivial if the observation is not a fresh failure. -/
def baseMark (Θ : Type*) [MeasurableSpace Θ] (i : Fin n) : Kernel (Input Θ n) Y := by
  classical exact Kernel.piecewise (s := {p : Input Θ n | Fresh τ p.1 i}) (measurableSet_freshInput τ i) (ρ.comap (fun p => (p.1 i).1) ((measurable_pi_apply i).comp measurable_fst).fst) (Kernel.const _ (Measure.dirac y₀))

theorem baseMark_eq_fst {i : Fin n} {p : Input Θ n} (h : Fresh τ p.1 i) : baseMark τ ρ y₀ Θ i p =
    ρ (p.1 i).1 := by
  classical
  rw [baseMark,Kernel.piecewise_apply]
  exact ite_eq_left (c := Fresh τ p.1 i) h

theorem baseMark_of_not {i : Fin n} {p : Input Θ n} (h : ¬Fresh τ p.1 i) : baseMark τ ρ y₀ Θ i p = Measure.dirac y₀ := by
  classical
  rw [baseMark,Kernel.piecewise_apply]
  exact ite_eq_right (c := Fresh τ p.1 i) h

instance [IsSFiniteKernel ρ] (i : Fin n) : IsSFiniteKernel (baseMark τ ρ y₀ Θ i) := by unfold baseMark; infer_instance

instance [∀ x, SigmaFinite (ρ x)] (i : Fin n) (p : Input Θ n) : SigmaFinite (baseMark τ ρ y₀ Θ i p) := by
  by_cases h : Fresh τ p.1 i
  · rw [baseMark_eq_fst τ ρ y₀ h]
    infer_instance
  · rw [baseMark_of_not τ ρ y₀ h]
    infer_instance

/-- The normalizing constant of the law of the mark at observation i. -/
def markMass (a : Fin n → Θ × (ℝ × Y) → ℝ≥0∞) (i : Fin n) (p : Input Θ n) : ℝ≥0∞ := mass (baseMark τ ρ y₀ Θ i) (freshWeight τ a i) p

/-- The laws of the marks at the fresh failure times. They are independent, with densities proportional to the likelihood. -/
def markDraw [IsSFiniteKernel ρ] (ha : ∀ i, Measurable (a i)) : Kernel (Input Θ n) (Fin n → Y) := finiteExperiment fun i => normalized (baseMark τ ρ y₀ Θ i) (measurable_freshWeight τ ha i) y₀

instance [IsSFiniteKernel ρ] (ha : ∀ i, Measurable (a i)) : IsMarkovKernel (markDraw τ ρ y₀ ha) := by unfold markDraw; infer_instance

/-- The laws depend on the fixed times only through the fresh failures. -/
theorem fresh_congr {J' : Type*} [Countable J'] {τ' : J' → ℝ} {p : Input Θ n} (h : ∀ i, Fresh τ p.1 i ↔ Fresh τ' p.1 i) (i : Fin n) : baseMark τ ρ y₀ Θ i p = baseMark τ' ρ y₀ Θ i p ∧ (fun s => freshWeight τ a i (p,s)) = fun s => freshWeight τ' a i (p,s) := by
  classical
  constructor
  · by_cases h₁ : Fresh τ p.1 i
    · rw [baseMark_eq_fst τ ρ y₀ h₁,baseMark_eq_fst τ' ρ y₀ ((h i).mp h₁)]
    · rw [baseMark_of_not τ ρ y₀ h₁,baseMark_of_not τ' ρ y₀ (fun h₂ => h₁ ((h i).mpr h₂))]
  · funext s
    simp only [freshWeight,h i]

theorem markMass_congr {J' : Type*} [Countable J'] {τ' : J' → ℝ} {p : Input Θ n} (h : ∀ i, Fresh τ p.1 i ↔ Fresh τ' p.1 i) (i : Fin n) : markMass τ ρ y₀ a i p = markMass τ' ρ y₀ a i p := by
  obtain ⟨h₁,h₂⟩ := fresh_congr (a := a) τ ρ y₀ h i
  change ∫⁻ s, freshWeight τ a i (p,s) ∂baseMark τ ρ y₀ Θ i p = ∫⁻ s, freshWeight τ' a i (p,s) ∂baseMark τ' ρ y₀ Θ i p
  rw [h₁]
  exact lintegral_congr fun s => congrFun h₂ s

theorem normalized_congr {T : Type*} [MeasurableSpace T] {κ κ' : Kernel T Y} [IsSFiniteKernel κ] [IsSFiniteKernel κ'] {g g' : T × Y → ℝ≥0∞} (hg : Measurable g) (hg' : Measurable g') {p : T} (h₁ : κ p = κ' p) (h₂ : (fun s => g (p,s)) = fun s => g' (p,s)) : normalized κ hg y₀ p = normalized κ' hg' y₀ p := by
  classical
  have h₃ : mass κ g p = mass κ' g' p := by
    change ∫⁻ s, g (p,s) ∂κ p = ∫⁻ s, g' (p,s) ∂κ' p
    rw [h₁]
    exact lintegral_congr fun s => congrFun h₂ s
  change (if mass κ g p ≠ 0 ∧ mass κ g p ≠ ⊤ then (mass κ g p)⁻¹ • (κ p).withDensity (fun s => g (p,s)) else Measure.dirac y₀) = if mass κ' g' p ≠ 0 ∧ mass κ' g' p ≠ ⊤ then (mass κ' g' p)⁻¹ • (κ' p).withDensity (fun s => g' (p,s)) else Measure.dirac y₀
  rw [h₃,h₁,h₂]

theorem markDraw_congr [IsSFiniteKernel ρ] (ha : ∀ i, Measurable (a i)) {J' : Type*} [Countable J'] {τ' : J' → ℝ} {p : Input Θ n} (h : ∀ i, Fresh τ p.1 i ↔ Fresh τ' p.1 i) : markDraw τ ρ y₀ ha p = markDraw τ' ρ y₀ ha p := by
  have h₁ (i : Fin n) := fresh_congr (a := a) τ ρ y₀ h i
  change (Measure.pi fun i => normalized (baseMark τ ρ y₀ Θ i) (measurable_freshWeight τ ha i) y₀ p) = Measure.pi fun i => normalized (baseMark τ' ρ y₀ Θ i) (measurable_freshWeight τ' ha i) y₀ p
  congr 1
  funext i
  exact normalized_congr y₀ _ _ (h₁ i).1 (h₁ i).2

end Fresh

variable (τ : Fin m → ℝ) (ρ : Kernel ℝ Y) (y₀ : Y)

/-- The base law agrees with the law of the mark for a finite family of known times. -/
theorem baseMark_eq (i : Fin n) (p : Input Θ n) : baseMark τ ρ y₀ Θ i p = markLaw ρ y₀ i (τ,p.1) := by
  by_cases h : Fresh τ p.1 i
  · rw [baseMark_eq_fst τ ρ y₀ h,markLaw_eq_fst ρ y₀ h]
  · rw [baseMark_of_not τ ρ y₀ h,markLaw_of_not ρ y₀ h]

variable (ν : Measure (ℝ × Y)) [SFinite ν]

/-- The fixed points with their marks. -/
def fixedPoints (x : Θ → Fin m → Y) (θ : Θ) (k : Fin m) : ℝ × Y := (τ k,x θ k)

theorem measurable_fixedPoints {x : Θ → Fin m → Y} (hx : Measurable x) : Measurable (fixedPoints τ x) := Measurable.of_eval fun k => measurable_const.prodMk ((measurable_pi_apply k).comp hx)

/-- The parameter and the random measure, from the marks and the Poisson process. -/
def assemble (x : Θ → Fin m → Y) (q : Input Θ n × (Fin n → Y) × Measure (ℝ × Y)) : Θ × Measure (ℝ × Y) := (q.1.2,points (fixedPoints τ x q.1.2)+added τ q.1.1 q.2.1+q.2.2)

theorem measurable_assemble {x : Θ → Fin m → Y} (hx : Measurable x) : Measurable (assemble (n := n) τ x) := by
  have h₁ : Measurable fun q : Input Θ n × (Fin n → Y) × Measure (ℝ × Y) => added τ q.1.1 q.2.1 := (measurable_addedMarks τ).comp (measurable_fst.fst.prodMk measurable_snd.fst)
  exact measurable_fst.snd.prodMk ((((measurable_points m).comp ((measurable_fixedPoints τ hx).comp measurable_fst.snd)).add h₁).add measurable_snd.snd)

/-- The posterior law of the parameter and the random measure, given the data and the parameter. -/
def draw [IsSFiniteKernel ρ] {x : Θ → Fin m → Y} (_hx : Measurable x) (ha : ∀ i, Measurable (a i)) : Kernel (Input Θ n) (Θ × Measure (ℝ × Y)) :=
  (Kernel.id ×ₖ (markDraw τ ρ y₀ ha ×ₖ tiltKernel ν (measurable_riskSum ha))).map (assemble τ x)

instance [IsSFiniteKernel ρ] {x : Θ → Fin m → Y} (hx : Measurable x) (ha : ∀ i, Measurable (a i)) : IsMarkovKernel (draw τ ρ y₀ ν hx ha) := by
  unfold draw
  exact Kernel.IsMarkovKernel.map _ (measurable_assemble τ hx)

theorem lintegral_draw [IsSFiniteKernel ρ] {x : Θ → Fin m → Y} (hx : Measurable x) (ha : ∀ i, Measurable (a i)) (p : Input Θ n) {f : Θ × Measure (ℝ × Y) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f q ∂draw τ ρ y₀ ν hx ha p = ∫⁻ s, ∫⁻ N, f (p.2,points (fixedPoints τ x p.2)+added τ p.1 s+N) ∂tiltKernel ν (measurable_riskSum ha) p ∂markDraw τ ρ y₀ ha p := by
  have h₁ : Measurable fun q : Input Θ n × (Fin n → Y) × Measure (ℝ × Y) => f (assemble τ x q) := hf.comp (measurable_assemble τ hx)
  have h₂ : Measurable fun q : (Fin n → Y) × Measure (ℝ × Y) => f (assemble τ x (p,q)) := h₁.comp measurable_prodMk_left
  rw [draw,Kernel.lintegral_map _ (measurable_assemble τ hx) _ hf,Kernel.prod_apply,Kernel.id_apply,lintegral_prod _ h₁.aemeasurable,lintegral_dirac' _ h₁.lintegral_prod_right',Kernel.prod_apply,lintegral_prod _ h₂.aemeasurable]
  rfl

/-- The likelihood of the parameter, up to a factor that depends only on the data. -/
def evidence (a : Fin n → Θ × (ℝ × Y) → ℝ≥0∞) (x : Θ → Fin m → Y) (p : Input Θ n) : ℝ≥0∞ :=
  (∏ k, markWeight a (p,fixedPoints τ x p.2 k))*(expNeg (exponent ν fun z => riskSum a (p,z))*∏ i, markMass τ ρ y₀ a i p)

theorem measurable_evidence [IsSFiniteKernel ρ] {x : Θ → Fin m → Y} (hx : Measurable x) (ha : ∀ i, Measurable (a i)) : Measurable (evidence τ ρ y₀ ν a x) := by
  refine Measurable.mul (Finset.measurable_fun_prod _ fun k _ => ?_) ((measurable_expNeg.comp (measurable_exponent ν (measurable_riskSum ha))).mul (Finset.measurable_fun_prod _ fun i _ => measurable_mass _ (measurable_freshWeight τ ha i)))
  exact (measurable_markWeight ha).comp (measurable_id.prodMk ((measurable_pi_apply k).comp ((measurable_fixedPoints τ hx).comp measurable_snd)))

end NonparametricBayes.SurvivalDraw
