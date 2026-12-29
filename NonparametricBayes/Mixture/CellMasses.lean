/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.StickMixture
public import NonparametricBayes.Mixture.DirichletBox

/-! # The masses of disjoint balls under a Dirichlet process
Used for Ascolani (2026), arXiv:2606.29109v1, Proposition 1 of the supplement. The masses of disjoint balls and of their common complement have a Dirichlet law. So the prior probability that these masses are within `t` of the masses of `K+1` given atoms is at most of the order `t^(a+K)`, where `a` is the prior mass parameter of the complement.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes.CellMasses
open StickMixture

section Law
variable {E : Type*} [MeasurableSpace E] {m : ℝ≥0} (hm : 0 < m) (G : Measure E) [IsProbabilityMeasure G]

include hm in
/-- The mixing measure from independent sticks is a Dirichlet process. -/
theorem map_partitionVector_eq_dirichletLaw {I : Type} [Fintype I] [MeasurableSpace I]
    [MeasurableSingletonClass I] {f : E → I} (hf : Measurable f) :
    (sticks m G).map (fun z => partitionVector f (mixing z)) = dirichletLaw (partitionShape f ((m : ℝ≥0∞) • G)) := by
  have h₀ : ((m : ℝ≥0∞) • G) univ = m := by rw [smul_apply,measure_univ,smul_eq_mul,mul_one]
  have hm' : (m : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hm.ne'
  have : IsFiniteMeasure ((m : ℝ≥0∞) • G) := ⟨by rw [h₀]; exact ENNReal.coe_lt_top⟩
  have h₁ := isDirichletProcess_gammaStickLaw (α := (m : ℝ≥0∞) • G) (H := G) (by rw [h₀]; exact hm') (by rw [h₀,smul_smul,ENNReal.inv_mul_cancel hm' ENNReal.coe_ne_top,one_smul])
  have h₂ : gammaStickLaw G (((m : ℝ≥0∞) • G) univ).toNNReal = (sticks m G).map mixing := by
    have h₃ := (parameters hm).law_zero_discount G rfl
    rw [StickParameters.law,stream_eq] at h₃
    rw [h₀,ENNReal.toNNReal_coe]
    have h₄ : (parameters hm).concentration.toNNReal = m := Real.toNNReal_coe
    rw [h₄] at h₃
    exact h₃.symm
  have h₃ := h₁.2 I f hf
  rw [h₂,Measure.map_map (measurable_partitionVector hf) measurable_mixing] at h₃
  exact h₃
end Law

variable {E : Type*} [NormedAddCommGroup E] {K : ℕ} (a : Fin (K+1) → E) (δ : ℝ)

open Classical in
/-- The ball that contains a point, if there is one. -/
def cell (θ : E) : Option (Fin (K+1)) := if h : ∃ k, θ ∈ Metric.ball (a k) δ then some h.choose else none

/-- The complement of the balls. -/
def outside : Set E := {θ | ∀ k, δ ≤ ‖θ-a k‖}

theorem mem_outside_iff_notMem_ball {θ : E} : θ ∈ outside a δ ↔ ∀ k,
    θ ∉ Metric.ball (a k) δ := by simp only [outside,mem_ofPred_eq,mem_ball_iff_norm,not_lt]

theorem cell_none : cell a δ ⁻¹' {none} = outside a δ := by
  ext θ
  rw [mem_outside_iff_notMem_ball,mem_preimage,mem_singleton_iff,cell]
  split_ifs with h
  · exact iff_of_false (by simp) (by push Not; exact h)
  · exact iff_of_true rfl (by push Not at h; exact h)

variable {a δ}

theorem cell_some (hd : ∀ j k, j ≠ k → Disjoint (Metric.ball (a j) δ) (Metric.ball (a k) δ)) (k : Fin (K+1)) : cell a δ ⁻¹' {some k} = Metric.ball (a k) δ := by
  ext θ
  rw [mem_preimage,mem_singleton_iff,cell]
  split_ifs with h
  · rw [Option.some_inj]
    constructor
    · exact fun h₁ => h₁ ▸ h.choose_spec
    · intro h₁
      by_contra h₂
      exact Set.disjoint_left.mp (hd _ _ h₂) h.choose_spec h₁
  · exact iff_of_false (by simp) fun h₁ => h ⟨k,h₁⟩

variable [MeasurableSpace E] [BorelSpace E]

variable (a δ) in
theorem measurableSet_outside : MeasurableSet (outside a δ) := by
  have h : outside a δ = ⋂ k, (Metric.ball (a k) δ)ᶜ := by
    ext θ
    rw [mem_outside_iff_notMem_ball,mem_iInter]
    rfl
  rw [h]
  exact MeasurableSet.iInter fun k => Metric.isOpen_ball.measurableSet.compl

theorem measurable_cell (hd : ∀ j k, j ≠ k → Disjoint (Metric.ball (a j) δ) (Metric.ball (a k) δ)) : Measurable[inferInstance,⊤] (cell a δ) := by
  let _ : MeasurableSpace (Option (Fin (K+1))) := ⊤
  refine measurable_to_countable' fun i => ?_
  cases i with
  | none => rw [cell_none]; exact measurableSet_outside a δ
  | some k => rw [cell_some hd]; exact Metric.isOpen_ball.measurableSet

/-- The probability measures with masses of the balls near given numbers. -/
def Box (a : Fin (K+1) → E) (δ : ℝ) (w : Fin (K+1) → ℝ) (t : ℝ) : Set (ProbabilityMeasure E) :=
  {P | (P : Measure E).real (outside a δ) ≤ t ∧ ∀ k, abs ((P : Measure E).real (Metric.ball (a k) δ)-w k) ≤ t}

omit [NormedAddCommGroup E] [BorelSpace E] in
theorem measurable_mass {s : Set E} (hs : MeasurableSet s) : Measurable fun P : ProbabilityMeasure E => (P : Measure E).real s := ((Measure.measurable_coe hs).comp measurable_subtypeVal).ennreal_toReal

theorem measurableSet_box (a : Fin (K+1) → E) (δ : ℝ) (w : Fin (K+1) → ℝ) (t : ℝ) : MeasurableSet (Box a δ w t) := by
  have h₁ : MeasurableSet {P : ProbabilityMeasure E | (P : Measure E).real (outside a δ) ≤ t} := measurableSet_le (measurable_mass (measurableSet_outside a δ)) measurable_const
  have h₂ (k : Fin (K+1)) : MeasurableSet {P : ProbabilityMeasure E | abs ((P : Measure E).real (Metric.ball (a k) δ)-w k) ≤ t} :=
    measurableSet_le (continuous_abs.measurable.comp ((measurable_mass Metric.isOpen_ball.measurableSet).sub_const _)) measurable_const
  have h₃ : Box a δ w t = {P : ProbabilityMeasure E | (P : Measure E).real (outside a δ) ≤ t} ∩ ⋂ k, {P : ProbabilityMeasure E | abs ((P : Measure E).real (Metric.ball (a k) δ)-w k) ≤ t} := by
    ext P
    simp only [Box,mem_ofPred_eq,mem_inter_iff,mem_iInter]
  rw [h₃]
  exact h₁.inter (MeasurableSet.iInter h₂)

/-- **The prior probability of given masses of the balls.** -/
theorem exists_box_prior {m : ℝ≥0} (hm : 0 < m) (G : Measure E) [IsProbabilityMeasure G]
    (hd : ∀ j k, j ≠ k → Disjoint (Metric.ball (a j) δ) (Metric.ball (a k) δ))
      (hG : ∀ k, G (Metric.ball (a k) δ) ≠ 0)
    {w : Fin (K+1) → ℝ} (hw : ∀ k, 0 < w k) (h₁ : ∑ k, w k = 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioc 0 t₀, sticks m G {z | mixing z ∈ Box a δ w t} ≤ ENNReal.ofReal (C*t^((m : ℝ)*G.real (outside a δ)+K)) := by
  let _ : MeasurableSpace (Option (Fin (K+1))) := ⊤
  have : MeasurableSingletonClass (Option (Fin (K+1))) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hf : Measurable (cell a δ) := measurable_cell hd
  have hs (i : Option (Fin (K+1))) : (partitionShape (cell a δ) ((m : ℝ≥0∞) • G) i : ℝ) = m*G.real (cell a δ ⁻¹' {i}) := by
    rw [partitionShape,smul_apply,smul_eq_mul,ENNReal.toNNReal_mul,ENNReal.toNNReal_coe,NNReal.coe_mul]
    rfl
  obtain ⟨C,hC,t₀,ht₀,h₂⟩ := DirichletBox.box_le (partitionShape (cell a δ) ((m : ℝ≥0∞) • G)) (fun k => by
    rw [← NNReal.coe_pos,hs,cell_some hd]
    exact mul_pos (NNReal.coe_pos.mpr hm) (ENNReal.toReal_pos (hG k) (measure_ne_top _ _))) hw h₁
  refine ⟨C,hC,t₀,ht₀,fun t ht => ?_⟩
  have h₃ := h₂ t ht
  rw [hs,cell_none,← map_partitionVector_eq_dirichletLaw hm G hf] at h₃
  refine le_trans (le_of_eq ?_) h₃
  have h₄ : MeasurableSet {p : Option (Fin (K+1)) → ℝ | p none ≤ t ∧ ∀ k, abs (p (some k)-w k) ≤ t} := by
    have h₅ : {p : Option (Fin (K+1)) → ℝ | p none ≤ t ∧ ∀ k, abs (p (some k)-w k) ≤ t} = {p | p none ≤ t} ∩ ⋂ k, {p | abs (p (some k)-w k) ≤ t} := by
      ext p
      simp only [mem_ofPred_eq,mem_inter_iff,mem_iInter]
    rw [h₅]
    exact (measurableSet_le (measurable_pi_apply _) measurable_const).inter (MeasurableSet.iInter fun k => measurableSet_le (continuous_abs.measurable.comp ((measurable_pi_apply _).sub_const _)) measurable_const)
  have h₅ : Measurable fun z : ℕ → ℝ × E => partitionVector (cell a δ) (mixing z) := (measurable_partitionVector hf).comp measurable_mixing
  rw [Measure.map_apply h₅ h₄]
  congr 1
  ext z
  simp only [Box,mem_ofPred_eq,mem_preimage,partitionVector,cell_none,cell_some hd]

end NonparametricBayes.CellMasses
end
