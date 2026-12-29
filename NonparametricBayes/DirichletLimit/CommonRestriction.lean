/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.ConditionalTransfer
public import NonparametricBayes.Dirichlet.ProcessBeta

/-! # Changing an entire class on a single null set
GV (2017), Theorem 12.2, pp. 364–365, Conditional outer tests are unchanged on rows supported by the good set.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.OuterTest

open BridgeLimit

attribute [local instance] isProbabilityMeasure_exponentials

variable {X I : Type*} [MeasurableSpace X] {α : Measure X} [IsFiniteMeasure α]
    {D Q : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D] [IsProbabilityMeasure Q]
    {n : ℕ} {x : Fin n → X} {f g : I → X → ℝ} {A : Set X}

omit [MeasurableSpace X] in
theorem empirical_same_eq (hx : ∀ i, x i ∈ A) (he : ∀ z ∈ A, ∀ j, f j z = g j z)
    (j : I) : empirical (f j) x = empirical (g j) x := by
  unfold empirical
  exact congrArg _ (Finset.sum_congr rfl fun i _ => he _ (hx i) j)

theorem controls_same (hx : ∀ i, x i ∈ A) (he : ∀ z ∈ A, ∀ j, f j z = g j z)
    (hf : ∀ j, Measurable (f j)) (hg : ∀ j, Measurable (g j))
    {target : ((I → ℝ) → ℝ) → ℝ} {r : ℝ} (hc : Controls x f target r) :
    Controls x g target r := by
  intro i φ hφ
  have hu : (fun u => φ (bootstrap x i f u)) =ᵐ[exponentials n]
      fun u => φ (bootstrap x i g u) := by
    filter_upwards [ae_simultaneous_pos x i] with u h
    apply congrArg φ
    funext j
    rw [bootstrap,bootstrap,fluctuation,fluctuation,empirical_same_eq hx he,
      h.2 _ (hf j),h.2 _ (hg j)]
    exact congrArg (fun y => √(n:ℝ)*(y-empirical (g j) x))
      (Finset.sum_congr rfl fun k _ => congrArg _ (he _ (hx k) j))
  rw [← integral_congr_ae hu]
  exact ⟨(hc i φ hφ).1.congr hu,(hc i φ hφ).2⟩

theorem ae_atMeasure_eq_atMeasure (ha : MeasurableSet A) (h₀ : α Aᶜ = 0)
    (hx : ∀ i, x i ∈ A) (he : ∀ z ∈ A, ∀ j, f j z = g j z)
    (hq : IsDirichletProcess (α+∑ j, Measure.dirac (x j)) Q) :
    ∀ᵐ p ∂Q, ∀ j, atMeasure (f j) p = atMeasure (g j) p := by
  have hn : (α+∑ j, Measure.dirac (x j)) Aᶜ = 0 := by
    rw [add_apply,h₀,zero_add,sum_apply]
    exact Finset.sum_eq_zero fun i _ => by
      rw [Measure.dirac_apply' _ ha.compl,indicator_of_notMem (notMem_compl_iff.mpr (hx i))]
  filter_upwards [hq.ae_eval_zero_eq_zero ha.compl hn] with p hp
  intro j
  exact integral_congr_ae ((ae_iff.mpr hp : ∀ᵐ z ∂(p : Measure X), z ∈ A).mono
    fun z hz => he z hz j)

theorem brackets_same (h : IsDirichletProcess α D) (ha : MeasurableSet A) (h₀ : α Aᶜ = 0)
    (hx : ∀ i, x i ∈ A) (he : ∀ z ∈ A, ∀ j, f j z = g j z)
    (hq : IsDirichletProcess (α+∑ j, Measure.dirac (x j)) Q)
    {target : ((I → ℝ) → ℝ) → ℝ} {r : ℝ}
    (hb : Brackets α D x g Q target r) : Brackets α D x f Q target r := by
  intro i φ hφ b
  have hp := ae_atMeasure_eq_atMeasure ha h₀ hx he hq
  have hc (j) : center Q (f j) = center Q (g j) :=
    integral_congr_ae (hp.mono fun _ h => h j)
  obtain ⟨l,u,hl,hu,hw,hl',hu'⟩ := hb i φ hφ b
  refine ⟨l,u,hl,hu,?_,hl',hu'⟩
  filter_upwards [hw,(measurePreserving_realizes h i hq).quasiMeasurePreserving.ae hp] with z hz h'
  have heq : posterior x i f Q b z = posterior x i g Q b z := by
    funext j
    rw [BridgeLimit.posterior,BridgeLimit.posterior,fluctuation,fluctuation,h' j,shifted,shifted,hc,
      empirical_same_eq hx he]
  rw [heq]
  exact hz

end NonparametricBayes.OuterTest
