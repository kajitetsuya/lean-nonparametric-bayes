/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.JointPenalty

/-! # Perturbation control on a product event
GV (2017), Theorem 12.2, pp. 364–365, The exceptional event is chosen before the row, the test, and the centering.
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
    {G f : X → ℝ} {A : Set X} {n : ℕ}

def Valid (A : Set X) (G : X → ℝ) (z : Noise X n) :=
  (z.1.1 : Measure X) Aᶜ = 0 ∧ Integrable G (z.1.1 : Measure X) ∧
  z.2 ∈ Icc (0:ℝ) 1 ∧ 0 < ∑ j, z.1.2 j ∧ OnFace (fun _ => 1) (proportions z.1.2)

theorem valid_ae (h : IsDirichletProcess α D) (ha : MeasurableSet A) (h₀ : α Aᶜ = 0)
    (hi : Integrable G α) (i : Fin n) :
    ∀ᵐ z ∂posteriorSpace D (α.real univ) n, Valid A G z := by
  have hp : 0 < α.real univ := ENNReal.toReal_pos h.1 (measure_ne_top _ _)
  have hn := Nat.zero_lt_of_lt i.isLt
  have := isProbabilityMeasureBeta hp (by positivity : 0 < (n:ℝ))
  have h₁ := (h.ae_eval_zero_eq_zero ha.compl h₀).and (draw_integrable h hi)
  have he : ∀ᵐ z ∂D.prod (exponentials n),
      (z.1 : Measure X) Aᶜ = 0 ∧ Integrable G (z.1 : Measure X) :=
    Measure.quasiMeasurePreserving_fst.ae h₁
  have hw :=
      (measurePreserving_snd_fst h hn).quasiMeasurePreserving.ae (ae_sum_pos_and_onFace_one i)
  unfold posteriorSpace augment at hw ⊢
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he,
    Measure.quasiMeasurePreserving_snd.ae (betaMeasure_support (α.real univ) n),hw] with z hz hv hy
  exact ⟨hz.1,hz.2,hv,hy⟩

theorem weighted_good {x : Fin n → X} (hx : ∀ j, x j ∈ A)
    (ha : MeasurableSet A) (hg : Measurable G) (i : Fin n) {y : Fin n → ℝ}
    (hy : OnFace (fun _ => 1) (proportions y)) :
    (weighted x i y : Measure X) Aᶜ = 0 ∧ Integrable G (weighted x i y : Measure X) ∧
    atMeasure G (weighted x i y) = ∑ j, (y j/∑ k, y k)*G (x j) := by
  unfold atMeasure weighted
  simp only [Function.comp_apply,atomicDraw_coe x _ _ hy]
  refine ⟨?_,?_,integral_atomicMass x (fun j => (hy.2 j).1) hg.stronglyMeasurable⟩
  · rw [atomicMass,sum_apply]
    exact Finset.sum_eq_zero fun j _ => by
      rw [smul_apply,Measure.dirac_apply' _ ha.compl,
        indicator_of_notMem (notMem_compl_iff.mpr (hx j)),smul_zero]
  exact integrable_finsetSum_measure.mpr fun _ _ =>
    (integrable_dirac' hg.stronglyMeasurable (by finiteness)).smul_measure ENNReal.ofReal_ne_top

theorem restrict_integral_eq (q : ProbabilityMeasure X) (hf : (q : Measure X) Aᶜ = 0) (f : X → ℝ) :
    atMeasure (A.indicator f) q = atMeasure f q :=
  integral_congr_ae ((ae_iff.mpr hf : ∀ᵐ x ∂(q : Measure X), x ∈ A).mono
    fun _ hx => indicator_of_mem hx _)

theorem measure_convexDraw_compl_eq_zero {p q : ProbabilityMeasure X}
    (h₁ : (p : Measure X) Aᶜ = 0) (h₂ : (q : Measure X) Aᶜ = 0)
    {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    (convexDraw ((p,q),v) : Measure X) Aᶜ = 0 := by
  rw [convexDraw_coe _ _ hv,add_apply,smul_apply,smul_apply,h₁,h₂,
    smul_zero,smul_zero,zero_add]

end NonparametricBayes.OuterTest
