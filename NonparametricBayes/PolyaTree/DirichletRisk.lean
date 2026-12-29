/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.NodeEnvelope
public import NonparametricBayes.PolyaTree.TreeMoments

/-! # Exact coordinate moments and a Dirichlet squared-error bound
GV (2017), (3.21) on p. 49 and Theorem 7.16, p. 175.
A coordinate with zero prior mass is included, provided the
total parameter is positive.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes

variable {I : Type*} [Fintype I]

theorem ae_dirichlet_coordinate_mem_Icc {a : I → ℝ≥0} (ha : ∃ i, 0 < a i) (i : I) :
    ∀ᵐ x ∂dirichletLaw a, x i ∈ Icc (0:ℝ) 1 := by
  filter_upwards [dirichletLaw_onFace ha] with x hx
  exact ⟨(hx.2 i).1,(Finset.single_le_sum (f := x) (fun j _ => (hx.2 j).1)
    (Finset.mem_univ i)).trans_eq hx.1⟩

theorem dirichlet_coordinate_moments {a : I → ℝ≥0} (ha : ∃ i, 0 < a i) (i : I) :
    let S := ((∑ j, a j : ℝ≥0) : ℝ)
    (∫ x, x i ∂dirichletLaw a) = (a i:ℝ)/S ∧
    (∫ x, (x i)^2 ∂dirichletLaw a) = ((a i:ℝ)+1)*a i / (S*(S+1)) := by
  classical
  let _ : MeasurableSpace I := ⊤
  let _ : MeasurableSingletonClass I := ⟨fun _ => trivial⟩
  let _ : Nonempty I := ⟨i⟩
  intro S
  have hn : ∀ᵐ x ∂dirichletLaw a, 0 ≤ x i :=
      (ae_dirichlet_coordinate_mem_Icc ha i).mono fun _ hx => hx.1
  have hi : AEStronglyMeasurable (fun x => x i) (dirichletLaw a) := (measurable_pi_apply i).aestronglyMeasurable
  have h1 := (nodeChoice_moment_eq ha i 1).symm.trans (lintegral_dirichletLaw_eq_splitMean ha i)
  have h2 := (nodeChoice_moment_eq ha i 2).symm.trans (lintegral_dirichletLaw_eq_splitSecond ha i)
  constructor
  · rw [integral_eq_lintegral_of_nonneg_ae hn hi]
    simp only [pow_one] at h1
    rw [h1,splitMean,ENNReal.toReal_div,ENNReal.coe_toReal,ENNReal.coe_toReal]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
    (show AEStronglyMeasurable (fun x => (x i)^2) (dirichletLaw a) from hi.pow 2)]
  have he : (∫⁻ x, ENNReal.ofReal ((x i)^2) ∂dirichletLaw a) = splitSecond a i := by
    refine (lintegral_congr_ae ?_).trans h2
    filter_upwards [hn] with x hx using ENNReal.ofReal_pow hx 2
  rw [he,splitSecond,ENNReal.toReal_div,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.one_ne_top,
    ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one,ENNReal.coe_toReal,S]

theorem dirichlet_coordinate_risk_le {a : I → ℝ≥0} (ha : ∃ i, 0 < a i) (i : I) (t : ℝ) :
    let S := ((∑ j, a j : ℝ≥0) : ℝ)
    splitRisk (dirichletLaw a) t (fun x => x i) ≤ (t-(a i:ℝ)/S)^2 + 1/S := by
  intro S
  have hS : 0 < S := by
    have hp := Finset.sum_pos' (s := Finset.univ) (f := a)
      (fun _ _ => zero_le) (by obtain ⟨j,hj⟩ := ha;exact ⟨j,Finset.mem_univ _,hj⟩)
    unfold S
    exact_mod_cast hp
  have h1 : Integrable (fun x => x i) (dirichletLaw a) :=
    Integrable.of_mem_Icc 0 1 (measurable_pi_apply _).aemeasurable
      (ae_dirichlet_coordinate_mem_Icc ha i)
  have h2 : Integrable (fun x => (x i)^2) (dirichletLaw a) := by
    refine Integrable.of_mem_Icc 0 1 ((show Measurable (fun x : I → ℝ => (x i)^2) by fun_prop).aemeasurable) ?_
    filter_upwards [ae_dirichlet_coordinate_mem_Icc ha i] with x hx
    exact ⟨sq_nonneg _,by nlinarith [hx.1,hx.2]⟩
  obtain ⟨hm,hs⟩ := dirichlet_coordinate_moments ha i
  unfold splitRisk
  simp only [sub_sq]
  rw [integral_add (show Integrable (fun x => t^2 - 2*t*x i) (dirichletLaw a) from
      (integrable_const _).sub (h1.const_mul _)) h2,
    integral_sub (integrable_const _) (h1.const_mul _),integral_const,probReal_univ,
    one_smul,integral_const_mul,hm,hs]
  change t^2 - 2*t*((a i:ℝ)/S) + ((a i:ℝ)+1)*a i/(S*(S+1)) ≤ _
  field_simp
  nlinarith [sq_nonneg (S-(a i:ℝ)),sq_nonneg (a i:ℝ)]

end NonparametricBayes
