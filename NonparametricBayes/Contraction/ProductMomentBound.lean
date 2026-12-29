/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Divergence.MarcinkiewiczZygmund
public import NonparametricBayes.Contraction.ProductMoments

/-! # Centered log moments on heterogeneous independent products
GV (2017), Lemmas K.4, p. 610 and 8.10, p. 200. The order-two
constant is one. Infinite higher moments are retained as extended values.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes
open Hellinger

/-- Preserve exact variance additivity at order two. -/
def productMomentConstant (p : ℝ) := if p = 2 then (1:ℝ) else momentConstant p

theorem productMomentConstant_pos (p : ℝ) : 0 < productMomentConstant p := by
  unfold productMomentConstant
  split
  · exact zero_lt_one
  exact momentConstant_pos _

theorem productMomentConstant_two : productMomentConstant 2 = 1 := by simp [productMomentConstant]

variable {I : Type*} [Fintype I] {X : I → Type*} [∀ i, MeasurableSpace (X i)]
    {P Q : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)]

theorem centeredLogMoment_pi_le {p : ℝ} (hp : 2 ≤ p) (h : ∀ i, FiniteKL (P i) (Q i)) :
    centeredLogMoment (Measure.pi P) (Measure.pi Q) p (finiteKL_pi h) ≤
      ENNReal.ofReal (productMomentConstant p) *
        (ENNReal.ofReal ((Fintype.card I : ℝ)^(p/2-1)) *
          ∑ i, centeredLogMoment (P i) (Q i) p (h i)) := by
  by_cases he : p = 2
  · subst p
    rw [centeredLogMoment_two_pi h,productMomentConstant_two]
    norm_num
  let g := fun i x => llr (P i) (Q i) x - (kl (P i) (Q i)).toReal
  let F := fun i (z : ∀ i, X i) => g i (z i)
  have hg (i) : Measurable (g i) := (measurable_llr _ _).sub measurable_const
  have hm (i) : Measurable (F i) := (hg i).comp (measurable_pi_apply i)
  have hi : iIndepFun F (Measure.pi P) := iIndepFun_pi (μ := P)
    (X := g) (fun i => (hg i).aemeasurable)
  have ht (i) : Integrable (g i) (P i) := (finiteKL_integrable_llr (h i)).sub (integrable_const _)
  have hj (i) : Integrable (F i) (Measure.pi P) :=
    (measurePreserving_eval P i).integrable_comp_of_integrable (ht i)
  have hz (i) : (∫ z, F i z ∂Measure.pi P) = 0 := by
    have hh : (∫ z, F i z ∂Measure.pi P) = ∫ x, g i x ∂P i := by
      rw [← (measurePreserving_eval P i).map_eq,
        integral_map (measurable_pi_apply i).aemeasurable (hg i).aestronglyMeasurable]
    rw [hh]
    unfold g
    rw [integral_sub (finiteKL_integrable_llr (h i)) (integrable_const _),
      kl_toReal_eq_integral_llr _ _ (h i)]
    simp
  have hu : centeredLogMoment (Measure.pi P) (Measure.pi Q) p (finiteKL_pi h) =
      ∫⁻ z, ENNReal.ofReal (|∑ i, F i z|^p) ∂Measure.pi P := by
    unfold centeredLogMoment F g
    rw [kl_eq_sum, ENNReal.toReal_sum (fun i _ => (h i).ne)]
    apply lintegral_congr_ae
    filter_upwards [llr_pi_ae_eq_sum (fun i => absolutelyContinuous_finiteKL (h i))] with z hz'
    rw [hz', Finset.sum_sub_distrib]
  rw [hu,productMomentConstant,ite_eq_right he]
  apply (marcinkiewicz_zygmund hp hm hi hj hz).trans
  refine mul_le_mul' le_rfl ((moment_energy_le hp hm).trans_eq ?_)
  apply congrArg (_ * ·)
  apply Finset.sum_congr rfl
  intro i _
  exact (measurePreserving_eval P i).lintegral_comp
    (f := fun x => ENNReal.ofReal (|g i x|^p)) (by fun_prop)

end NonparametricBayes
