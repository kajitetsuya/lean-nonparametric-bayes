/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.FourierBoxes

/-! # Anti-concentration in a finite family of coordinates
GV (2017), Theorem 11.57, p. 345. A uniform bound on each
translated box yields an entropy obstruction for arbitrary
measurable sieves, regardless of how their centers were chosen.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
namespace NonparametricBayes

variable {J : Type*} [Fintype J]

def boxConstant := 2 * exp (1/2)

theorem boxConstant_pos : 0 < boxConstant := by unfold boxConstant; positivity

theorem fourier_box_probability {Q : Measure (J → ℝ)} [IsProbabilityMeasure Q]
    (h : ∀ t : J → ℝ, ‖∫ x, boxPhase t x ∂Q‖ ≤ exp (-rowEnergy t/4))
    (y : J → ℝ) {r : ℝ} (hr : 0 < r) :
    Q {x | ∀ i, |x i-y i| ≤ r} ≤ ENNReal.ofReal ((boxConstant*r)^Fintype.card J) := by
  let f := fun x : J → ℝ => exp (-rowEnergy (fun i => (x i-y i)/r)/2)
  let u := (Fintype.card J:ℝ)/2
  have hf : Integrable f Q := by
    refine (integrable_const (1:ℝ)).mono' ?_ (ae_of_all _ fun x => ?_)
    · unfold f rowEnergy
      exact Measurable.aestronglyMeasurable (by fun_prop)
    unfold f
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Finset.sum_nonneg fun i _ => sq_nonneg _)) zero_le_two
  have hu : {x : J → ℝ | ∀ i, |x i-y i| ≤ r} ⊆ {x | exp (-u) ≤ f x} := by
    intro x hx
    have he : rowEnergy (fun i => (x i-y i)/r) ≤ Fintype.card J := by
      have hh (i) : ((x i-y i)/r)^2 ≤ 1 := by
        have h₀ : |(x i-y i)/r| ≤ 1 := by
          rw [abs_div,abs_of_pos hr,div_le_iff₀ hr,one_mul]
          exact hx i
        simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) h₀ 2
      simpa [rowEnergy] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)
    exact exp_le_exp.mpr (by unfold u; linarith)
  refine (measure_mono hu).trans ?_
  have hh := (mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ => (exp_pos _).le) hf (exp (-u))).trans (gaussian_box_integral h y hr)
  have he : Q.real {x | exp (-u) ≤ f x} ≤ (boxConstant*r)^Fintype.card J := by
    apply le_of_mul_le_mul_left _ (exp_pos (-u))
    refine hh.trans_eq ?_
    rw [boxConstant,mul_right_comm (2:ℝ),mul_pow (2*r),← exp_natCast_mul,
      mul_left_comm,← exp_add,show -u+(Fintype.card J:ℝ)*(1/2) = 0 by unfold u;ring,exp_zero,mul_one]
  exact (ENNReal.ofReal_toReal (measure_ne_top Q _)).symm.trans_le (ENNReal.ofReal_le_ofReal he)

theorem box_probability_image {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → J → ℝ} (hx : Measurable X)
    (h : ∀ t : J → ℝ, ‖∫ x, boxPhase t (X x) ∂P‖ ≤ exp (-rowEnergy t/4))
    (y : J → ℝ) {r : ℝ} (hr : 0 < r) :
    P {x | ∀ i, |X x i-y i| ≤ r} ≤ ENNReal.ofReal ((boxConstant*r)^Fintype.card J) := by
  have : IsProbabilityMeasure (P.map X) := ⟨by rw [Measure.map_apply hx MeasurableSet.univ];simp⟩
  have hm : MeasurableSet {z : J → ℝ | ∀ i, |z i-y i| ≤ r} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const
  have hu (t : J → ℝ) :
      ‖∫ z, boxPhase t z ∂P.map X‖ ≤ exp (-rowEnergy t/4) := by
    rw [integral_map hx.aemeasurable (Measurable.aestronglyMeasurable (by unfold boxPhase;fun_prop))]
    exact h t
  have he := fourier_box_probability hu y hr
  rwa [Measure.map_apply hx hm] at he

end NonparametricBayes
