/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.CalibratedUpdate
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # An exponential witness for posterior losses
Agapiou, Castillo, and Egels, arXiv:2606.20480v2, Theorems 1 and 3, PDF pp. 6–8. A reciprocal denominator
estimate pairs each candidate with an arbitrary comparator. This
works for unrestricted finite real log weights and need not use
a separate data event or a metric.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.TemperedPosterior

def e (x : ℝ) := ENNReal.ofReal (exp x)

theorem e_pos (x : ℝ) : 0 < e x := ENNReal.ofReal_pos.mpr (exp_pos _)

theorem e_add (x y : ℝ) : e (x+y) = e x*e y := by
  rw [e,e,e,exp_add,ENNReal.ofReal_mul (exp_pos _).le]

theorem e_mono : Monotone e := fun _ _ h => ENNReal.ofReal_le_ofReal (exp_le_exp.mpr h)

theorem e_zero : e 0 = 1 := by simp [e]

theorem e_mul_e_eq_one (x : ℝ) : e x * e (-x) = 1 := by rw [← e_add,add_neg_cancel,e_zero]

theorem sq_e_eq_e (x : ℝ) : e x ^ (2:ℝ) = e (2*x) := by
  rw [ENNReal.rpow_two,sq,two_mul,e_add]

theorem e_measurable : Measurable e := measurable_exp.ennreal_ofReal

variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]

def reserve (M : Measure Θ) (D : Θ → ℝ) := ∫⁻ u, e (-D u) ∂M

theorem reserve_square_le (M : Measure Θ) {w D : Θ → ℝ} (hw : Measurable w) (hd : Measurable D) :
    reserve M D ^ 2 ≤ (∫⁻ u, e (w u) ∂M) * ∫⁻ u, e (-2*D u-w u) ∂M := by
  let f := fun u => e (w u/2)
  let g := fun u => e (-D u-w u/2)
  have hf : Measurable f := e_measurable.comp (hw.div_const _)
  have hg : Measurable g := e_measurable.comp (hd.neg.sub (hw.div_const _))
  have he := ENNReal.lintegral_mul_le_Lp_mul_Lq M Real.HolderConjugate.two_two
    hf.aemeasurable hg.aemeasurable
  have h₀ (u) : (f*g) u = e (-D u) := by
    rw [Pi.mul_apply]
    unfold f g
    rw [← e_add];congr 1;ring
  have h₁ (u) : f u ^ (2:ℝ) = e (w u) := by
    unfold f
    rw [sq_e_eq_e];congr 1;ring
  have h₂ (u) : g u ^ (2:ℝ) = e (-2*D u-w u) := by
    unfold g
    rw [sq_e_eq_e];congr 1;ring
  simp_rw [h₀,h₁,h₂] at he
  have h := ENNReal.rpow_le_rpow he (by norm_num : (0:ℝ) ≤ 2)
  rw [ENNReal.rpow_two,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),
    ← ENNReal.rpow_mul,← ENNReal.rpow_mul,one_div_mul_cancel (by norm_num : (2:ℝ) ≠ 0),
    ENNReal.rpow_one,ENNReal.rpow_one] at h
  exact h

theorem reserve_update_le (M : Measure Θ) {w D G : Θ → ℝ} (hw : Measurable w) (hd : Measurable D)
    (hg : Measurable G) (hz : (∫⁻ u, e (w u) ∂M) ∈ Ioo 0 ∞) (F : Measure Θ) :
    reserve M D ^ 2 * (∫⁻ u, e (G u) ∂weightedUpdate M (fun u => e (w u)) F) ≤
      (∫⁻ u, e (-2*D u-w u) ∂M) * ∫⁻ u, e (w u+G u) ∂M := by
  refine (mul_le_mul' (reserve_square_le M hw hd) le_rfl).trans_eq ?_
  have he : Measurable (fun u => e (w u)) := e_measurable.comp hw
  have hu : Measurable (fun u => e (G u)) := e_measurable.comp hg
  rw [weightedUpdate,ite_eq_left hz,lintegral_smul_measure,smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul M he hu,mul_comm (_ * _) (_ * _)]
  simp only [Pi.mul_apply,e_add]
  rw [mul_mul_mul_comm,ENNReal.inv_mul_cancel hz.1.ne' hz.2.ne,one_mul,mul_comm]

end NonparametricBayes.TemperedPosterior
