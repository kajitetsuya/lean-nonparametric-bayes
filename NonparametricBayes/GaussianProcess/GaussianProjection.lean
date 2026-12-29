/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.NormalProduct
public import NonparametricBayes.Testing.Cover

/-! # Heterogeneous Gaussian projection tests
GV (2017), Lemma 8.27(i), p. 212. Keep the direction, cutoff, tilt,
and coordinate noise variances free. Zero variances are allowed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal NNReal
namespace NonparametricBayes

theorem normal_mgf_lintegral (m : ℝ) (v : ℝ≥0) (t : ℝ) :
    (∫⁻ x, ENNReal.ofReal (exp (t*x)) ∂gaussianReal m v) =
      ENNReal.ofReal (exp (m*t+v*t^2/2)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal t)
    (Eventually.of_forall fun _ => (exp_pos _).le)]
  exact congrArg ENNReal.ofReal (congrFun (mgf_fun_id_gaussianReal (μ := m) (v := v)) t)

variable {ι : Type*} [Fintype ι]

def projection (a x : ι → ℝ) := ∑ i, a i * x i

def projectionVariance (a : ι → ℝ) (v : ι → ℝ≥0) := ∑ i, (v i:ℝ) * (a i)^2

theorem lintegral_normalProduct_eq (m a : ι → ℝ) (v : ι → ℝ≥0) (t : ℝ) :
    (∫⁻ x, ENNReal.ofReal (exp (t*projection a x)) ∂normalProduct m v) =
      ENNReal.ofReal (exp (t*projection a m + t^2/2*projectionVariance a v)) := by
  let f := fun i (x : ℝ) => ENNReal.ofReal (exp (t*a i*x))
  have hf (i) : Measurable (f i) := by unfold f; fun_prop
  have he (x : ι → ℝ) : ENNReal.ofReal (exp (t*projection a x)) = ∏ i, f i (x i) := by
    unfold projection f
    rw [Finset.mul_sum, Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le)]
    simp only [mul_assoc]
  simp_rw [he]
  rw [normalProduct,lintegral_pi_prod hf]
  unfold f
  simp_rw [normal_mgf_lintegral]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le),← Real.exp_sum]
  unfold projection projectionVariance
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  congr 2
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem measure_normalProduct_le (m a : ι → ℝ) (v : ι → ℝ≥0) (t b : ℝ) :
    normalProduct m v {x | b ≤ t*projection a x} ≤
      ENNReal.ofReal (exp (t*projection a m + t^2/2*projectionVariance a v-b)) := by
  have hm : Measurable (fun x => ENNReal.ofReal (exp (t*projection a x))) := by
    unfold projection
    fun_prop
  rw [Real.exp_sub,ENNReal.ofReal_div_of_pos (exp_pos _),← lintegral_normalProduct_eq]
  refine le_trans (measure_mono ?_) (meas_ge_le_lintegral_div hm.aemeasurable
    (ENNReal.ofReal_pos.mpr (exp_pos _)).ne' ENNReal.ofReal_ne_top)
  exact fun x hx => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hx)

theorem testable_projection_test {Θ : Type*} (m a : ι → ℝ) (v : ι → ℝ≥0)
    {K : Θ → Measure (ι → ℝ)} {A : Set Θ}
    (q : Θ → ι → ℝ) (w : Θ → ι → ℝ≥0) (hK : ∀ θ ∈ A, K θ = normalProduct (q θ) (w θ))
    {t : ℝ} (ht : 0 < t) (b : ℝ) {u l : ℝ}
    (hu : t*projection a m + t^2/2*projectionVariance a v - t*b ≤ -u)
    (hl : ∀ θ ∈ A, -t*projection a (q θ) + (-t)^2/2*projectionVariance a (w θ) - (-t)*b ≤ -l) :
    Testable (normalProduct m v) K A (ENNReal.ofReal (exp (-u))) (ENNReal.ofReal (exp (-l))) := by
  let B := {x | b ≤ projection a x}
  have hm : MeasurableSet B := measurableSet_le measurable_const (by unfold projection;fun_prop)
  refine ⟨B.indicator 1,measurable_const.indicator hm,?_,?_,?_⟩
  · intro x; by_cases h : x ∈ B <;> simp [h]
  · rw [lintegral_indicator_one hm]
    exact le_trans (measure_mono fun x hx => mul_le_mul_of_nonneg_left hx ht.le)
      ((measure_normalProduct_le m a v t (t*b)).trans
        (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr hu)))
  intro θ hθ
  have he : (fun x => 1 - B.indicator (1 : (ι → ℝ) → ℝ≥0∞) x) = Bᶜ.indicator 1 := by
    funext x
    by_cases hx : x ∈ B <;> simp [hx]
  rw [he,lintegral_indicator_one hm.compl,hK θ hθ]
  refine le_trans (measure_mono ?_) ((measure_normalProduct_le (q θ) a (w θ) (-t) (-t*b)).trans
    (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (hl θ hθ))))
  intro x hx
  have hx' : projection a x < b := lt_of_not_ge hx
  exact mul_le_mul_of_nonpos_left hx'.le (neg_nonpos.mpr ht.le)

end NonparametricBayes
