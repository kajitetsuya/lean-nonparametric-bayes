/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.FieldContrast
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Moments.Variance

/-! # From Gaussian processes to finite grid laws
Ray and van der Vaart, EJS 15 (2021), Theorems 2–3, pp. 2228–2229. Equality of all contrasts identifies a joint finite vector, including singular laws.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {T : Type}

theorem integral_wave_eq_spectrum {X : Ω → ℝ} [IsProbabilityMeasure P] (hm : Measurable X)
    (h : HasGaussianLaw X P) (h₀ : P[X] = 0) :
    (∫ ω, wave (X ω) ∂P) = spectrum (variance X P) := by
  have he := charFun_gaussianReal (μ := (0:ℝ)) (v := (variance X P).toNNReal) 1
  rw [← h₀,← h.map_eq_gaussianReal,charFun_apply_real,integral_map hm.aemeasurable
    (by fun_prop),h₀] at he
  simpa [wave,spectrum,neg_div] using he

theorem centered_of_process [IsProbabilityMeasure P] {X : T → Ω → ℝ}
    (hm : ∀ i, Measurable (X i)) (hg : IsGaussianProcess X P) (h₀ : ∀ i, P[X i] = 0) :
    Centered P (fun ω i => X i ω) (fun i j => cov[X i,X j;P]) := by
  intro J hJ x w
  let f := fun i ω => w i * X (x i) ω
  have hi (i) : MemLp (f i) 2 P := (hg.hasGaussianLaw_eval (x i)).memLp_two.const_mul _
  have h : HasGaussianLaw (fun ω => ∑ i, f i ω) P :=
    ((hg.comp_right x).smul w).hasGaussianLaw_fun_sum
  have hz : (∫ ω, ∑ i, f i ω ∂P) = 0 := by
    rw [integral_finsetSum _ (fun i _ => (hi i).integrable (by norm_num))]
    simp only [f,integral_const_mul,h₀,mul_zero,Finset.sum_const_zero]
  have hf : Measurable (fun ω => ∑ i, f i ω) :=
    Finset.measurable_sum _ fun i _ => measurable_const.mul (hm _)
  refine (integral_wave_eq_spectrum hf h hz).trans ?_
  rw [← covariance_self hf.aemeasurable,covariance_fun_sum_fun_sum hi hi]
  simp only [f,covariance_const_mul_left,covariance_const_mul_right,mul_assoc]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem centered_scalar {X : Ω → ℝ} (hm : Measurable X) (h : P.map X = gaussianReal 0 1)
    (a : T → ℝ) : Centered P (fun ω i => a i*X ω) (fun i j => a i*a j) := by
  intro J hJ x w
  let v := ∑ i, w i*a (x i)
  have he := charFun_gaussianReal (μ := (0:ℝ)) (v := 1) v
  rw [← h,charFun_apply_real,integral_map hm.aemeasurable (by fun_prop)] at he
  have h₁ (ω) : (∑ i, w i*(a (x i)*X ω)) = v*X ω := by
    simp only [v,Finset.sum_mul,mul_assoc]
  have h₂ : ∑ i, ∑ j, w i*w j*(a (x i)*a (x j)) = v^2 := by
    unfold v
    rw [sq,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [h₁,h₂]
  simpa [wave,spectrum,neg_div] using he

theorem centered_equal_eq [Fintype T] [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : Ω → T → ℝ} {Y : Ω' → T → ℝ} {C : T → T → ℝ}
    (hx : Measurable X) (hy : Measurable Y) (h₁ : Centered P X C) (h₂ : Centered Q Y C) :
    P.map X = Q.map Y := by
  classical
  apply Measure.ext_of_charFunDual
  funext L
  let a := fun i : T => L (Pi.single i 1)
  have ht (z : T → ℝ) : L z = ∑ i, a i * z i := by
    have he : z = ∑ i, z i • (Pi.single i 1 : T → ℝ) := by
      ext i
      simp [Finset.sum_apply,Pi.single_apply]
    conv_lhs => rw [he,map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]
  rw [charFunDual_apply,charFunDual_apply,integral_map hx.aemeasurable (by fun_prop),
    integral_map hy.aemeasurable (by fun_prop)]
  simp_rw [ht]
  exact (h₁ T id a).trans (h₂ T id a).symm

end NonparametricBayes.KieferCoupling
