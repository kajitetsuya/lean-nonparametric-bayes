/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.GaussianDirections
public import Mathlib.Probability.Moments.ComplexMGF

/-! # Gaussian change of measure along a covariance direction
GV (2017), Lemma 11.18, p. 318 and Proposition 11.19,
p. 319. Prove translation by exponential tilting using
all one-dimensional moment-generating functions.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]

def tiltWeight (μ : Measure E) (L : StrongDual ℝ E) (x : E) :=
  ENNReal.ofReal (exp (L x - dualSize μ L ^ 2/2))

def normalTilt (μ : Measure E) (L : StrongDual ℝ E) :=
  μ.withDensity (tiltWeight μ L)

theorem measurable_tiltWeight (μ : Measure E) (L : StrongDual ℝ E) :
    Measurable (tiltWeight μ L) := by unfold tiltWeight; fun_prop

theorem sq_dualSize_eq (μ : Measure E) (L M : StrongDual ℝ E) (t : ℝ) :
    dualSize μ (L + t • M)^2 = dualSize μ L^2 +
      2*t*covarianceBilinDual μ L M + t^2*dualSize μ M^2 := by
  simp only [dualSize_sq,map_add,map_smul,add_apply,
    smul_apply,smul_eq_mul]
  rw [covarianceBilinDual_comm M L]
  ring

variable [SecondCountableTopology E] [CompleteSpace E] {μ : Measure E} [IsGaussian μ]

theorem mgf_normalTilt_eq_exp_covDirection (hc : (∫ x, x ∂μ) = 0) (L M : StrongDual ℝ E) (t : ℝ) :
    mgf M (normalTilt μ L) t =
      exp (t*M (covDirection μ L) + dualSize μ M ^ 2*t^2/2) := by
  have he (x : E) : (tiltWeight μ L x).toReal • exp (t*M x) =
      exp (-(dualSize μ L^2/2))*exp (1*(L + t • M) x) := by
    rw [tiltWeight,ENNReal.toReal_ofReal (exp_pos _).le,smul_eq_mul,← exp_add,← exp_add,
      add_apply,smul_apply,smul_eq_mul]
    congr 1
    ring
  rw [mgf,normalTilt,integral_withDensity_eq_integral_toReal_smul (measurable_tiltWeight _ _)
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp_rw [he]
  rw [integral_const_mul,← mgf,mgf_eq_exp hc,sq_dualSize_eq,
    covDirection_apply hc,← exp_add]
  congr 1
  ring

theorem isProbabilityMeasure_normalTilt (hc : (∫ x, x ∂μ) = 0) (L : StrongDual ℝ E) :
    IsProbabilityMeasure (normalTilt μ L) := by
  have ht := mgf_normalTilt_eq_exp_covDirection hc L L 0
  simp [mgf] at ht
  constructor
  have hv : (normalTilt μ L univ).toReal = 1 := ht
  have hf : normalTilt μ L univ ≠ ∞ := by
    intro hh
    rw [hh,ENNReal.toReal_top] at hv
    exact zero_ne_one hv
  rw [← ENNReal.ofReal_toReal hf,hv,ENNReal.ofReal_one]

theorem normalTilt_map (hc : (∫ x, x ∂μ) = 0) (L : StrongDual ℝ E) :
    normalTilt μ L = μ.map (fun x => x+covDirection μ L) := by
  let Y := fun x => x+covDirection μ L
  have hy : Measurable Y := measurable_id.add measurable_const
  have := isProbabilityMeasure_normalTilt hc L
  apply Measure.ext_of_charFunDual
  funext M
  have hmg : mgf (M ∘ Y) μ = mgf M (normalTilt μ L) := by
    funext t
    rw [mgf_normalTilt_eq_exp_covDirection hc,mgf]
    have h (x : E) : exp (t*(M ∘ Y) x) = exp (t*M (covDirection μ L))*exp (t*M x) := by
      rw [Function.comp_apply,show Y x = x+covDirection μ L from rfl,map_add,mul_add,
        add_comm,exp_add]
    simp_rw [h]
    rw [integral_const_mul,← mgf,mgf_eq_exp hc,exp_add]
  have hs : integrableExpSet (M ∘ Y) μ = univ := by
    ext t
    change Integrable (fun x => exp (t*(M ∘ Y) x)) μ ↔ True
    rw [← mgf_pos_iff,hmg,mgf_normalTilt_eq_exp_covDirection hc]
    exact iff_true_intro (exp_pos _)
  have hm : complexMGF (M ∘ Y) μ = complexMGF M (normalTilt μ L) := by
    exact funext fun z => eqOn_complexMGF_of_mgf hmg (show z.re ∈ interior
      (integrableExpSet (M ∘ Y) μ) by simp [hs])
  have he := Measure.ext_of_complexMGF_eq (M.measurable.comp hy).aemeasurable
    M.measurable.aemeasurable hm
  rw [charFunDual_eq_charFun_map_one,charFunDual_eq_charFun_map_one,Measure.map_map M.measurable hy,
    he]

end NonparametricBayes
