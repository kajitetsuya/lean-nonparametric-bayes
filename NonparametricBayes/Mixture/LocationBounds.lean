/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.LocationTail
public import NonparametricBayes.Mixture.CauchyObstruction

/-! # Central and tail probabilities of Gaussian location mixtures
GV (2017), Proposition 9.14, pp. 246–248. A lower bound on a
central interval controls the variance of every close mixture.
A second test then bounds the necessary mixing mass far away.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal
namespace NonparametricBayes
open Hellinger

def normalLocationLaw (F : Measure ℝ) (v : ℝ≥0) :=
  sumLaw (F.prod (gaussianReal 0 v))

variable {F : Measure ℝ} [IsProbabilityMeasure F] {v : ℝ≥0} {r : ℝ}

theorem measureReal_normalLocationLaw_eq (F : Measure ℝ) [IsProbabilityMeasure F] (v : ℝ≥0)
    {S : Set ℝ} (hs : MeasurableSet S) :
    (normalLocationLaw F v).real S =
      ∫ x, (gaussianReal 0 v).real ((fun z => x+z) ⁻¹' S) ∂F := by
  let T := (fun z : ℝ × ℝ => z.1+z.2) ⁻¹' S
  have ht : MeasurableSet T := hs.preimage (by fun_prop)
  have hi := (integrable_const (μ := F.prod (gaussianReal 0 v)) (1:ℝ)).indicator ht
  rw [normalLocationLaw,sumLaw,measureReal_def,Measure.map_apply (by fun_prop) hs]
  change (F.prod (gaussianReal 0 v)).real T = _
  rw [← integral_indicator_one ht,integral_prod (T.indicator (1 : ℝ × ℝ → ℝ)) hi]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change (∫ z, T.indicator (1 : ℝ × ℝ → ℝ) (x,z) ∂gaussianReal 0 v) = (gaussianReal 0 v).real ((fun z => x+z) ⁻¹' S)
  rw [← integral_indicator_one (hs.preimage (show Measurable (fun z : ℝ => x+z) by fun_prop))]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  by_cases hz : x+z ∈ S <;> simp [T,hz]

theorem gaussian_center_le (hv : 0 < v) (x : ℝ) :
    (gaussianReal 0 v).real ((fun z => x+z) ⁻¹' Icc (-2:ℝ) 2) ≤ 4/√(v:ℝ) := by
  have hp : IsUnitDensity volume (gaussianPDFReal 0 v) :=
    ⟨by fun_prop,ae_of_all _ (gaussianPDFReal_nonneg _ _),integrable_gaussianPDFReal _ _,
      integral_gaussianPDFReal_eq_one _ hv.ne'⟩
  have he : ((fun z => x+z) ⁻¹' Icc (-2:ℝ) 2) = Icc (-2-x) (2-x) := by
    ext z
    simp only [mem_preimage,mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  rw [he,gaussianReal_of_var_ne_zero _ hv.ne']
  change (profileLaw volume (gaussianPDFReal 0 v)).real _ ≤ _
  rw [hp.measureReal_profileLaw_eq_integral_restrict measurableSet_Icc]
  have hv' : 0 < (v:ℝ) := by exact_mod_cast hv
  calc
    _ ≤ ∫ _z in Icc (-2-x) (2-x), (√(v:ℝ))⁻¹ := by
      apply setIntegral_mono_on hp.2.2.1.integrableOn
        (integrableOn_const (by simp)) measurableSet_Icc
      intro z _
      rw [gaussianPDFReal_def]
      refine (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr ?_)).trans ?_
      · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
      exact inv_anti₀ (by positivity) (sqrt_le_sqrt
        (le_mul_of_one_le_left hv'.le (by linarith [Real.two_le_pi])))
    _ = _ := by
      rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith),smul_eq_mul,
        show 2-x-(-2-x) = 4 by ring,div_eq_mul_inv]

theorem normalLocation_variance_le (hv : 0 < v)
    (h : 1/8 ≤ (normalLocationLaw F v).real (Icc (-2:ℝ) 2)) :
    (v:ℝ) ≤ 1024 := by
  rw [measureReal_normalLocationLaw_eq F v measurableSet_Icc] at h
  have ht : (∫ x, (gaussianReal 0 v).real ((fun z => x+z) ⁻¹' Icc (-2:ℝ) 2) ∂F) ≤
      ∫ _ : ℝ, 4/√(v:ℝ) ∂F :=
    integral_mono_of_nonneg (ae_of_all _ fun _ => measureReal_nonneg)
      (integrable_const _) (ae_of_all _ (gaussian_center_le hv))
  rw [integral_const,probReal_univ,one_smul] at ht
  have hv' : 0 < (v:ℝ) := by exact_mod_cast hv
  have he := (le_div_iff₀ (by positivity)).mp (h.trans ht)
  nlinarith [sq_sqrt hv'.le,sqrt_nonneg (v:ℝ)]

theorem gaussian_noise_tail_le (hv : (v:ℝ) ≤ 1024) (hr : 0 ≤ r) :
    (gaussianReal 0 v).real (Ici (2*r)) ≤ exp (-(r^2)/1024) := by
  have h := measure_ge_le_exp_mul_mgf (X := fun x : ℝ => x) (μ := gaussianReal 0 v)
    (2*r) (by positivity : 0 ≤ r/1024) (integrable_exp_mul_gaussianReal _)
  rw [mgf_fun_id_gaussianReal,← exp_add] at h
  exact h.trans (exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right hv (sq_nonneg r),sq_nonneg r]))

theorem measureReal_normalLocationLaw_le (hv : (v:ℝ) ≤ 1024) (hr : 0 ≤ r) :
    (normalLocationLaw F v).real (Ici (3*r)) ≤ F.real (Ici r)+exp (-(r^2)/1024) := by
  rw [measureReal_normalLocationLaw_eq F v measurableSet_Ici]
  have hi := (integrable_const (μ := F) (1:ℝ)).indicator (measurableSet_Ici (a := r))
  have hj := integrable_const (μ := F) (exp (-(r^2)/1024))
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => measureReal_nonneg) (hi.add hj)
    (ae_of_all _ fun x => ?_)).trans_eq ?_
  · rw [Pi.add_apply]
    by_cases hx : x ∈ Ici r
    · rw [indicator_of_mem hx]
      exact measureReal_le_one.trans (le_add_of_nonneg_right (exp_pos _).le)
    rw [indicator_of_notMem hx,zero_add]
    refine (measureReal_mono ?_).trans (gaussian_noise_tail_le hv hr)
    intro z hz
    change 3*r ≤ x+z at hz
    change 2*r ≤ z
    rw [mem_Ici,not_le] at hx
    linarith
  rw [integral_add' hi hj,integral_const,probReal_univ,one_smul]
  exact congrArg (· + exp (-(r^2)/1024)) (integral_indicator_one measurableSet_Ici)

end NonparametricBayes
