/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Variational.GridGaussian
public import NonparametricBayes.Variational.EvidencePrice

/-! # Sampling kernel and common evidence for the grid models
Nieman and Szabó, arXiv:2504.03321v1, PDF pp. 3–5, (1)–(8).
The observation is stored as the pair of design and response
vectors. Likelihoods are relative to the zero signal with unit
noise, a factor common to all candidate priors.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal
namespace NonparametricBayes.SpikeSlabGrid

attribute [local instance] isProbabilityMeasure_design isProbabilityMeasure_standardRows

abbrev Data (n : ℕ) := (Fin n → Point) × (Fin n → ℝ)

/-- The sampling law with zero signal: a random design and independent standard normal responses.
-/
def nullSampling (n : ℕ) : Measure (Data n) :=
  (sampleLaw design n).prod (standardRows (Fin n))

theorem isProbabilityMeasure_nullSampling (n : ℕ) : IsProbabilityMeasure (nullSampling n) := by
  unfold nullSampling
  infer_instance

attribute [local instance] isProbabilityMeasure_nullSampling

variable {n : ℕ}

def logSample (d : Data n) (f : Path) :=
  ∑ i, (d.2 i*f (d.1 i)-(f (d.1 i))^2/2)

def likelihood (d : Data n) (f : Path) :=
  ENNReal.ofReal (exp (logSample d f))

theorem logSample_measurable (n : ℕ) : Measurable (Function.uncurry (logSample (n := n))) := by
  have he : Measurable (fun p : Point × Path => p.2 p.1) :=
    measurable_from_prod_countable_right fun i => measurable_pi_apply i
  have hv (i : Fin n) : Measurable (fun p : Data n × Path => p.2 (p.1.1 i)) :=
    he.comp (show Measurable (fun p : Data n × Path => (p.1.1 i,p.2)) by fun_prop)
  unfold Function.uncurry logSample
  exact Finset.measurable_fun_sum _ fun i _ =>
    ((((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).mul
      (hv i)).sub (((hv i).pow_const 2).div_const 2))

theorem measurable_likelihood (n : ℕ) : Measurable (Function.uncurry (likelihood (n := n))) :=
  (logSample_measurable n).exp.ennreal_ofReal

theorem normal_shift_density_eq (m : ℝ) :
    (gaussianReal 0 1).withDensity (fun y => ENNReal.ofReal (exp (y*m-m^2/2))) =
      gaussianReal m 1 := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,gaussianReal_of_var_ne_zero m one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  refine withDensity_congr_ae (ae_of_all _ fun y => ?_)
  change gaussianPDF 0 1 y * ENNReal.ofReal (exp (y*m-m^2/2)) = gaussianPDF m 1 y
  simp only [gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    gaussianPDFReal,gaussianPDFReal,mul_assoc,← exp_add]
  simp only [NNReal.coe_one]
  congr 3
  ring

theorem withDensity_standardRows_eq_normalProduct (x : Fin n → Point) (f : Path) :
    (standardRows (Fin n)).withDensity (fun y => likelihood (x,y) f) =
      normalProduct (fun i => f (x i)) (fun _ => 1) := by
  have he (y : Fin n → ℝ) : likelihood (x,y) f =
      ∏ i, ENNReal.ofReal (exp (y i*f (x i)-(f (x i))^2/2)) := by
    rw [likelihood,logSample,exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le)]
  simp_rw [he]
  exact pi_withDensity_sigma_eq (P := fun i => gaussianReal (f (x i)) 1)
    (Q := fun _ => gaussianReal 0 1)
    (f := fun i y => ENNReal.ofReal (exp (y*f (x i)-(f (x i))^2/2)))
    (fun _ => by fun_prop) (fun i => normal_shift_density_eq _)

theorem sample_mean_one_eq_one (n : ℕ) (f : Path) : (∫⁻ d, likelihood d f ∂nullSampling n) = 1 := by
  rw [nullSampling,lintegral_prod _ (show Measurable (fun d : Data n => likelihood d f) from
      (measurable_likelihood n).comp measurable_prodMk_right).aemeasurable]
  have he (x : Fin n → Point) : (∫⁻ y, likelihood (x,y) f ∂standardRows (Fin n)) = 1 := by
    rw [← setLIntegral_univ,← withDensity_apply _ MeasurableSet.univ,
        withDensity_standardRows_eq_normalProduct,measure_univ]
  simp_rw [he]
  simp

def observations (n : ℕ) : Kernel Path (Data n) where
  toFun f := (nullSampling n).withDensity (fun d => likelihood d f)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp_rw [withDensity_apply _ hA]
    exact (measurable_likelihood n).lintegral_prod_left

theorem isMarkovKernel_observations (n : ℕ) : IsMarkovKernel (observations n) := by
  constructor
  intro f
  constructor
  change (nullSampling n).withDensity (fun d => likelihood d f) Set.univ = 1
  rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,sample_mean_one_eq_one]

attribute [local instance] isMarkovKernel_observations

theorem measure_observations_prod_eq (f : Path) {A : Set (Fin n → Point)} {B : Set (Fin n → ℝ)}
    (ha : MeasurableSet A) (hb : MeasurableSet B) :
    observations n f (A ×ˢ B) =
      ∫⁻ x in A, normalProduct (fun i => f (x i)) (fun _ => 1) B ∂sampleLaw design n := by
  change (nullSampling n).withDensity (fun d => likelihood d f) (A ×ˢ B) = _
  rw [withDensity_apply _ (ha.prod hb),nullSampling,← Measure.prod_restrict,
    lintegral_prod _ (show Measurable (fun d : Data n => likelihood d f) from
      (measurable_likelihood n).comp measurable_prodMk_right).aemeasurable]
  refine lintegral_congr fun x => ?_
  rw [← withDensity_standardRows_eq_normalProduct,withDensity_apply _ hb]

variable (prior : Measure Path) [IsProbabilityMeasure prior]

theorem lintegral_likelihood_mem_Ioo_zero (d : Data n) :
    (∫⁻ f, likelihood d f ∂prior) ∈ Ioo (0:ℝ≥0∞) ∞ := by
  constructor
  · by_contra! hz
    have he := (lintegral_eq_zero_iff
      (show Measurable (likelihood d) from (measurable_likelihood n).comp measurable_prodMk_left)).mp
        (le_bot_iff.mp hz)
    obtain ⟨f,hf⟩ := he.exists
    exact (ENNReal.ofReal_pos.mpr (exp_pos (logSample d f))).ne' hf
  have hb (f : Path) : likelihood d f ≤ ENNReal.ofReal (exp (∑ i, (d.2 i)^2/2)) := by
    refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (Finset.sum_le_sum fun i _ => ?_))
    nlinarith [sq_nonneg (d.2 i-f (d.1 i))]
  exact (lintegral_mono hb).trans_lt (by simp)

abbrev gridPosterior (n : ℕ) :=
  updateKernel prior likelihood (measurable_likelihood n) (Kernel.const _ prior)

theorem gridPosterior_correct (n : ℕ) :
    IsPosterior prior (observations n) (gridPosterior prior n) :=
  isPosterior_updateKernel (K := observations n) (ν := nullSampling n) (measurable_likelihood n)
    (ae_of_all _ fun _ => rfl) _

end NonparametricBayes.SpikeSlabGrid
