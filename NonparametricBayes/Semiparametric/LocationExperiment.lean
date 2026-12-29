/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.QuadraticDensity
public import NonparametricBayes.Series.SequenceRisk

/-! # A one-coordinate normal experiment with no nuisance uncertainty
GV (2017), Checks on (12.6), (12.7), and (12.13), pp. 371 and 375. The score is exactly standard normal at the truth.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LocalAsymptoticNormality

variable {s : ℝ}

/-- The standard normal prior. -/
def prior := gaussianReal 0 1
/-- The sampling law of the location experiment at the true parameter zero. -/
def nullLaw (s : ℝ) := gaussianReal 0 (var s 1)
/-- The exact posterior in the location experiment with a standard normal prior. -/
def exactPosterior (s : ℝ) := gaussianPosterior 0 1 (var s 1)
/-- The normal kernel centered at `s * y` with variance `1 / s ^ 2`, which omits the rescaling of
the score. -/
def unscaledKernel (s : ℝ) := normalKernel (f := fun y : ℝ => s*y) (by fun_prop)
  (measurable_const (a := var s 1))

theorem isProbabilityMeasure_prior : IsProbabilityMeasure prior := by unfold prior; infer_instance
theorem isProbabilityMeasure_nullLaw (s : ℝ) :
    IsProbabilityMeasure (nullLaw s) := by unfold nullLaw;infer_instance
theorem isMarkovKernel_exactPosterior (s : ℝ) :
    IsMarkovKernel (exactPosterior s) := by unfold exactPosterior;infer_instance
theorem isMarkovKernel_unscaledKernel (s : ℝ) :
    IsMarkovKernel (unscaledKernel s) := by unfold unscaledKernel;infer_instance
attribute [instance] isProbabilityMeasure_prior isProbabilityMeasure_nullLaw
    isMarkovKernel_exactPosterior isMarkovKernel_unscaledKernel

theorem exactPosterior_posterior (hs : 0 < s) :
    IsPosterior prior (gaussianObservation (var s 1)) (exactPosterior s) := by
  have he := compProd_gaussianReal_add_eq_map_swap 0 1 (var_pos hs one_pos).ne'
  have ht : gaussianReal 0 (1+var s 1) = gaussianObservation (var s 1) ∘ₘ prior := by
    ext A hA
    have hu := congrArg (fun M : Measure (ℝ × ℝ) => M (A ×ˢ univ)) he
    simp only [Measure.compProd_apply_prod hA MeasurableSet.univ,
      Measure.map_apply measurable_swap (hA.prod MeasurableSet.univ),preimage_swap_prod,
      Measure.compProd_apply_prod MeasurableSet.univ hA, measure_univ,setLIntegral_const,
      one_mul,setLIntegral_univ] at hu
    rw [Measure.bind_apply hA (gaussianObservation _).aemeasurable]
    exact hu
  rw [IsPosterior,← ht]
  exact he

theorem nullLaw_scale_eq (s : ℝ) : prior.map (fun z => s⁻¹*z) = nullLaw s := by
  unfold prior nullLaw
  rw [gaussianReal_map_const_mul,mul_zero,mul_one]
  congr 1
  apply NNReal.eq
  change (s⁻¹)^2 = spread s 1 ^ 2
  rw [spread,sqrt_one,mul_one]

theorem score_law_eq (hs : 0 < s) :
    (nullLaw s).map (fun y => s*y) = prior := by
  rw [← nullLaw_scale_eq,Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def,hs.ne']

theorem exact_expansion_eq (hs : 0 < s) (θ y : ℝ) :
    log (gaussianPDFReal θ (var s 1) y/gaussianPDFReal 0 (var s 1) y) =
      quadratic 0 s 1 (s*y) θ := by
  have hv := var_pos hs one_pos
  have h : 0 < √(2*π*(var s 1:ℝ)) := by positivity
  rw [gaussianPDFReal,gaussianPDFReal,mul_div_mul_left _ _ (inv_pos.mpr h).ne',
    ← exp_sub,log_exp,variance_eq one_pos,quadratic]
  field_simp
  ring

theorem signed_eq (hs : 0 < s) (θ y : ℝ) :
    log (gaussianPDFReal θ (var s 1) y/gaussianPDFReal 0 (var s 1) y) =
      quadratic 0 s (1/2) (s*y) θ - (s*θ)^2/4 := by
  rw [exact_expansion_eq hs,quadratic,quadratic]
  ring


theorem signed_sup_eq_zero (s : ℝ) (S : Set ℝ) (h : 0 ∈ S) :
    (⨆ θ : S, (-(s*(θ:ℝ))^2/4)/(1+(s*(θ:ℝ))^2)) = (0:ℝ) := by
  have : Nonempty S := ⟨⟨0,h⟩⟩
  let f := fun θ : S => (-(s*(θ:ℝ))^2/4)/(1+(s*(θ:ℝ))^2)
  have he (θ : S) : f θ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)) (by positivity)
  exact le_antisymm (ciSup_le he) ((show (0:ℝ) = f ⟨0,h⟩ by simp [f]).trans_le
    (le_ciSup (show BddAbove (range f) from ⟨0,forall_mem_range.mpr he⟩) _))

end NonparametricBayes.LocalAsymptoticNormality
