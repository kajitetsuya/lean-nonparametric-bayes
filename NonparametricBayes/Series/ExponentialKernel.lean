/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.BoundedTilt
public import NonparametricBayes.Posterior.FiniteExperiment
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Measurable log-density models
GV (2017), (2.3) and §9.1, pp. 16–17 and 233–234.
Only a parameter-wise bound is needed to construct the kernel.
The model used for contraction can then be restricted to a sieve.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
namespace NonparametricBayes
open Hellinger
variable {X E : Type*} [MeasurableSpace X] [MeasurableSpace E]
    {μ : Measure X} [IsProbabilityMeasure μ]

def logPartition (μ : Measure X) (f : X → ℝ) := log (∫ x, exp (f x) ∂μ)

/-- The law with density proportional to `exp f` relative to `μ`. -/
def exponentialLaw (μ : Measure X) (f : X → ℝ) :=
  μ.withDensity fun x => ENNReal.ofReal (exp (f x - logPartition μ f))

theorem logPartition_bound {f : X → ℝ} (hf : Measurable f) {M : ℝ} (hm : ∀ᵐ x ∂μ, |f x| ≤ M) :
    IsProbabilityMeasure (exponentialLaw μ f) ∧ BoundedTilt μ (exponentialLaw μ f) f M := by
  have hh (x) (hx : |f x| ≤ M) : exp (f x) ∈ Icc (exp (-M)) (exp M) :=
    ⟨exp_le_exp.mpr (abs_le.mp hx).1,exp_le_exp.mpr (abs_le.mp hx).2⟩
  have hi := Integrable.of_mem_Icc _ _ hf.exp.aemeasurable (hm.mono hh)
  have hl := integral_mono_ae (integrable_const _) hi (hm.mono fun x hx => (hh x hx).1)
  have hu := integral_mono_ae hi (integrable_const _) (hm.mono fun x hx => (hh x hx).2)
  rw [integral_const,probReal_univ,one_smul] at hl hu
  have hp := (exp_pos _).trans_le hl
  refine ⟨isProbabilityMeasure_withDensity_ofReal_exp hi hp,hf,hm,logPartition μ f,?_,rfl⟩
  rw [logPartition,abs_le]
  exact ⟨(le_log_iff_exp_le hp).mpr hl,(log_le_iff_le_exp hp).mpr hu⟩

variable {F : E → X → ℝ}

theorem measurable_logPartition (μ : Measure X) [SFinite μ] (hm : Measurable (Function.uncurry F)) :
    Measurable (fun θ => logPartition μ (F θ)) :=
  (hm.exp.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable.log

theorem measurable_exponentialDensity (μ : Measure X) [SFinite μ] (hm : Measurable (Function.uncurry F)) :
    Measurable (fun z : E × X => ENNReal.ofReal (exp (F z.1 z.2 - logPartition μ (F z.1)))) :=
  (hm.sub ((measurable_logPartition μ hm).comp measurable_fst)).exp.ennreal_ofReal

def exponentialKernel (μ : Measure X) [SFinite μ] (hm : Measurable (Function.uncurry F)) : Kernel E X where
  toFun θ := exponentialLaw μ (F θ)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp_rw [exponentialLaw,withDensity_apply _ hs]
    exact (measurable_exponentialDensity μ hm).lintegral_prod_right'

theorem isMarkovKernel_exponentialKernel (hm : Measurable (Function.uncurry F))
    (hb : ∀ θ, ∃ M, ∀ᵐ x ∂μ, |F θ x| ≤ M) :
    IsMarkovKernel (exponentialKernel μ hm) := by
  constructor
  intro θ
  obtain ⟨M,hM⟩ := hb θ
  exact (logPartition_bound (f := F θ) (hm.comp measurable_prodMk_left) hM).1

theorem measurable_exponential_hellinger {P : Measure X} [IsProbabilityMeasure P]
    (hp : P ≪ μ) (hm : Measurable (Function.uncurry F))
    (hb : ∀ θ, ∃ M, ∀ᵐ x ∂μ, |F θ x| ≤ M) :
    Measurable (fun θ => √(hellingerSq P (exponentialLaw μ (F θ))).toReal) := by
  let p := fun x => (P.rnDeriv μ x).toReal
  let q := fun θ x => exp (F θ x-logPartition μ (F θ))
  have hp' : Measurable p := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hq : Measurable (Function.uncurry q) :=
    (hm.sub ((measurable_logPartition μ hm).comp measurable_fst)).exp
  have he (θ) : hellingerSq P (exponentialLaw μ (F θ)) =
      ∫⁻ x, ENNReal.ofReal ((√(p x)-√(q θ x))^2) ∂μ := by
    obtain ⟨M,hM⟩ := hb θ
    obtain ⟨hi,ht⟩ := logPartition_bound (f := F θ) (hm.comp measurable_prodMk_left) hM
    have hv : (exponentialLaw μ (F θ)).rnDeriv μ =ᵐ[μ] fun x => ENNReal.ofReal (q θ x) :=
      Measure.rnDeriv_withDensity μ
        (show Measurable (fun x => ENNReal.ofReal (q θ x)) from
          (hq.comp measurable_prodMk_left).ennreal_ofReal)
    rw [hellingerSq_eq_lintegral_of_dominated hp ht.absolutelyContinuous]
    refine lintegral_congr_ae ?_
    filter_upwards [hv] with x hx
    rw [hx,ENNReal.toReal_ofReal (show 0 ≤ q θ x from (exp_pos _).le)]
  have h : Measurable (fun z : E × X => ENNReal.ofReal ((√(p z.2)-√(q z.1 z.2))^2)) :=
    (((hp'.comp measurable_snd).sqrt.sub hq.sqrt).pow_const 2).ennreal_ofReal
  simp_rw [he]
  exact (h.lintegral_prod_right' (ν := μ)).ennreal_toReal.sqrt

end NonparametricBayes
