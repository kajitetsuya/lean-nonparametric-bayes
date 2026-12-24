/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayesExamples.PowerBoundary
public import NonparametricBayes.Posterior.DiscreteProduct

/-! # The Bernoulli experiment at the boundary (GV 2017, (1.1) and Definition 8.1) -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes.Examples

/-- A Bernoulli law with the parameter clipped outside the support of the prior. -/
def coin : Kernel ℝ Bool where
  toFun θ := min 1 (ENNReal.ofReal θ) • Measure.dirac true +
    (1 - min 1 (ENNReal.ofReal θ)) • Measure.dirac false
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s _ => ?_
    simp only [add_apply, smul_apply, smul_eq_mul]
    fun_prop

instance : IsMarkovKernel coin where
  isProbabilityMeasure θ := ⟨by
    simp only [coin, Kernel.coe_mk, add_apply, smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    exact add_tsub_cancel_of_le (min_le_left _ _)⟩

/-- Independent observations, including the empty sample. -/
abbrev flips (n : ℕ) : Kernel ℝ (Fin n → Bool) :=
  discreteProduct (fun _ : Fin n => coin)

abbrev uniformPrior : Measure ℝ := volume.restrict (Icc (0:ℝ) 1)

theorem all_successes (n : ℕ) (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) 1) :
    flips n θ {fun _ => true} = ENNReal.ofReal (θ ^ n) := by
  have he : coin θ {true} = ENNReal.ofReal θ := by
    have hle : ENNReal.ofReal θ ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal hθ.2
    simp [coin, min_eq_right hle]
  rw [flips, discreteProduct_apply, Measure.pi_singleton]
  simp [he, ENNReal.ofReal_pow hθ.1]

theorem true_flips (n : ℕ) :
    flips n 1 = Measure.dirac (fun _ => true) := by
  have h : flips n 1 {fun _ => true} = 1 := by
    rw [all_successes n 1 ⟨zero_le_one, le_rfl⟩]; simp
  have he := Measure.restrict_eq_self_of_ae_mem (s := {fun _ : Fin n => true})
    ((mem_ae_iff_prob_eq_one (measurableSet_singleton _)).mpr h)
  change (flips n 1).restrict {fun _ => true} = flips n 1 at he
  rw [Measure.restrict_singleton, h, one_smul] at he
  exact he.symm

/-- Fully instantiated posterior contraction. Both the experiment and the
posterior kernel are constructed. No prior thickness or testing inputs remain. -/
theorem coin_contracts :
    Contracts atTop (fun n => flips n 1) (fun n => posterior (flips n) uniformPrior)
      (fun _ θ => ENNReal.ofReal |1-θ|) (fun n => ENNReal.ofReal (1 / ((n:ℝ)+1))) := by
  simp_rw [true_flips]
  exact power_contracts (K := flips) (fun _ => isPosterior_canonical)
    (fun _ _ => true) all_successes

/-- The boundary scale cannot be removed. At least half the posterior mass
lies at distance at least 1/(2(n+1)) at every sample size. -/
theorem coin_lower (n : ℕ) :
    ENNReal.ofReal (1/2) ≤ posterior (flips n) uniformPrior (fun _ => true)
      {θ | ENNReal.ofReal (1/2) * ENNReal.ofReal (1 / ((n:ℝ)+1)) ≤ ENNReal.ofReal |1-θ|} := by
  have h := power_tail_lower (K := flips n) isPosterior_canonical (all_successes n)
    (show (1/2:ℝ) ∈ Icc (0:ℝ) 1 from ⟨by norm_num, by norm_num⟩)
  rw [show (1:ℝ) - 1/2 = 1/2 by norm_num] at h
  exact h

end NonparametricBayes.Examples
