/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayesExamples.Bernoulli

/-!
# A null minimizer cannot pay for evidence

GV (2017), pp. 138–139, Definition 6.15 and Theorem 6.17(a). The truth is
the all-success Bernoulli law, the only parameter charged by the prior is
the fair coin. The truth is in the model and has positive probability under
the predictive law at every finite stage. All versions agree there.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace NonparametricBayes.Examples
open Hellinger

/-- Two hypotheses. False denotes the fair coin, true the sure success. -/
def coinPair (n : ℕ) : Kernel Bool (Fin n → Bool) :=
  Kernel.boolKernel (flips n (1/2)) (flips n 1)

instance (n : ℕ) : IsMarkovKernel (coinPair n) := by unfold coinPair; infer_instance

/-- The full set has mass one, with infimum KL zero attained at a prior-null point. -/
theorem null_minimizer :
    Measure.dirac false (univ : Set Bool) = 1 ∧
    (⨅ θ : Bool, kl (coin 1) (coin (if θ then 1 else 1/2))) = 0 ∧
    Measure.dirac false ({true} : Set Bool) = 0 := by
  refine ⟨measure_univ, le_antisymm ?_ bot_le, by simp⟩
  apply (iInf_le _ true).trans
  simp [kl, InformationTheory.klDiv_self]

/-- The all-success atom has positive predictive mass, yet the posterior assigns
the wrong law probability one there, for any version and any sample size. -/
theorem wrong_at_success (n : ℕ) {R : Kernel (Fin n → Bool) Bool} [IsMarkovKernel R]
    (hR : IsPosterior (Measure.dirac false) (coinPair n) R) :
    R (fun _ => true) {false} = 1 := by
  let x : Fin n → Bool := fun _ => true
  have h : (∫⁻ θ, coinPair n θ {x} ∂Measure.dirac false) =
      ENNReal.ofReal ((1/2 : ℝ) ^ n) := by
    rw [lintegral_dirac]
    exact all_successes n _ ⟨by norm_num, by norm_num⟩
  have hn : (∫⁻ θ, coinPair n θ {x} ∂Measure.dirac false) ≠ 0 := by
    rw [h]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  rw [hR.apply_atom_eq hn (measurableSet_singleton false), setLIntegral_dirac,
      ite_eq_left (mem_singleton false),
    lintegral_dirac]
  rw [lintegral_dirac] at hn
  exact ENNReal.div_self hn (measure_ne_top _ _)

/-- The test rejects the truth when a failure is observed. Its rejection
probability under the truth is zero and its miss probability under the false
law is exactly exp(-n log 2). At the same time the wrong posterior mass
equals one truth-almost surely, ruling out even convergence in probability. -/
theorem extended_schwartz_obstruction (n : ℕ) :
    ∃ B : Set (Fin n → Bool), MeasurableSet B ∧ coinPair n true B = 0 ∧
      coinPair n false Bᶜ = ENNReal.ofReal (Real.exp (-(n * Real.log 2))) ∧
      ∀ᵐ x ∂coinPair n true,
        posterior (coinPair n) (Measure.dirac false) x {false} = 1 := by
  let x : Fin n → Bool := fun _ => true
  refine ⟨{x}ᶜ, (measurableSet_singleton _).compl, ?_, ?_, ?_⟩
  · change flips n 1 {x}ᶜ = 0
    rw [true_flips]
    simp [x]
  · rw [compl_compl, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log (by norm_num : (0:ℝ)<2),
      ← inv_pow, ← one_div]
    exact all_successes n _ ⟨by norm_num, by norm_num⟩
  · rw [show coinPair n true = flips n 1 from rfl, true_flips]
    apply (ae_dirac_iff (Set.to_countable _).measurableSet).mpr
    exact wrong_at_success n isPosterior_canonical

end NonparametricBayes.Examples
