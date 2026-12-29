/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.RejectsBall
public import NonparametricBayes.Mixture.FixedLocationWitness
public import NonparametricBayes.Mixture.BoundedTruth

/-! # Posterior rate failure under a very thin DP base
GV (2017), Theorem 9.9, p. 241, and the definition of
contraction on pp. 192–193. The same independent prior
and the same sampling kernel apply to both truths. Every
version rejects a ball wider than the proposed rates.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

attribute [local instance] isMarkovKernel_thinExperiment isProbabilityMeasure_thinProduct
    isProbabilityMeasure_thinModel
  isProbabilityMeasure_laplaceTruth isProbabilityMeasure_broadGaussian

/-- The Hellinger distance from `P` to the normal mixture given by the pair `θ`. -/
def mixtureLoss (P : Measure ℝ) (θ : MixingPair) := √(hellingerSq P (thinModel θ)).toReal

theorem thin_posterior_exists :
    ∃ R : ∀ n : ℕ, Kernel (Fin n → ℝ) MixingPair, ∃ _ : ∀ n, IsMarkovKernel (R n),
      ∀ n, IsPosterior thinProduct (thinExperiment n) (R n) := by
  choose R hR hh using exists_thin_posterior
  exact ⟨R,hR,hh⟩

variable {R : ∀ n : ℕ, Kernel (Fin n → ℝ) MixingPair} [∀ n, IsMarkovKernel (R n)]
    {P : Measure ℝ} [IsProbabilityMeasure P]

theorem BroadTarget.posterior_rejects (hp : BroadTarget P) (hb : BoundedSecond P)
    (hR : ∀ n, IsPosterior thinProduct (thinExperiment n) (R n)) :
    Rejects atTop (fun n => sampleLaw P n) R (fun n => {θ | mixtureLoss P θ ≤ mixingRadius n}) := by
  obtain ⟨W,B,hw,hπ,hB,h⟩ := hb.exists_thin_witness
  exact rejects_quadratic_prior (q := thinModel) hR hw hπ (fun n θ _ => thinExperiment_eq n θ)
    hB (inv_pos.mpr thinBase_pos) h hp.eventually_measureReal_thinProduct_le

theorem BroadTarget.not_contracts_rate_failure (hp : BroadTarget P) (hb : BoundedSecond P)
    (hR : ∀ n, IsPosterior thinProduct (thinExperiment n) (R n))
    {a : ℝ} (ha : 1/1024 < a) (t : ℝ) :
    ¬ Contracts atTop (fun n => sampleLaw P n) R (fun _ θ => ENNReal.ofReal (mixtureLoss P θ))
      (fun n => ENNReal.ofReal (powerLogRate a t n)) := by
  have hr : ∀ᶠ n : ℕ in atTop, 0 < mixingRadius n := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    unfold mixingRadius
    positivity
  exact (hp.posterior_rejects hb hR).not_contracts hr (powerLogRate_pos a t)
    (tendsto_powerLogRate_div_mixingRadius ha t)

theorem normalMixture_supersmooth_rate_counterexample (hR : ∀ n, IsPosterior thinProduct (thinExperiment n) (R n)) :
    ¬ Contracts atTop (fun n => sampleLaw broadGaussian n) R
      (fun _ θ => ENNReal.ofReal (mixtureLoss broadGaussian θ))
      (fun n => ENNReal.ofReal (powerLogRate (1/2) (5/4) n)) :=
  broadTarget_broadGaussian.not_contracts_rate_failure broadGaussian_bounded_second hR (by norm_num)
      _

theorem normalMixture_ordinary_rate_counterexample (hR : ∀ n, IsPosterior thinProduct (thinExperiment n) (R n))
    (t : ℝ) :
    ¬ Contracts atTop (fun n => sampleLaw laplaceTruth n) R
      (fun _ θ => ENNReal.ofReal (mixtureLoss laplaceTruth θ))
      (fun n => ENNReal.ofReal (powerLogRate (1/4) t n)) :=
  broadTarget_laplaceTruth.not_contracts_rate_failure laplace_bounded_second hR (by norm_num) _

end NonparametricBayes
