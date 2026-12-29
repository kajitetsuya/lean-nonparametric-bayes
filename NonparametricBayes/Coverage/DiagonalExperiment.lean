/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.BallEnergy
public import NonparametricBayes.Posterior.Sequential

/-! # Diagonal inverse observations and exact conjugacy
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, equations (2.1)–(2.4), p. 5. The singular values may have either sign, and the noise variances can vary across coordinates.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open WhiteNoise

def forward (k x : Seq) (i : ℕ) := k i*x i

def rescale (k : Seq) (h : ∀ i, k i ≠ 0) : Seq ≃ᵐ Seq where
  toFun := forward k
  invFun x i := x i / k i
  left_inv x := funext fun i => mul_div_cancel_left₀ _ (h i)
  right_inv x := funext fun i => mul_div_cancel₀ _ (h i)
  measurable_toFun := by change Measurable (forward k);unfold forward;fun_prop
  measurable_invFun := by change Measurable (fun x : Seq => fun i => x i/k i);fun_prop

def transformed (k : Seq) (v : ℕ → ℝ≥0) (i : ℕ) := v i / squared (k i)

/-- The diagonal inverse problem: independent normal observations with means `k i * t i` and
variances `v i`. -/
def experiment (k : Seq) (v : ℕ → ℝ≥0) : Kernel Seq Seq :=
  (sequenceExperiment v).comap (forward k) (by unfold forward;fun_prop)

theorem isMarkovKernel_experiment (k : Seq) (v : ℕ → ℝ≥0) : IsMarkovKernel (experiment k v) := by
  unfold experiment;infer_instance
attribute [instance] isMarkovKernel_experiment

theorem experiment_apply (k : Seq) (v : ℕ → ℝ≥0) (t : Seq) :
    experiment k v t = sequenceLaw (forward k t) v := rfl

theorem experiment_eq_map_rescale (k : Seq) (hk : ∀ i, k i ≠ 0) (v : ℕ → ℝ≥0) (t : Seq) :
    experiment k v t = (sequenceExperiment (transformed k v) t).map (rescale k hk) := by
  have he (i : ℕ) : (gaussianReal (t i) (transformed k v i)).map (k i*·) =
      gaussianReal (forward k t i) (v i) := by
    rw [gaussianReal_map_const_mul]
    change gaussianReal (forward k t i) (squared (k i)*(v i/squared (k i))) = _
    rw [mul_div_cancel₀ _ (show squared (k i) ≠ 0 from
      (show 0 < squared (k i) from sq_pos_of_ne_zero (hk i)).ne')]
  change sequenceLaw (forward k t) v = (sequenceLaw t (transformed k v)).map (forward k)
  unfold sequenceLaw forward
  rw [Measure.infinitePi_map_pi _ (f := fun i x => k i*x) (by fun_prop)]
  exact congrArg Measure.infinitePi (funext fun i => (he i).symm)

/-- The conjugate posterior in the diagonal inverse problem, with prior means `m` and prior
variances `w`. -/
def posterior (k m : Seq) (w v : ℕ → ℝ≥0) :=
  (sequencePosterior m w (transformed k v)).comap
    (fun x : Seq => fun i => x i/k i) (by fun_prop)

theorem isMarkovKernel_posterior (k m : Seq) (w v : ℕ → ℝ≥0) :
    IsMarkovKernel (posterior k m w v) := by unfold posterior;infer_instance
attribute [instance] isMarkovKernel_posterior

theorem diagonal_posterior {k : Seq} (hk : ∀ i, k i ≠ 0) (m : Seq) (w : ℕ → ℝ≥0)
    {v : ℕ → ℝ≥0} (hv : ∀ i, v i ≠ 0) :
    IsPosterior (sequenceLaw m w) (experiment k v) (posterior k m w v) := by
  have ht (i : ℕ) : transformed k v i ≠ 0 :=
    div_ne_zero (hv i) (show 0 < squared (k i) from sq_pos_of_ne_zero (hk i)).ne'
  exact (sequencePosterior_isPosterior m w _ ht).reindex (rescale k hk)
      (experiment_eq_map_rescale k hk v)

end NonparametricBayes.AdaptiveCredibleBall
