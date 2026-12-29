/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.StructureSelection

/-! # Gaussian mass from approximation on the closed boundary
Finocchio and Schmidt-Hieber, arXiv:2105.07410v3, (3.1)–(3.2), pp. 7 and 29–30. Use closed balls throughout,
allow a singular Gaussian, and charge one half the squared radius
of the covariance ball. Approximation can take place in its closure.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.DeepGaussianProcess

open Metric
open scoped Topology

theorem le_closed {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {x : X} {r : ℝ}
    {p : ℝ≥0∞} (h : ∀ δ : ℝ, 0 < δ → p ≤ μ (ball x (r+δ))) :
    p ≤ μ (closedBall x r) := by
  let a (n : ℕ) := 1/(n+1:ℝ)
  have hm : Antitone (fun n => ball x (r+a n)) := by
    intro i j hij
    exact ball_subset_ball (add_le_add le_rfl (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hij 1)))
  have he : (⋂ n, ball x (r+a n)) = closedBall x r := by
    ext y
    rw [mem_iInter,mem_closedBall]
    refine ⟨fun hy => ?_,fun hy n => mem_ball.mpr (lt_of_le_of_lt hy
      (lt_add_of_pos_right _ (by unfold a;positivity)))⟩
    have ht := tendsto_one_div_add_atTop_nhds_zero_nat.const_add r
    rw [add_zero] at ht
    exact le_of_tendsto_of_tendsto tendsto_const_nhds ht
      (.of_forall fun n => (mem_ball.mp (hy n)).le)
  have hz := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (show MeasurableSet (ball x (r+a n)) from measurableSet_ball).nullMeasurableSet)
    hm ⟨0,measure_ne_top _ _⟩
  rw [he] at hz
  exact ge_of_tendsto hz (.of_forall fun n => h (a n) (by unfold a;positivity))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {μ : Measure E} [IsGaussian μ] {w : E} {r b t : ℝ}

theorem shifted_closed_le (hc : (∫ x, x ∂μ) = 0) (L : StrongDual ℝ E) (r : ℝ) :
    ENNReal.ofReal (exp (-(dualSize μ L^2/2))) * μ (closedBall 0 r) ≤
      μ (closedBall (covDirection μ L) r) := by
  have ht :=
      ofReal_le_measure_normalTilt hc ((-1:ℝ) • L) (S := closedBall 0 r) measurableSet_closedBall
    (fun x => by simp [mem_closedBall])
  rw [dualSize_smul,abs_neg,abs_one,one_mul,normalTilt_map hc,
    Measure.map_apply (by fun_prop) measurableSet_closedBall,covDirection_smul,neg_one_smul] at ht
  refine ht.trans_eq (congrArg μ ?_)
  ext x
  simp only [mem_preimage,mem_closedBall,sub_zero,← sub_eq_add_neg,dist_eq_norm]

theorem le_closure_mass (hc : (∫ x, x ∂μ) = 0)
    (ha : ∃ y ∈ closure (shiftBody μ b), dist w y ≤ r) :
    ENNReal.ofReal (exp (-(b^2/2))) * μ (closedBall 0 r) ≤ μ (closedBall w (2*r)) := by
  obtain ⟨y,hy,he⟩ := ha
  apply le_closed
  intro δ hδ
  obtain ⟨_,⟨L,hl,rfl⟩,hd⟩ := Metric.mem_closure_iff.mp hy δ hδ
  have hp := pow_le_pow_left₀ (dualSize_nonneg μ L) hl 2
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
    (show -(b^2/2) ≤ -(dualSize μ L^2/2) by linarith))) le_rfl).trans
    ((shifted_closed_le hc L r).trans (measure_mono ?_))
  intro z hz
  rw [mem_closedBall] at hz
  rw [mem_ball,dist_comm]
  linarith [dist_triangle w y z,dist_triangle y (covDirection μ L) z,dist_comm z (covDirection μ L)]

def Concentrates (μ : Measure E) (w : E) (r t : ℝ) : Prop :=
  ∀ A : ℝ, t < A → ∃ b : ℝ, (∃ y ∈ closure (shiftBody μ b), dist w y ≤ r) ∧
    ENNReal.ofReal (exp (-A)) ≤ ENNReal.ofReal (exp (-(b^2/2))) * μ (closedBall 0 r)

theorem Concentrates.mass_le (h : Concentrates μ w r t) (hc : (∫ x, x ∂μ) = 0) :
    ENNReal.ofReal (exp (-t)) ≤ μ (closedBall w (2*r)) := by
  have ht : Tendsto (fun a : ℝ => ENNReal.ofReal (exp (-a))) (𝓝[>] t)
      (𝓝 (ENNReal.ofReal (exp (-t)))) :=
    ENNReal.tendsto_ofReal ((continuous_exp.comp continuous_neg).continuousWithinAt)
  refine le_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with A ha
  obtain ⟨b,hb,he⟩ := h A ha
  exact he.trans (le_closure_mass hc hb)

end NonparametricBayes.DeepGaussianProcess
