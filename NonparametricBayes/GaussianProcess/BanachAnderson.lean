/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.NormingProbes
public import NonparametricBayes.GaussianProcess.ShiftedBall

/-! # Centered maximality and shifted open balls in a Banach space
GV (2017), Proposition 11.19, p. 319, Lemma I.28, pp. 589–590
and the Gaussian ball case of Lemma K.12(i), p. 612.
Intersect closed strips before taking an increasing union of
closed balls. The probability radii in the result are open.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Metric Set Real Filter
open scoped ENNReal Topology
namespace NonparametricBayes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {μ : Measure E} [IsGaussian μ]

theorem gaussian_closedBall_le (hc : (∫ x, x ∂μ) = 0) (w : E) (r : ℝ) :
    μ (closedBall w r) ≤ μ (closedBall 0 r) := by
  obtain ⟨L,_,he⟩ := exists_norming_probes (E := E)
  rw [← he r,(strips_antitone L r).measure_iInter
    (fun n => (strips_closed L n r).measurableSet.nullMeasurableSet)
    ⟨0,measure_ne_top _ _⟩]
  refine le_iInf fun n => (measure_mono ?_).trans
      (measure_shiftPreimage_le_measure_strips hc L w r n)
  intro x hx
  have hh : x-w ∈ closedBall 0 r := by
    rw [mem_closedBall,dist_zero_right,← dist_eq_norm]
    exact hx
  rw [← he r] at hh
  exact mem_iInter.mp hh n

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E] in
theorem ball_inner_sequence (w : E) (r : ℝ) :
    Monotone (fun n : ℕ => closedBall w (r-1/(n+1:ℝ))) ∧
      (⋃ n : ℕ, closedBall w (r-1/(n+1:ℝ))) = ball w r := by
  constructor
  · intro i j hij
    refine closedBall_subset_closedBall (sub_le_sub_left ?_ _)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  ext x
  rw [mem_iUnion,mem_ball]
  constructor
  · rintro ⟨i,hi⟩
    exact (mem_closedBall.mp hi).trans_lt (sub_lt_self _ (by positivity))
  intro hx
  obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds (sub_pos.mpr hx))).exists
  exact ⟨n,mem_closedBall.mpr (by linarith)⟩

theorem centeredBallMax_gaussian (hc : (∫ x, x ∂μ) = 0) : CenteredBallMax μ := by
  intro r _ w
  obtain ⟨h₁,h₂⟩ := ball_inner_sequence w r
  obtain ⟨h₃,h₄⟩ := ball_inner_sequence (0:E) r
  rw [← h₂,← h₄,h₁.measure_iUnion,h₃.measure_iUnion]
  exact iSup_mono fun _ => gaussian_closedBall_le hc _ _

theorem gaussian_small_ball_exponent (hc : (∫ x, x ∂μ) = 0)
    {w : E} (hw : w ∈ closure (range (covDirection μ))) {r : ℝ} (hr : 0 < r) :
    gaussianConcentration μ w r ≤ -log (μ.real (ball w r)) ∧
      -log (μ.real (ball w r)) ≤ gaussianConcentration μ w (r/2) :=
  shifted_ball_exponent hc (centeredBallMax_gaussian hc) hw hr

end NonparametricBayes
