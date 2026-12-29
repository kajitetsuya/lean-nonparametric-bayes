/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.ClosedGaussianCost
public import Mathlib.Probability.ConditionalProbability

/-! # Inner witnesses for conditionally sampled layers
Finocchio and Schmidt-Hieber, arXiv:2105.07410v3, (3.3), p. 7, and Lemma 15. The same shrunken center pays
for staying in the unit ball and for the distance to the truth.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.DeepGaussianProcess

open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Set E} {r t : ℝ} {f : E}

def layerSet (H : Set E) (r : ℝ) :=
  closedBall (0:E) 1 ∩ (⋃ x ∈ H, closedBall x (2*r))

def inward (r : ℝ) (f : E) := (1-2*r) • f

theorem closedBall_inward_le_layerSet (hf : ‖f‖ ≤ 1) (hr : 0 ≤ r) (hu : 2*r ≤ 1)
    (hh : inward r f ∈ H) :
    closedBall (inward r f) (2*r) ⊆ layerSet H r ∩ closedBall f (4*r) := by
  have hn : ‖inward r f‖ ≤ 1-2*r := by
    rw [inward,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
    simpa using mul_le_mul_of_nonneg_left hf (by linarith : 0 ≤ 1-2*r)
  have hd : dist (inward r f) f ≤ 2*r := by
    rw [dist_comm,dist_eq_norm,inward,sub_smul,one_smul,sub_sub_cancel,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    simpa using mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 2*r)
  intro x hx
  refine ⟨⟨?_,mem_iUnion₂.mpr ⟨_,hh,hx⟩⟩,?_⟩
  · rw [mem_closedBall]
    have he := dist_triangle x (inward r f) 0
    rw [dist_zero_right (inward r f)] at he
    linarith [mem_closedBall.mp hx]
  rw [mem_closedBall]
  linarith [mem_closedBall.mp hx,dist_triangle x (inward r f) f]

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {μ : Measure E} [IsGaussian μ]

theorem measure_layerSet_pos_and_ofReal_exp_neg_le (hc : (∫ x, x ∂μ) = 0)
    (hf : ‖f‖ ≤ 1) (hr : 0 ≤ r) (hu : 2*r ≤ 1)
    (hh : inward r f ∈ H) (ha : Concentrates μ (inward r f) r t) :
    0 < μ (layerSet H r) ∧ ENNReal.ofReal (exp (-t)) ≤
      ProbabilityTheory.cond μ (layerSet H r) (closedBall f (4*r)) := by
  have h := (ha.mass_le hc).trans (measure_mono (closedBall_inward_le_layerSet hf hr hu hh))
  have hp := (ENNReal.ofReal_pos.mpr (exp_pos _)).trans_le
    (h.trans (measure_mono inter_subset_left))
  refine ⟨hp,?_⟩
  rw [cond_apply' measurableSet_closedBall]
  exact h.trans (le_mul_of_one_le_left' (by
    simpa using ENNReal.inv_le_inv.mpr (prob_le_one (μ := μ) (s := layerSet H r))))

theorem exists_layer_net (hc : (∫ x, x ∂μ) = 0) (hr : 0 < r)
    (ha : ∀ x ∈ H, Concentrates μ x r t) :
    ∃ F : Finset E, (F : Set E) ⊆ H ∧ StrictNet H dist (5*r) F ∧ (F.card:ℝ) ≤ exp t := by
  have hm (x) (hx : x ∈ H) : ENNReal.ofReal (exp (-t)) ≤ μ (ball x (5*r/2)) :=
    ((ha x hx).mass_le hc).trans (measure_mono (closedBall_subset_ball (by linarith)))
  obtain ⟨F,hf,hn,_,_⟩ := exists_packing_net (S := H) (d := dist) (r := 2*(5*r/2))
    (N := ⌊exp t⌋₊) (fun _ _ => by rw [dist_self]; positivity) (fun _ _ _ _ => dist_comm _ _)
    (fun _ hp => Nat.le_floor (packing_le_of_ball_mass hm hp))
  exact ⟨F,hf.1,by rwa [show 5*r = 2*(5*r/2) by ring],packing_le_of_ball_mass hm hf⟩

end NonparametricBayes.DeepGaussianProcess
