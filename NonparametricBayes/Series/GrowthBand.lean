/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.BallGrowth
public import NonparametricBayes.Contraction.LocalIID

/-! # From local measure growth to a testing cover
GV (2017), Theorem 9.1 and Lemmas 9.2–9.5, pp. 234–237.
All comparisons are local to one band. The statistical loss
need not be the metric used for the parameter space.
-/
@[expose] public section
open MeasureTheory Set Metric
open scoped ENNReal
namespace NonparametricBayes
open Hellinger

theorem power_growth_budget_le {C L v : ℝ} {d : ℕ} (hc : 0 ≤ C) (hl : 0 ≤ L)
    (h : C * (1+8*L)^d ≤ Real.exp v) (hd : (d:ℝ) ≤ v)
    {j : ℝ} (hj : 1 ≤ j) :
    C * ((1+L)*j)^d ≤ Real.exp (2*v*j) := by
  have hp : 0 < j := by linarith
  have hv : 0 ≤ v := (Nat.cast_nonneg _).trans hd
  have ht : (1+L)*j ≤ (1+8*L)*Real.exp j :=
    mul_le_mul (by linarith) ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp _)) hp.le (by positivity)
  calc
    _ ≤ C*((1+8*L)*Real.exp j)^d := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht _) hc
    _ ≤ Real.exp v * Real.exp ((d:ℝ)*j) := by
      rw [mul_pow,← mul_assoc,Real.exp_natCast_mul]
      exact mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {π : Measure E} [IsFiniteMeasure π] {S : Set E} {C L w v : ℝ} {d : ℕ} {z : E}

theorem BallGrowth.hasCells_cells (h : BallGrowth π S C d) (hπ : π ≠ 0)
    (hz : z ∈ S) (hc : 0 ≤ C) (hl : 0 ≤ L) (hw : 0 < w)
    (hv : C*(1+8*L)^d ≤ Real.exp v) {A : Set E}
    (hs : A ⊆ S) (ha : ∀ x ∈ A, dist x z ≤ L*w)
    {δ : E → E → ℝ} {b : ℝ}
    (hu : ∀ x ∈ A, ∀ y ∈ A, dist x y < w → δ x y ≤ b) : HasCells A δ b v := by
  obtain ⟨F,_,hn,hf⟩ := h.exists_net hπ hc hz (half_pos hw) (mul_nonneg hl hw.le) hs ha
  rw [show 1+4*(L*w)/(w/2) = 1+8*L by field_simp;ring] at hf
  let e := (Fintype.equivFin (↥F)).symm
  refine ⟨_,fun i => ball (e i : E) (w/2),by simpa using hf.trans hv,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,ht⟩ := hn x hx
    refine ⟨e.symm ⟨y,hy⟩,?_⟩
    simpa [mem_ball,dist_comm] using ht
  intro i x hx y hy
  apply hu x hx.1 y hy.1
  exact (dist_triangle x (e i) y).trans_lt (by
    linarith [mem_ball.mp hx.2,mem_ball.mp hy.2,dist_comm y (e i : E)])

omit [OpensMeasurableSpace E] [IsFiniteMeasure π] in
theorem BallGrowth.shell_mass_le (h : BallGrowth π S C d) (hz : z ∈ S)
    (hc : 0 ≤ C) (hl : 0 ≤ L) (hw : 0 < w)
    (hv : C*(1+8*L)^d ≤ Real.exp v) (hd : (d:ℝ) ≤ v)
    {j : ℝ} (hj : 1 ≤ j) {A : Set E} (ha : ∀ x ∈ A, dist x z ≤ L*(j*w)) :
    π A ≤ π (ball z w) * ENNReal.ofReal (Real.exp (2*v*j)) := by
  have hp : 0 < j := by linarith
  refine le_trans (measure_mono ?_) ((h z hz w hw ((1+L)*j)
    (one_le_mul_of_one_le_of_one_le (by linarith) hj)).trans ?_)
  · intro x hx
    rw [mem_ball]
    linarith [ha x hx,mul_pos hp hw]
  rw [mul_comm]
  exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (power_growth_budget_le hc hl hv hd hj))

end NonparametricBayes
