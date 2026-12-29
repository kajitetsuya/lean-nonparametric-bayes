/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.Packing
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Analysis.Convex.Basic

/-! # Local covering and mass growth from one measure
GV (2017), Appendix C.1, p. 528 and §9.1, pp. 234–235.
The measure need not be volume. Growth is required only at
admissible centers, so the support may be truncated.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace NonparametricBayes
variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]

/-- The mass of a ball centered in `S` grows at most by the factor `C * t ^ d` when its radius is
multiplied by `t ≥ 1`. -/
def BallGrowth (π : Measure E) (S : Set E) (C : ℝ) (d : ℕ) : Prop :=
  ∀ x ∈ S, ∀ r > 0, ∀ t ≥ (1:ℝ),
    π (ball x (t*r)) ≤ ENNReal.ofReal (C * t^d) * π (ball x r)

variable {π : Measure E} {S : Set E} {C : ℝ} {d : ℕ}

theorem BallGrowth.positive (h : BallGrowth π S C d) (hπ : π ≠ 0)
    {x : E} (hx : x ∈ S) {r : ℝ} (hr : 0 < r) : 0 < π (ball x r) := by
  by_contra! hz
  have he : (univ : Set E) = ⋃ n : ℕ, ball x (((n:ℝ)+1)*r) := by
    ext y
    obtain ⟨n,hn⟩ := exists_nat_gt (dist y x/r)
    rw [div_lt_iff₀ hr] at hn
    exact iff_of_true (mem_univ _) (mem_iUnion.mpr ⟨n,mem_ball.mpr (by linarith)⟩)
  have ht : π univ = 0 := by
    rw [he]
    refine measure_iUnion_null fun n => ?_
    have hu := h x hx r hr (n+1) (by simp)
    rw [le_antisymm hz bot_le,mul_zero] at hu
    exact le_antisymm hu bot_le
  exact hπ (Measure.measure_univ_eq_zero.mp ht)

variable [OpensMeasurableSpace E] [IsFiniteMeasure π]

theorem BallGrowth.packing_le (h : BallGrowth π S C d) (hπ : π ≠ 0) (hc : 0 ≤ C)
    {z : E} (hz : z ∈ S) {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    {A : Set E} (hs : A ⊆ S) (ha : ∀ x ∈ A, dist x z ≤ R)
    {F : Finset E} (hf : IsPacking A dist r F) :
    (F.card:ℝ) ≤ C * (1 + 4*R/r)^d := by
  let D := ball z (R+r/2)
  let t := 1+4*R/r
  have ht : 1 ≤ t := le_add_of_nonneg_right (by positivity)
  have hp : 0 < π D := h.positive hπ hz (by positivity)
  have hd : (F : Set E).PairwiseDisjoint (fun x => ball x (r/2)) := by
    intro x hx y hy hxy
    refine disjoint_left.mpr fun u hu hv => ?_
    have hu' := mem_ball.mp hu
    have hv' := mem_ball.mp hv
    linarith [hf.2 x hx y hy hxy,dist_triangle x u y,dist_comm x u]
  have hu : (∑ x ∈ F, π (ball x (r/2))) ≤ π D := by
    rw [← measure_biUnion_finset hd (fun _ _ => measurableSet_ball)]
    refine measure_mono ?_
    intro y hy
    obtain ⟨x,hx,hxy⟩ := mem_iUnion₂.mp hy
    exact mem_ball.mpr (by linarith [mem_ball.mp hxy,ha x (hf.1 hx),dist_triangle y x z])
  have he (x) (hx : x ∈ F) : π D ≤ ENNReal.ofReal (C*t^d) * π (ball x (r/2)) := by
    refine le_trans (measure_mono ?_) (h x (hs (hf.1 hx)) _ (half_pos hr) t ht)
    intro y hy
    have hh : t*(r/2) = 2*R+r/2 := by unfold t;field_simp;ring
    apply mem_ball.mpr
    linarith [mem_ball.mp hy,ha x (hf.1 hx),dist_triangle y z x,dist_comm z x]
  have hsum := Finset.sum_le_sum (s := F) he
  rw [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at hsum
  have hj := (ENNReal.mul_le_mul_iff_left hp.ne' (measure_ne_top _ _)).mp
    (hsum.trans (mul_le_mul' le_rfl hu))
  rw [← ENNReal.ofReal_natCast,ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hc (pow_nonneg (zero_le_one.trans ht) _))] at hj
  exact hj

theorem BallGrowth.exists_net (h : BallGrowth π S C d) (hπ : π ≠ 0) (hc : 0 ≤ C)
    {z : E} (hz : z ∈ S) {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    {A : Set E} (hs : A ⊆ S) (ha : ∀ x ∈ A, dist x z ≤ R) :
    ∃ F : Finset E, (F : Set E) ⊆ A ∧ StrictNet A dist r F ∧
      (F.card:ℝ) ≤ C * (1+4*R/r)^d := by
  obtain ⟨F,hf,hn,_,_⟩ := exists_packing_net (S := A) (d := dist) (r := r)
    (N := ⌊C*(1+4*R/r)^d⌋₊) (fun _ _ => by simpa using hr) (fun _ _ _ _ => dist_comm _ _)
    (fun _ hp => Nat.le_floor (h.packing_le hπ hc hz hr hR hs ha hp))
  exact ⟨F,hf.1,hn,h.packing_le hπ hc hz hr hR hs ha hf⟩

end NonparametricBayes
