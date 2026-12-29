/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.BridgeMesh

/-! # Chaining all refinements of a fixed grid
GV (2017), Theorem 12.5, pp. 366–367, The grid denominator doubles, with no power-of-two requirement on the starting mesh.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

open scoped Topology

def GridControl (f : UnitTime → ℝ) (n : ℕ) : Prop :=
  ∀ m, n ≤ m → ∀ i j : Rank m,
    |f (atRank m i)-f (atRank m j)| ≤
      4*√(log m)*√|(atRank m i:ℝ)-(atRank m j:ℝ)|

variable {f : UnitTime → ℝ} {n m : ℕ}

theorem abs_below_le_one_div (hm : 0 < m) (t : UnitTime) :
    |(below m t:ℝ)-(below (2*m) t:ℝ)| ≤ 1/m := by
  have h := below_gap_bounds hm t
  have h' := below_gap_bounds (by omega : 0 < 2*m) t
  have hx : 1/((2*m:ℕ):ℝ) ≤ 1/m := one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast (show m ≤ 2*m by omega))
  exact abs_le.mpr ⟨by linarith [h.2,h'.1],by linarith [h.1,h'.2]⟩

theorem GridControl.step_le (hg : GridControl f n) (hn : 256 ≤ n) (hm : n ≤ m) (t : UnitTime) :
    |f (below m t)-f (below (2*m) t)| ≤ 8*meshRate m := by
  have hp : 0 < m := by omega
  let i : Rank (2*m) := ⟨2*(bin m t).val,by have := (bin m t).isLt;omega⟩
  have he : atRank (2*m) i = below m t := by
    apply Subtype.ext
    change ((2*(bin m t).val:ℕ):ℝ)/(↑(2*m:ℕ):ℝ) = ((bin m t).val:ℝ)/m
    push_cast
    field_simp
  have h := hg (2*m) (by omega) i (bin (2*m) t)
  rw [he] at h
  have ht := mul_le_mul_of_nonneg_left (sqrt_le_sqrt (abs_below_le_one_div hp t))
    (by positivity : 0 ≤ 4*√(log ↑(2*m:ℕ)))
  refine h.trans (ht.trans ?_)
  have hl : √(log ↑(2*m:ℕ)) ≤ 2*√(log m) := by
    have h₂ : (2:ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
    rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity),
      sqrt_le_left (by positivity),mul_pow,sq_sqrt (log_nonneg (by linarith))]
    linarith [log_le_log (by norm_num : (0:ℝ) < 2) h₂,log_pos (by norm_num : (1:ℝ) < 2)]
  rw [sqrt_div zero_le_one,sqrt_one,meshRate]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl
    (by norm_num : (0:ℝ) ≤ 4)) (by positivity : 0 ≤ 1/√(m:ℝ))).trans_eq (by ring)

theorem GridControl.abs_le_meshRate (hg : GridControl f n) (hn : 256 ≤ n) (t : UnitTime) (k : ℕ) :
    |f (below n t)-f (below (2^k*n) t)| + 32*meshRate (2^k*n) ≤ 32*meshRate n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    have hh : n ≤ 2^k*n := Nat.le_mul_of_pos_left _ (by positivity)
    have h₁ := hg.step_le hn hh t
    have h₂ := mesh_decay_le (hn.trans hh)
    exact (add_le_add_left (abs_sub_le _ (f (below (2^k*n) t)) _) _).trans (by linarith)

theorem GridControl.continuous_bound_le (hg : GridControl f n) (hn : 256 ≤ n)
    (hc : Continuous f) (t : UnitTime) :
    |f (below n t)-f t| ≤ 32*meshRate n := by
  have ht : Tendsto (fun k : ℕ => 2^k*n) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_right _ (by omega : 0 < n))
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℕ) < 2))
  have hf := (hc.tendsto t).comp ((tendsto_below t).comp ht)
  apply le_of_tendsto ((tendsto_const_nhds.sub hf).abs)
  exact .of_forall fun k => (le_add_of_nonneg_right
    (mul_nonneg (by norm_num) (meshRate_nonneg _))).trans (hg.abs_le_meshRate hn t k)

end NonparametricBayes.KieferCoupling
