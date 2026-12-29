/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.RatioBounds

/-! # Limits for moving integer barriers
GV (2017), Corollary 12.4, p. 365. The integer barrier is one above a floor,
so a hit represents a strict tail even when the scaled threshold
falls exactly on the lattice.
-/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Classical
namespace NonparametricBayes.SignWalk

open scoped Topology

def barrier (t : ℝ) (m : ℕ) := ⌊t*√(2*(m:ℝ))⌋₊+1

theorem barrier_positive (t : ℝ) (m : ℕ) : 0 < barrier t m := Nat.succ_pos _

theorem tendsto_barrier {t : ℝ} (ht : 0 < t) :
    Tendsto (fun m : ℕ => (barrier t m:ℝ)/√(2*(m:ℝ))) atTop (𝓝 t) := by
  have hs := tendsto_sqrt_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0:ℝ) < 2))
  have hu := (tendsto_const_nhds (x := (1:ℝ))).div_atTop hs
  have hh := hu.const_add t
  rw [add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    rw [le_div_iff₀ (by positivity),barrier,Nat.cast_add_one]
    exact (Nat.lt_floor_add_one _).le
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  change _ ≤ t+1/√(2*(m:ℝ))
  rw [div_le_iff₀ (by positivity),barrier,Nat.cast_add_one,
    add_mul,div_mul_cancel₀ _ (by positivity)]
  exact add_le_add (Nat.floor_le (by positivity)) le_rfl

theorem tendsto_ratio {h : ℕ → ℕ} {a : ℝ}
    (he : Tendsto (fun m => (h m:ℝ)/√(2*(m:ℝ))) atTop (𝓝 a)) :
    Tendsto (fun m => ratio m (h m)) atTop (𝓝 (exp (-2*a^2))) := by
  have hs := tendsto_sqrt_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0:ℝ) < 2))
  have h₁ : Tendsto (fun m => (h m:ℝ)/m) atTop (𝓝 0) := by
    have hh := he.mul ((tendsto_const_nhds (x := (2:ℝ))).div_atTop hs)
    rw [mul_zero] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    change (h m:ℝ)/√(2*(m:ℝ))*(2/√(2*(m:ℝ))) = _
    rw [div_mul_div_comm,← sq,sq_sqrt (by positivity)]
    field_simp
  have h₂ : Tendsto (fun m => (h m:ℝ)^2/m) atTop (𝓝 (2*a^2)) := by
    refine ((he.pow 2).const_mul 2).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    rw [div_pow,sq_sqrt (by positivity)]
    field_simp
  have h₃ := (tendsto_const_nhds (x := (1:ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl := ((h₂.div (((tendsto_const_nhds (x := (1:ℝ))).sub h₁).add h₃)
    (by norm_num)).neg).rexp
  have hu := ((h₂.div (h₁.const_add 1) (by norm_num)).neg).rexp
  simp only [sub_zero,add_zero,div_one,neg_mul] at hl hu ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ),h₁.eventually (ge_mem_nhds zero_lt_one)]
      with m hm hh
    have h' : h m ≤ m := by exact_mod_cast (div_le_one (by positivity)).mp hh
    have ht := (fixed_barrier h' _ le_rfl).1
    refine le_trans (le_of_eq ?_) ht
    congr 2
    change (h m:ℝ)^2/m/(1-(h m:ℝ)/m+1/m) = _
    rw [show (1:ℝ)-h m/(m:ℝ)+1/m = ((m:ℝ)-h m+1)/m by field_simp]
    field_simp
  filter_upwards [eventually_gt_atTop (0:ℕ),h₁.eventually (ge_mem_nhds zero_lt_one)]
    with m hm hh
  have h' : h m ≤ m := by exact_mod_cast (div_le_one (by positivity)).mp hh
  refine (fixed_barrier h' _ le_rfl).2.trans_eq ?_
  congr 2
  change (h m:ℝ)^2/(m+h m:ℝ) = (h m:ℝ)^2/m/(1+(h m:ℝ)/m)
  rw [show (1:ℝ)+(h m:ℝ)/m = ((m:ℝ)+h m)/m by field_simp]
  field_simp

end NonparametricBayes.SignWalk
