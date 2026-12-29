/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.GridProjection
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Uniform mesh endpoints and a summable one-step budget
GV (2017), Theorem 12.5, pp. 366–367, The modulus is deterministic once all fine-grid increments have been controlled.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

open scoped Topology

def bin (m : ℕ) (t : UnitTime) : Fin (m+1) :=
  ⟨⌊m*(t:ℝ)⌋₊,Nat.lt_succ_of_le (Nat.floor_le_of_le
    (mul_le_of_le_one_right (Nat.cast_nonneg _) t.property.2))⟩

def below (m : ℕ) (t : UnitTime) := atRank m (bin m t)
def meshRate (m : ℕ) := √(log m)/√m

theorem below_gap_bounds {m : ℕ} (hm : 0 < m) (t : UnitTime) :
    (below m t:ℝ) ≤ t ∧ (t:ℝ) ≤ (below m t:ℝ)+1/m := by
  have h := t.property.1
  have hp : 0 < (m:ℝ) := by positivity
  change (⌊m*(t:ℝ)⌋₊:ℝ)/m ≤ _ ∧ _ ≤ (⌊m*(t:ℝ)⌋₊:ℝ)/m + 1/m
  rw [div_le_iff₀ hp,← add_div,le_div_iff₀ hp,mul_comm (t:ℝ)]
  exact ⟨Nat.floor_le (by positivity),(Nat.lt_floor_add_one _).le⟩

theorem tendsto_below (t : UnitTime) : Tendsto (fun m => below m t) atTop (𝓝 t) := by
  apply tendsto_subtype_rng.mpr
  have h : Tendsto (fun m : ℕ => (t:ℝ)-1/m) atTop (𝓝 (t:ℝ)) := by
    simpa using (tendsto_const_nhds (x := (t:ℝ))).sub
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
    ((eventually_gt_atTop 0).mono fun _ hm => sub_le_iff_le_add.mpr (below_gap_bounds hm t).2)
    ((eventually_gt_atTop 0).mono fun _ hm => (below_gap_bounds hm t).1)

theorem meshRate_nonneg (m : ℕ) : 0 ≤ meshRate m := by unfold meshRate;positivity

theorem meshRate_sq {m : ℕ} (h : 1 ≤ m) : meshRate m ^ 2 = log m / m := by
  rw [meshRate,div_pow,sq_sqrt (log_nonneg (by exact_mod_cast h)),sq_sqrt (by positivity)]

theorem mesh_decay_le {m : ℕ} (hm : 256 ≤ m) :
    meshRate (2*m) ≤ 3/4*meshRate m := by
  have hp : 0 < m := by omega
  have h := log_le_log (by norm_num : (0:ℝ) < 2^8) (show (2:ℝ)^8 ≤ m by exact_mod_cast hm)
  rw [log_pow] at h
  norm_num at h
  rw [← sq_le_sq₀ (meshRate_nonneg _) (mul_nonneg (by norm_num) (meshRate_nonneg _)),
    mul_pow,meshRate_sq (by omega : 1 ≤ 2*m),meshRate_sq (by omega : 1 ≤ m),
    Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)]
  field_simp
  linarith

end NonparametricBayes.KieferCoupling
