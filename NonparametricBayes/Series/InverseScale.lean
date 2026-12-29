/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.ScaleWindow

/-! # Balancing spatial resolution and inverse noise
Agapiou and Castillo, arXiv:2308.04916v3, Theorems 1–2, PDF pp. 7–9. The parameter ν controls the
forward operator. Zero ill-posedness includes direct observations.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

open scoped Topology

/-- The effective dimension `n ^ (1 / (2 * β + 2 * ν + 1))`. -/
def effective (β ν n : ℝ) := n ^ (1/(2*β+2*ν+1))

def cutoff (β ν : ℝ) (n : ℕ) := ⌈effective β ν n⌉₊

def baseRate (β ν n : ℝ) := n^(-β/(2*β+2*ν+1))

variable {β ν n : ℝ}

theorem tendsto_effective (hb : 0 < β) (hv : 0 ≤ ν) :
    Tendsto (fun n : ℕ => effective β ν n) atTop atTop :=
  (tendsto_rpow_atTop (by positivity : 0 < 1/(2*β+2*ν+1))).comp tendsto_natCast_atTop_atTop

theorem effective_bounds (hb : 0 < β) (hv : 0 ≤ ν) (hn : 1 ≤ n) :
    1 ≤ effective β ν n ∧ effective β ν n ≤ n := by
  refine ⟨one_le_rpow hn (by positivity),?_⟩
  conv_rhs => rw [← rpow_one n]
  exact rpow_le_rpow_of_exponent_le hn ((div_le_one (by positivity)).mpr (by linarith))

theorem cutoff_bounds (hb : 0 < β) (hv : 0 ≤ ν) {m : ℕ} (hm : 0 < m) :
    let x := effective β ν m
    let J := cutoff β ν m
    0 < J ∧ J ≤ m ∧ x ≤ J ∧ (J:ℝ) ≤ 2*x := by
  intro x J
  obtain ⟨hl,hu⟩ := effective_bounds hb hv (by exact_mod_cast (show 1 ≤ m from hm) : 1 ≤ (m:ℝ))
  have hi : 0 < x := zero_lt_one.trans_le hl
  exact ⟨Nat.ceil_pos.mpr hi,Nat.ceil_le.mpr hu,Nat.le_ceil _,by
    change (⌈x⌉₊:ℝ) ≤ 2*x
    have h : 1 ≤ x := hl
    linarith [Nat.ceil_lt_add_one hi.le]⟩

theorem base_eq (hn : 0 < n) (β ν : ℝ) :
    baseRate β ν n = (effective β ν n)^(-β) := by
  rw [baseRate,effective,← rpow_mul hn.le]
  congr 1
  ring

theorem effective_rpow_eq_sqrt (hb : 0 < β) (hv : 0 ≤ ν) (hn : 0 < n) :
    effective β ν n ^ (1/2+β+ν) = √n := by
  rw [effective,← rpow_mul hn.le,sqrt_eq_rpow]
  have he : 0 < 2*β+2*ν+1 := by positivity
  congr 1
  field_simp
  ring

theorem sqrt_effective_eq_sqrt (hb : 0 < β) (hv : 0 ≤ ν) (hn : 0 < n) :
    √(effective β ν n)*effective β ν n ^ ν = √n * baseRate β ν n := by
  have hx : 0 < effective β ν n := by unfold effective;positivity
  rw [base_eq hn,← effective_rpow_eq_sqrt hb hv hn,sqrt_eq_rpow,← rpow_add hx,← rpow_add hx]
  congr 1
  ring

theorem effective_high_le (hb : 0 < β) (hv : 0 ≤ ν) (hn : 0 < n)
    {k : ℝ} (hk : effective β ν n ≤ k) :
    √n*k^(-ν)*k^(-(1/2+β)) ≤ 1 := by
  have hx : 0 < effective β ν n := by unfold effective;positivity
  have hp := hx.trans_le hk
  rw [mul_assoc,← rpow_add hp,show -ν + -(1/2+β) = -(1/2+β+ν) by ring,rpow_neg hp.le,
    ← div_eq_mul_inv,div_le_one (by positivity),← effective_rpow_eq_sqrt hb hv hn]
  exact rpow_le_rpow hx.le hk (by positivity)

end NonparametricBayes.HeavyTailedSeries
