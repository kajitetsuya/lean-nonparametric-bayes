/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.SequenceCoupling

/-! # Recentered shrinkage at arbitrary noise scales
GV (2017), Theorem 12.16, pp. 384–385. The bounds are independent of the coordinate and the scale.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.WhiteNoise

open scoped Topology
variable {J : Type*} {A : Type*} {l : Filter A} {s : A → ℝ}

def gain (v : ℝ≥0) (σ : ℝ) := shrinkage v (squared σ)
def drift (v : ℝ≥0) (t σ : ℝ) := -(σ*t)/((v:ℝ)+σ^2)

theorem gain_eq (v : ℝ≥0) (σ : ℝ) : gain v σ = v / ((v:ℝ)+σ^2) := rfl

theorem gain_mem_Icc_zero (v : ℝ≥0) (σ : ℝ) : gain v σ ∈ Icc (0:ℝ) 1 := by
  rw [gain_eq]
  refine ⟨by positivity,?_⟩
  by_cases hv : v = 0
  · simp [hv]
  exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg _))

theorem sqrt_gain_mem_Icc_zero (v : ℝ≥0) (σ : ℝ) : √(gain v σ) ∈ Icc (0:ℝ) 1 :=
  ⟨sqrt_nonneg _,Real.sqrt_le_one.mpr (gain_mem_Icc_zero v σ).2⟩

theorem tendsto_gain {v : ℝ≥0} (hv : 0 < v) (hs : Tendsto s l (𝓝 0)) :
    Tendsto (fun a => gain v (s a)) l (𝓝 1) := by
  have h := tendsto_const_nhds (x := (v:ℝ)) |>.div
    ((hs.pow 2).const_add (v:ℝ)) (by simpa using (show 0 < (v:ℝ) from hv).ne')
  rw [zero_pow (by decide : 2 ≠ 0),add_zero,div_self (show 0 < (v:ℝ) from hv).ne'] at h
  exact h

theorem tendsto_drift {v : ℝ≥0} (hv : 0 < v) (t : ℝ) (hs : Tendsto s l (𝓝 0)) :
    Tendsto (fun a => drift v t (s a)) l (𝓝 0) := by
  have h := (hs.mul_const t).neg.div ((hs.pow 2).const_add (v:ℝ))
    (by simpa using (show 0 < (v:ℝ) from hv).ne')
  rw [zero_mul,neg_zero,zero_div] at h
  exact h

theorem sq_drift_le_sq_div {v : ℝ≥0} (hv : 0 < v) (t σ : ℝ) :
    drift v t σ ^ 2 ≤ t^2/(4*(v:ℝ)) := by
  unfold drift
  rw [div_pow,neg_sq,mul_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_nonneg (sq_nonneg t) (sq_nonneg ((v:ℝ)-σ^2))]

theorem gain_eq_drift {v : ℝ≥0} (hv : 0 < v) (t z : ℝ) {σ : ℝ} (hs : σ ≠ 0) :
    (gain v σ * (t + σ*z) - t)/σ = drift v t σ + gain v σ*z := by
  rw [gain_eq,drift]
  have h : 0 < (v:ℝ)+σ^2 := by positivity
  field_simp
  ring

end NonparametricBayes.WhiteNoise
