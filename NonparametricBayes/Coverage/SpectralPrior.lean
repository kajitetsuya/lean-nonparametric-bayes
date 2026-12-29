/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.DiagonalExperiment
public import NonparametricBayes.Series.InverseVariance
public import NonparametricBayes.Coverage.UpperCutoff

/-! # The entire polynomial prior family
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, equations (2.1)–(2.7), pp. 5–6. Precision n may be any positive real. Frequency i+1 is the paper's i.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries WhiteNoise
open scoped Topology

def prior (a : ℝ) (i : ℕ) : ℝ≥0 :=
  ⟨(freq i)^(-(1+2*a)),(rpow_pos_of_pos (zero_lt_one.trans_le (freq_ge i)) _).le⟩

/-- The noise variance `1 / n`, the same in every coordinate. -/
def noise (n : ℝ) (_i : ℕ) : ℝ≥0 := (n⁻¹).toNNReal

def variance (k : Seq) (n a : ℝ) (i : ℕ) :=
  shrinkVariance (prior a i) (transformed k (noise n) i)

def multiplier (k : Seq) (n a : ℝ) (i : ℕ) :=
  shrinkage (prior a i) (transformed k (noise n) i)

def estimate (k : Seq) (n a : ℝ) (y : Seq) (i : ℕ) := multiplier k n a i * (y i/k i)

def precision (k : Seq) (a : ℝ) (i : ℕ) := freq i ^ (1+2*a)/k i^2

theorem prior_coe (a : ℝ) (i : ℕ) : (prior a i:ℝ) = freq i ^ (-(1+2*a)) := rfl

theorem prior_pos (a : ℝ) (i : ℕ) : 0 < prior a i := by
  have h := zero_lt_one.trans_le (freq_ge i)
  exact show (0:ℝ) < freq i ^ (-(1+2*a)) by positivity

theorem summable_prior {a : ℝ} (ha : 0 < a) : Summable fun i => (prior a i:ℝ) := by
  have ht := (summable_nat_rpow.mpr (by linarith : -(1+2*a) < -1)).comp_injective
    (show Function.Injective (fun i : ℕ => i+1) from fun _ _ h => Nat.add_right_cancel h)
  simpa [prior_coe,freq,Function.comp_def] using ht

variable {k : Seq} {n a : ℝ}

theorem noise_coe (hn : 0 < n) (i : ℕ) : (noise n i:ℝ) = n⁻¹ :=
  Real.coe_toNNReal _ (by positivity)

theorem noise_pos (hn : 0 < n) (i : ℕ) : 0 < noise n i := by
  change 0 < (noise n i:ℝ)
  rw [noise_coe hn]
  positivity

theorem transformed_coe (k : Seq) (hn : 0 < n) (i : ℕ) :
    (transformed k (noise n) i:ℝ) = n⁻¹/k i^2 := by
  rw [transformed,NNReal.coe_div,noise_coe hn]
  rfl

theorem precision_pos (hk : ∀ i, k i ≠ 0) (a : ℝ) (i : ℕ) : 0 < precision k a i := by
  have := hk i
  have := zero_lt_one.trans_le (freq_ge i)
  unfold precision
  positivity

theorem multiplier_eq (hk : ∀ i, k i ≠ 0) (hn : 0 < n) (a : ℝ) (i : ℕ) :
    multiplier k n a i = n/(n+precision k a i) := by
  have hx := zero_lt_one.trans_le (freq_ge i)
  have hy := hk i
  rw [multiplier,shrinkage,prior_coe,transformed_coe _ hn,precision,rpow_neg hx.le]
  field_simp

theorem variance_eq (k : Seq) (hn : 0 < n) (a : ℝ) (i : ℕ) :
    (variance k n a i:ℝ) = multiplier k n a i/(n*k i^2) := by
  rw [variance,shrinkVariance,NNReal.coe_div,NNReal.coe_mul,NNReal.coe_add,
    multiplier,shrinkage,transformed_coe _ hn]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem variance_le (k : Seq) (n a : ℝ) (i : ℕ) : variance k n a i ≤ prior a i := by
  let w := prior a i
  let v := transformed k (noise n) i
  have hw : 0 < w := prior_pos a i
  change w*v/(w+v) ≤ w
  rw [div_le_iff₀ (by positivity),mul_add]
  exact le_add_self

theorem summable_variance (k : Seq) (n : ℝ) (ha : 0 < a) :
    Summable (fun i => (variance k n a i:ℝ)) :=
  Summable.of_nonneg_of_le (fun _ => NNReal.coe_nonneg _)
    (fun i => show (variance k n a i:ℝ) ≤ prior a i from variance_le k n a i) (summable_prior ha)

end NonparametricBayes.AdaptiveCredibleBall
