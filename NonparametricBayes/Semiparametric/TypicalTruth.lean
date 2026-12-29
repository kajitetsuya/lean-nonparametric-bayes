/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.BiasEnvelope

/-! # Absolute control at a random truth
GV (2017), Theorem 12.17(ii), p. 386. The truth is sampled once from the prior. Weighted energy bounds the absolute coefficient series after standardization.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.WhiteNoise

open scoped Topology

variable {c : ℕ → ℝ} {v : ℕ → ℝ≥0}

theorem summable_absolute_square (hc : Summable fun i => |c i|) : Summable fun i => c i^2 := by
  have h (i : ℕ) := hc.le_tsum i (fun j _ => abs_nonneg (c j))
  refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_)
    (hc.mul_right (∑' j, |c j|))
  simpa only [← pow_two,sq_abs] using mul_le_mul_of_nonneg_left (h i) (abs_nonneg (c i))

theorem controlled_prior (hv : ∀ i, 0 < v i) (hc : Summable fun i => |c i|) :
    ∀ᵐ t ∂sequenceLaw (fun _ => 0) v, controlled c t v := by
  let w := fun i => (|c i|).toNNReal
  have he (i) : (w i:ℝ) = |c i| := Real.coe_toNNReal _ (abs_nonneg _)
  have hw : Summable fun i => (w i:ℝ) := hc.congr fun i => (he i).symm
  filter_upwards [ae_finiteEnergy_truth hv hw] with t ht
  unfold finiteEnergy at ht
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) (hc.add ht)
  have hu : 0 < (v i:ℝ) := hv i
  have hx : |t i| / √(v i:ℝ) ≤ 1+(t i)^2/(v i:ℝ) := by
    have hh := sq_nonneg (|t i| / √(v i:ℝ) - 1)
    have hs : (|t i| / √(v i:ℝ))^2 = t i^2/(v i:ℝ) := by
      rw [div_pow,sq_abs,sq_sqrt hu.le]
    nlinarith
  rw [NNReal.coe_div,he,abs_mul,mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans_eq ?_
  ring

theorem ae_admissible_and_tendsto_gap (hv : ∀ i, 0 < v i) (hc : Summable fun i => |c i|)
    (hu : compatible c v) :
    ∀ᵐ t ∂sequenceLaw (fun _ => 0) v, (∀ σ, admissible c v σ t) ∧
      Tendsto (fun n => gap c v (noise n) t) atTop (𝓝 0) := by
  filter_upwards [controlled_prior hv hc,(functional_law hu (sumsTo_defined_zero _)).1] with t ht hd
  exact ⟨controlled_admissible hv hd ht,
      tendsto_controlled_gap hv (summable_absolute_square hc) ht tendsto_noise⟩

end NonparametricBayes.WhiteNoise
