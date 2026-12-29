/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.CdfCorrection

/-! # Dyadic scales for CDF centering
Castillo (2017), Theorem 2, p. 2079. The condition
δ < α + 1/2 makes the correction growth strictly smaller
than the square-root sample growth per level.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped NNReal Topology
namespace NonparametricBayes

def ScaleBracket (d : ℝ) (n k : ℕ) :=
  (√2/d)^k ≤ √(n:ℝ) ∧ √(n:ℝ) ≤ (√2/d)^(k+1)

def polyTail (r : ℝ) (p k : ℕ) := (k+1:ℝ)^p*r^k

theorem tendsto_polyTail {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (p : ℕ) :
    Tendsto (polyTail r p) atTop (𝓝 0) := by
  have ht := ((tendsto_pow_const_mul_const_pow_of_lt_one p hr.1.le hr.2).comp
    (tendsto_add_atTop_nat 1)).div_const r
  rw [zero_div] at ht
  refine ht.congr fun n => ?_
  simp only [Function.comp_apply,polyTail,Nat.cast_add_one,pow_succ]
  rw [← mul_assoc,mul_div_cancel_right₀ _ hr.1.ne']

theorem cdf_exponent_lt {δ α : ℝ} (h : δ < α+1/2) :
    (2:ℝ)^(-α) < √2*(2:ℝ)^(-δ) := by
  rw [Real.sqrt_eq_rpow,← rpow_add zero_lt_two]
  exact rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)

theorem eventually_scaleBracket_two_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ScaleBracket ((2:ℝ)^(-δ)) n (pureDepth δ n) := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hd := depthBase_gt hδ
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have he (j : ℕ) : ((√2/(2:ℝ)^(-δ))^j)^2 = depthBase δ ^ j := by
    rw [← pow_mul,mul_comm j 2,pow_mul,div_pow,sq_sqrt zero_le_two,depthBase_eq]
  let k := pureDepth δ n
  have hl : depthBase δ^k ≤ n := (powerDepth_iff hd hp k).mp le_rfl
  have hu : (n:ℝ) < depthBase δ^(k+1) :=
    lt_of_not_ge (mt (powerDepth_iff hd hp (k+1)).mpr (Nat.not_succ_le_self k))
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [he,sq_sqrt (Nat.cast_nonneg _)]
    exact hl
  apply le_of_sq_le_sq _ (by positivity)
  rw [he,sq_sqrt (Nat.cast_nonneg _)]
  exact hu.le

variable {b d M : ℝ} {n k : ℕ}

def correctionCharge (b d M : ℝ) (j : ℕ) :=
  M*(j+1:ℝ)*(correctionGrowth b d)^j

theorem correctionCharge_mono (hd : d ∈ Ioo (0:ℝ) 1) (hm : 0 ≤ M) (b : ℝ) :
    Monotone (correctionCharge b d M) := by
  intro i j hij
  have he := correctionGrowth_ge hd b
  unfold correctionCharge
  gcongr

theorem correctionCharge_nonneg (hm : 0 ≤ M) (b d : ℝ) :
    0 ≤ correctionCharge b d M 0 := by simpa [correctionCharge] using hm

theorem ScaleBracket.add_le_polyTail (hk : ScaleBracket d n k)
    (hd : d ∈ Ioo (0:ℝ) 1) (hm : 0 ≤ M) (b : ℝ) (p : ℕ) :
    (k+1:ℝ)^p*correctionCharge b d M k/√(n:ℝ) ≤
      M*polyTail (correctionRate b d) (p+1) k := by
  have hv := hd.1
  have hg := zero_lt_one.trans_le (correctionGrowth_ge hd b)
  unfold correctionCharge polyTail correctionRate
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hk.1).trans_eq ?_
  rw [div_pow (correctionGrowth b d),pow_succ]
  ring

end NonparametricBayes
