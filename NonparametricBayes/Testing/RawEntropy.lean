/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Hellinger.MLE.Bracketing

/-! # Unpadded bracketing entropy and the diameter alternative
GV (2017), Theorem F.4 and (F.1), p. 561. The lower bound comes
from a single separated pair and needs no probability normalization.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes
open Hellinger.MLE

def rawEntropy (N : ℕ∞) : ℝ≥0∞ :=
  if N = ⊤ then ⊤ else ENNReal.ofReal (Real.sqrt (Real.log (N.toNat : ℝ)))

theorem entropyIntegrand_le (N : ℕ∞) : entropyIntegrand N ≤ 1 + rawEntropy N := by
  by_cases h : N = ⊤
  · simp [rawEntropy,h]
  let u := Real.log (N.toNat : ℝ)
  have hu : 0 ≤ u := Real.log_natCast_nonneg _
  rw [entropyIntegrand,rawEntropy,ite_eq_right h,ite_eq_right h,← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (Real.sqrt_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity,by nlinarith [Real.sq_sqrt hu,Real.sqrt_nonneg u]⟩

theorem ofReal_le_rawEntropy {N : ℕ∞} (hn : 2 ≤ N) :
    ENNReal.ofReal (1/2) ≤ rawEntropy N := by
  by_cases h : N = ⊤
  · simp [rawEntropy,h]
  have h2 : 2 ≤ N.toNat := by simpa using ENat.toNat_le_toNat hn h
  have hl := Real.log_le_log (by norm_num : (0:ℝ)<2)
    (show (2:ℝ) ≤ N.toNat by exact_mod_cast h2)
  have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
  rw [rawEntropy,ite_eq_right h]
  exact ENNReal.ofReal_le_ofReal ((Real.le_sqrt (by norm_num)
    (Real.log_natCast_nonneg _)).mpr (by linarith))

variable {X : Type*} [MeasurableSpace X] {S : Set (X → ℝ≥0)}
  {p q l u : X → ℝ≥0} {μ : Measure X}

def rawBracketing (μ : Measure X) (r : ℝ) (S : Set (X → ℝ≥0)) : ℝ≥0∞ :=
  ∫⁻ ε in Ioc 0 r, rawEntropy (hBracketingNumber μ (ENNReal.ofReal ε) S)

theorem padded_le_raw (μ : Measure X) (r : ℝ) (S : Set (X → ℝ≥0)) :
    hBracketingIntegral μ r S ≤ ENNReal.ofReal r + rawBracketing μ r S := by
  calc
    _ ≤ ∫⁻ ε in Ioc 0 r, 1 + rawEntropy (hBracketingNumber μ (ENNReal.ofReal ε) S) :=
      lintegral_mono fun _ => entropyIntegrand_le _
    _ = _ := by
      rw [lintegral_add_left measurable_const]
      simp [rawBracketing,Real.volume_Ioc]

theorem hdist_le_bracket (μ : Measure X) (hp : l ≤ p) (hp' : p ≤ u)
    (hq : l ≤ q) (hq' : q ≤ u) : hdist μ p q ≤ hdist μ l u := by
  unfold hdist hellingerFunSq
  refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_) (by norm_num)
  have h1 := Real.sqrt_le_sqrt (NNReal.coe_le_coe.mpr (hp x))
  have h2 := Real.sqrt_le_sqrt (NNReal.coe_le_coe.mpr (hp' x))
  have h3 := Real.sqrt_le_sqrt (NNReal.coe_le_coe.mpr (hq x))
  have h4 := Real.sqrt_le_sqrt (NNReal.coe_le_coe.mpr (hq' x))
  rw [← sq_abs,← sq_abs (Real.sqrt (l x) - Real.sqrt (u x)),
    abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩) 2

theorem two_le_bracketing_of_pair (hp : p ∈ S) (hq : q ∈ S) {ε : ℝ≥0∞}
    (h : ε ≤ hdist μ p q) : 2 ≤ hBracketingNumber μ ε S := by
  refine le_iInf₂ fun n ⟨b,hb⟩ => ?_
  obtain ⟨i,hi,hi'⟩ := hb.2 p hp
  obtain ⟨j,hj,hj'⟩ := hb.2 q hq
  have hn : i ≠ j := by
    intro he
    subst j
    exact ((hdist_le_bracket μ hi hi' hj hj').trans_lt (hb.1 i).2.2).not_ge h
  have hh : 2 ≤ n := by
    have hv : i.val ≠ j.val := fun e => hn (Fin.ext e)
    omega
  exact_mod_cast hh

theorem ofReal_two_le_rawBracketing (hp : p ∈ S) (hq : q ∈ S) {r : ℝ}
    (h : ENNReal.ofReal r ≤ hdist μ p q) :
    ENNReal.ofReal (r/2) ≤ rawBracketing μ r S := by
  calc
    _ = ∫⁻ _ in Ioc (0:ℝ) r, ENNReal.ofReal (1/2) := by
      rw [setLIntegral_const,Real.volume_Ioc,sub_zero,← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring
    _ ≤ _ := setLIntegral_mono' measurableSet_Ioc fun _ hu =>
      ofReal_le_rawEntropy (two_le_bracketing_of_pair hp hq
        ((ENNReal.ofReal_le_ofReal hu.2).trans h))

end NonparametricBayes
