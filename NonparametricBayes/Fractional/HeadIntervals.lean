/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.LogWidth

/-! # Thickness along hyperrectangular truths
Agapiou, Castillo, and Egels, arXiv:2606.20480v2, Theorem 1 and (10)–(13), PDF p. 6. The geometric mean
of the widths is bounded below uniformly in the cutoff. The
truth need not have finite Sobolev energy at its stated index.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.TemperedPosterior

open HeavyTailedSeries
attribute [local instance] isProbabilityMeasure_scaleLaw

/-- The sequence `g` belongs to the hyperrectangle of smoothness `b` and radius `L`. -/
def Hyper (g : ℕ → ℝ) (b L : ℝ) := ∀ i, |g i| ≤ L*powerScale b (freq i)

theorem power_mono {a b k : ℝ} (hk : 1 ≤ k) (ha : b ≤ a) :
    powerScale a k ≤ powerScale b k :=
  rpow_le_rpow_of_exponent_le hk (by linarith)

theorem Hyper.weaken {g : ℕ → ℝ} {b β L : ℝ} (hg : Hyper g β L) (hl : 0 ≤ L)
    (hb : b ≤ β) : Hyper g b L :=
  fun i => (hg i).trans (mul_le_mul_of_nonneg_left (power_mono (freq_ge _) hb) hl)

variable {b α k J L C V p ρ : ℝ}

theorem abs_powerScale_le (hb : 0 < b) (ha : b ≤ α) (hl : 0 ≤ L)
    (hk : 1 ≤ k) (hj : k ≤ J) {g : ℝ} (hg : |g| ≤ L*powerScale b k) :
    |g/powerScale α k| + width α J k ≤ (L+1)*J^(α-b) := by
  have hx := zero_lt_one.trans_le hk
  have ht := hx.trans_le hj
  have hp : 0 < powerScale α k := rpow_pos_of_pos hx _
  have hu : width α J k ≤ 1 :=
    rpow_le_one (by positivity) ((div_le_one ht).mpr hj) (by linarith)
  rw [abs_div,abs_of_pos hp,add_mul,one_mul]
  refine add_le_add ?_ (hu.trans (one_le_rpow (hk.trans hj) (sub_nonneg.mpr ha)))
  refine (div_le_div_of_nonneg_right hg hp.le).trans ?_
  rw [mul_div_assoc,powerScale,powerScale,← rpow_sub hx,
    show -(1/2+b) - -(1/2+α) = α-b by ring]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow hx.le hj (sub_nonneg.mpr ha)) hl

def massPrice (C p α b L J : ℝ) := C*(1+((L+1)*J^(α-b))^p)

def headCost (C p α b L J ρ n : ℝ) (i : ℕ) :=
  massPrice C p α b L J + (1/2+α)*log (J/freq i) + price ρ/2*n*(powerScale b J)^2

theorem headCost_nonneg_and_e_le_comparisonMass {H : Measure ℝ} (hf : LowerDensity H C p)
    (hc : 0 ≤ C) (hb : 0 < b) (ha : b ≤ α) (hl : 0 ≤ L)
    (hr : 0 < ρ) (hu : ρ < 1) (n : ℕ) (i : ℕ)
    (hj : freq i ≤ J) {g : ℝ} (hg : |g| ≤ L*powerScale b (freq i)) :
    0 ≤ headCost C p α b L J ρ n i ∧ e (-headCost C p α b L J ρ n i) ≤
      comparisonMass (scaleLaw H (powerScale α (freq i))) ρ (√(n:ℝ)) g := by
  have hk := freq_ge i
  have hx := zero_lt_one.trans_le hk
  have ht := hx.trans_le hj
  have hs : 0 < powerScale α (freq i) := rpow_pos_of_pos hx _
  have hα := hb.trans_le ha
  have hz := price_pos hr hu
  have hv := log_nonneg ((one_le_div hx).mpr hj)
  unfold headCost
  constructor
  · unfold massPrice;positivity
  have hw : 0 < width α J (freq i) := by unfold width;positivity
  have hm := hf _ _ _ hw (abs_powerScale_le hb ha hl hk hj hg)
  have he : e (-(massPrice C p α b L J + (1/2+α)*log (J/freq i))) ≤
      H (Icc (g/powerScale α (freq i)) (g/powerScale α (freq i)+width α J (freq i))) := by
    rw [neg_add,e_add]
    unfold massPrice
    simpa only [width_eq_exp hx ht] using! hm
  have hd (z) (h : z ∈ Icc (g/powerScale α (freq i))
      (g/powerScale α (freq i)+width α J (freq i))) :
      (powerScale α (freq i)*z-g)^2 ≤ (powerScale b J)^2 := by
    have h₁ := (div_le_iff₀ hs).mp h.1
    have h₂ := mul_le_mul_of_nonneg_left h.2 hs.le
    rw [mul_add,mul_div_cancel₀ _ hs.ne',powerScale_mul_width_eq_powerScale hx ht] at h₂
    exact pow_le_pow_left₀ (by nlinarith : 0 ≤ powerScale α (freq i)*z-g)
      ((by linarith : powerScale α (freq i)*z-g ≤ powerScale α J).trans
        (power_mono (hk.trans hj) ha)) 2
  simpa only [sq_sqrt (Nat.cast_nonneg _)] using coordinate_interval_le (t := √(n:ℝ)) hr hu he hd

theorem sq_powerScale_le {α b V L : ℝ} (ha : b ≤ α) (hv : 0 ≤ V) (_hl : 0 ≤ L)
    {g : ℝ} (hk : 1 ≤ k) (hg : |g| ≤ L*powerScale b k) :
    (powerScale α k)^2*V+g^2 ≤ (V+L^2)*k^(-(2*b)-1) := by
  have hx := zero_lt_one.trans_le hk
  have h₁ := pow_le_pow_left₀ (rpow_nonneg hx.le _)
    (show k^(-(1/2+α)) ≤ k^(-(1/2+b)) from power_mono hk ha) 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hg 2
  rw [sq_abs,mul_pow] at h₂
  have he : k^(-(2*b)-1) = (powerScale b k)^2 := by
    rw [powerScale,← rpow_mul_natCast hx.le]
    congr 1;push_cast;ring
  rw [he,add_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_right h₁ hv).trans_eq (mul_comm _ _)) h₂

end NonparametricBayes.TemperedPosterior
