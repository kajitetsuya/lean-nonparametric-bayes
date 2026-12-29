/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.VariablePower

/-! # Uniform log prices from eventual scale constraints
Agapiou, Castillo, and Egels, arXiv:2606.20480v2, Theorem 3, (14)–(17), PDF pp. 7–8. The prefix estimate can
absorb a fixed number of exceptional powers and scales. No
summability assumption on the exponentials of the penalties
is used here.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.TemperedPosterior

open HeavyTailedSeries
open scoped Topology

variable {b L ρ : ℝ} {p σ g : ℕ → ℝ}

/-- The log-density penalty of the truth envelope at coordinate `i`, for scale `σ i` and power `p
i`. -/
def z (b : ℝ) (σ p : ℕ → ℝ) (i : ℕ) := penalty b (σ i) (freq i) (p i)

/-- At coordinate `i`, the ratio of the truth envelope to the prior scale, raised to the power `p
i`, is at least eight. -/
def IndexCondition (b : ℝ) (σ p : ℕ → ℝ) (i : ℕ) :=
  8 ≤ relativeScale b (σ i) (freq i) ^ (p i)

def baseline (σ p : ℕ → ℝ) (i : ℕ) := log 4 + (1/p i)*log 8 + log (σ i)

theorem exists_baseline_le_add_z (hb : 0 < b) (hs : ∀ i, 0 < σ i)
    (hp : ∀ i, 0 < p i) (he : ∀ᶠ i in atTop, IndexCondition b σ p i) :
    ∃ B : ℝ, 3 ≤ B ∧ ∀ i, baseline σ p i ≤ B + z b σ p i := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  let B := 3 + ∑ i ∈ Finset.range N, |baseline σ p i|
  have hB : 3 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨B,hB,fun i => ?_⟩
  have hk := freq_ge i
  have hz : 0 < z b σ p i := penalty_pos (hs i) (zero_lt_one.trans_le hk) (hp i) _
  by_cases h : i < N
  · have hh := Finset.single_le_sum (f := fun j => |baseline σ p j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr h)
    unfold B
    linarith [le_abs_self (baseline σ p i)]
  have hu := hN i (le_of_not_gt h)
  unfold IndexCondition at hu
  have hm : 1 ≤ relativeScale b (σ i) (freq i) := by
    by_contra! ha
    linarith [rpow_le_one (relative_pos (hs i) (zero_lt_one.trans_le hk) b).le ha.le (hp i).le]
  have hw : σ i ≤ 1 := ((one_le_div (hs i)).mp hm).trans
    (rpow_le_one_of_one_le_of_nonpos hk (by linarith))
  have hv : (1/p i)*log 8 ≤ z b σ p i := by
    rw [z,penalty,div_mul_eq_mul_div,one_mul]
    exact div_le_div_of_nonneg_right (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8)]) (hp i).le
  unfold baseline
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4),log_nonpos (hs i).le hw]

theorem low_price (hb : 0 < b) (hl : 1 ≤ L) (hr : 0 < ρ) (hu : ρ < 1)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, p i ≤ 1) (hs : ∀ i, 0 < σ i)
    (hg : Hyper g b L) {B : ℝ} (hc : 3 ≤ B) (hB : ∀ i, baseline σ p i ≤ B + z b σ p i)
    {n : ℕ} (hn : 0 < n) (i : ℕ) (hi : i < sobolevCut b n) :
    let c := B + log n + (L+2)*z b σ p i + price ρ/2
    0 ≤ c ∧ e (-c) ≤ comparisonMass (scaleLaw (law (p i)) (σ i)) ρ (√(n:ℝ)) (g i) := by
  intro c
  have h₀ : 1 ≤ (n:ℝ) := by exact_mod_cast show 1 ≤ n from hn
  have hx := zero_lt_one.trans_le h₀
  have hk := zero_lt_one.trans_le (freq_ge i)
  have hz : 0 < z b σ p i := penalty_pos (hs i) hk (hp i) _
  have hm := price_pos hr hu
  have hL := log_nonneg h₀
  have hl' : 0 < L := by linarith
  have hC : 0 < B := by linarith
  refine ⟨by unfold c;positivity,?_⟩
  have he : freq i ≤ effective b 0 n := by
    have hi' : freq i ≤ (sobolevCut b n:ℝ) := by
      simpa [freq] using (Nat.cast_le (α := ℝ)).mpr (show i+1 ≤ sobolevCut b n from hi)
    refine hi'.trans ?_
    simp only [sobolevCut,effective,mul_zero,add_zero]
    exact Nat.floor_le (by positivity)
  have hw : 1/√(n:ℝ) ≤ powerScale b (freq i) := by
    rw [powerScale,rpow_neg hk.le,one_div,inv_le_inv₀ (by positivity) (by positivity)]
    have hh := effective_rpow_eq_sqrt hb (le_refl 0) hx
    rw [add_zero] at hh
    rw [← hh]
    exact rpow_le_rpow hk.le he (by positivity)
  have hmi := e_le (hp i) (hq i) (hs i) hk hx hl (hg i) hw
  have hd (u) (hh : u ∈ Icc (g i/σ i) (g i/σ i+1/(√(n:ℝ)*σ i))) :
      (σ i*u-g i)^2 ≤ (1/√(n:ℝ))^2 := by
    have hi' := hs i
    have h₁ := (div_le_iff₀ hi').mp hh.1
    have h₂ := mul_le_mul_of_nonneg_left hh.2 hi'.le
    rw [mul_add,mul_div_cancel₀ _ hi'.ne',show σ i*(1/(√(n:ℝ)*σ i)) =
        1/√(n:ℝ) by field_simp] at h₂
    exact pow_le_pow_left₀ (by nlinarith) (by linarith) _
  refine le_trans (e_mono (neg_le_neg ?_)) (coordinate_interval_le hr hu hmi hd)
  rw [show price ρ/2*√(n:ℝ)^2*(1/√(n:ℝ))^2 = price ρ/2 by field_simp]
  have hh := hB i
  unfold baseline z at hh
  unfold intervalPrice c z
  linarith [log_le_log (sqrt_pos.mpr hx) (sqrt_le_self_iff.mpr (Or.inr h₀))]

end NonparametricBayes.TemperedPosterior
