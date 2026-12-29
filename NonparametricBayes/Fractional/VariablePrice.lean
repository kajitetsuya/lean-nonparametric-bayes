/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.VariableBudget
public import NonparametricBayes.Fractional.FractionalSequence

/-! # Prefix costs with component-specific powers
Agapiou, Castillo, and Egels, arXiv:2606.20480v2, Theorem 3, (16), and (17), PDF pp. 7–8. Only the eventual
ratio bound and the partial sum of penalties enter the result.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.TemperedPosterior

open HeavyTailedSeries
open scoped Topology
attribute [local instance] isProbabilityMeasure_scaleLaw

variable {b L B A ρ η : ℝ} {p σ g : ℕ → ℝ}

/-- The coordinate laws with their own powers `p i` and scales `σ i`. -/
def varying (σ p : ℕ → ℝ) (i : ℕ) := scaleLaw (law (p i)) (σ i)

theorem isProbabilityMeasure_varying (σ : ℕ → ℝ) (hp : ∀ i, 0 < p i) (i) :
    IsProbabilityMeasure (varying σ p i) := by
  have := isProbabilityMeasure_law (hp i)
  exact isProbabilityMeasure_scaleLaw _ _

def prefixBudget (b L B A ρ : ℝ) :=
  B+1+price ρ/2+(L+2)*A + price ρ*(1+L^2)*2^(2*b)/(2*b)

theorem variance_le (_hb : 0 < b) (_hl : 1 ≤ L) (hg : Hyper g b L)
    (hs : ∀ i, 0 < σ i) (hp : ∀ i, 0 < p i) (i : ℕ) (hi : IndexCondition b σ p i) :
    (σ i)^2*(64:ℝ)^(1/p i)+(g i)^2 ≤ (1+L^2)*freq i^(-(2*b)-1) := by
  have hx := zero_lt_one.trans_le (freq_ge i)
  have he := scaled_variance_le hx (hs i) (hp i) hi
  have hu := pow_le_pow_left₀ (abs_nonneg _) (hg i) 2
  rw [sq_abs,mul_pow,powerScale,← rpow_mul_natCast hx.le,
    show -(1/2+b)*((2:ℕ):ℝ) = -(2*b)-1 by push_cast;ring] at hu
  rw [add_mul,one_mul]
  exact add_le_add he hu

theorem effective_rpow_eq_effective (hb : 0 < b) {n : ℕ} (hn : 0 < n) :
    (n:ℝ)*effective b 0 n^(-(2*b)) = effective b 0 n := by
  simpa [dimension,complexity] using (balance_power_eq hb (le_refl b) zero_lt_one
    (by positivity : 0 < (n:ℝ))).symm

theorem pays_varying (hb : 0 < b) (hl : 1 ≤ L) (hr : 0 < ρ) (hu : ρ < 1)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, p i ≤ 1) (hs : ∀ i, 0 < σ i)
    (hg : Hyper g b L) (hc : 3 ≤ B) (hB : ∀ i, baseline σ p i ≤ B+z b σ p i)
    {n : ℕ} (hn : 0 < n) (hx : 1 ≤ log n) (he : 1 ≤ η) (ha : 0 ≤ A)
    (ht : ∀ i ≥ sobolevCut b n, IndexCondition b σ p i)
    (hz : (∑ i ∈ Finset.range (sobolevCut b n), z b σ p i) ≤
      A*(sobolevCut b n:ℝ)*(log n)^η) :
    Pays (varying σ p) ρ n g (prefixBudget b L B A ρ * (effective b 0 n * (log n)^η)) := by
  let x := effective b 0 n
  let J := sobolevCut b n
  have hj : J = ⌊x⌋₊ := by simp [J,x,sobolevCut,effective]
  have h₁ : 1 ≤ x := (effective_bounds hb (le_refl 0)
    (by exact_mod_cast show 1 ≤ n from hn : 1 ≤ (n:ℝ))).1
  have hj₁ : 1 ≤ J := by rw [hj];exact Nat.le_floor (by simpa using h₁)
  have hj₂ : (J:ℝ) ≤ x := by rw [hj];exact Nat.floor_le (by linarith)
  have hj₃ : x ≤ 2*J := by
    have h : 1 ≤ (J:ℝ) := by exact_mod_cast hj₁
    have hi : x < (J:ℝ)+1 := by rw [hj];exact Nat.lt_floor_add_one _
    linarith
  have hL := zero_lt_one.trans_le hx
  have hp' := price_pos hr hu
  have hm : ∀ i, IsProbabilityMeasure (law (p i)) := fun i => isProbabilityMeasure_law (hp i)
  let c := fun i => B+log n+(L+2)*z b σ p i+price ρ/2
  have hsum : (∑ i ∈ Finset.range J, c i) ≤
      (B+1+price ρ/2+(L+2)*A)*(x*(log n)^η) := by
    unfold c
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
      Finset.sum_const,Finset.card_range,nsmul_eq_mul,nsmul_eq_mul]
    have h₂ : log n ≤ (log n)^η := by simpa using rpow_le_rpow_of_exponent_le hx he
    have h₃ : (J:ℝ) ≤ x*(log n)^η := hj₂.trans (le_mul_of_one_le_right
      (by linarith) (hx.trans h₂))
    have h₄ := mul_le_mul hj₂ h₂ hL.le (by linarith)
    have h₅ := mul_le_mul_of_nonneg_left hz (by linarith : 0 ≤ L+2)
    have h₆ := mul_le_mul_of_nonneg_right hj₂ (by positivity : 0 ≤ (L+2)*A*(log n)^η)
    unfold J at *
    linarith [mul_le_mul_of_nonneg_left h₃ (by linarith : 0 ≤ B+price ρ/2)]
  have hpaid := pays_scaleLaw (J := J) (H := fun i => law (p i))
    (v := fun i => (64:ℝ)^(1/p i)) (σ := σ) (g := g) (h := c) hj₁ hr hu hb
    (by positivity : 0 ≤ 1+L^2) (low_price hb hl hr hu hp hq hs hg hc hB hn)
    hsum (fun i hi =>
      ⟨by positivity,moment_le_ofReal_rpow (hp i),variance_le hb hl hg hs hp i (ht i hi)⟩)
  intro j
  refine le_trans (e_mono (neg_le_neg ?_)) (hpaid j)
  have hx' := zero_lt_one.trans_le h₁
  have hJ : 0 < (J:ℝ) := by exact_mod_cast (show 0 < J from hj₁)
  have he₁ := rpow_le_rpow_of_nonpos (by positivity : 0 < x/2)
    (show x/2 ≤ J by linarith) (by linarith : -(2*b) ≤ 0)
  rw [div_rpow hx'.le (by norm_num),rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    div_inv_eq_mul] at he₁
  have he₂ : n*J^(-(2*b)) ≤ x*2^(2*b) := by
    refine (mul_le_mul_of_nonneg_left he₁ (Nat.cast_nonneg _)).trans_eq ?_
    rw [← mul_assoc,effective_rpow_eq_effective hb hn]
  have hh := he₂.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hx'.le (one_le_rpow hx (by linarith : 0 ≤ η))) (by positivity))
  unfold prefixBudget
  conv_rhs => rw [add_mul]
  have hu' : price ρ*n*(1+L^2)*(J^(-(2*b))/(2*b)) ≤
      price ρ*(1+L^2)*2^(2*b)/(2*b)*(x*(log n)^η) := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hh
      (by positivity : 0 ≤ price ρ*(1+L^2)/(2*b))).trans_eq (by ring))
    exact le_of_eq (by ring)
  exact add_le_add le_rfl hu'

end NonparametricBayes.TemperedPosterior
