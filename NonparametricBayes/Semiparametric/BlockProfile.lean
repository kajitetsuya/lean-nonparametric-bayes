/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.UniformDilations

/-! # Dilation bounds for squared coefficients
GV (2017), Theorem 12.17(iv), pp. 386–387. Includes the case of zero smoothness without assuming square summability.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.WhiteNoise

open scoped Topology

theorem profile_square_eq (x y : ℝ) (hx : 0 < x) (q : ℝ) :
    (x^(-q-1/2)*y)^2 = x^(-2*q)*y^2/x := by
  rw [mul_pow,← rpow_mul_natCast hx.le,show (-q-1/2)*(↑(2:ℕ):ℝ) = -2*q-1 by
    push_cast;ring,rpow_sub_one hx.ne']
  ring

theorem profile_compress_le {x y a b k q : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hk : 0 < k) (hky : k*x ≤ 2*y) (hq : 0 ≤ q)
    (hb : 0 ≤ b) (h : b ≤ 4*a) :
    k*(y^(-q-1/2)*b)^2 ≤ 32*(x^(-q-1/2)*a)^2 := by
  have hy := hx.trans_le hxy
  rw [profile_square_eq y b hy,profile_square_eq x a hx]
  have hu : y^(-2*q) ≤ x^(-2*q) :=
    Real.rpow_le_rpow_of_nonpos hx hxy (by linarith)
  have ht := mul_le_mul hu (pow_le_pow_left₀ hb h 2) (sq_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht hy.le) hk.le).trans ?_
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ hy hx]
  nlinarith only [mul_le_mul_of_nonneg_right hky
    (show 0 ≤ x^(-2*q)*a^2 by positivity)]

def compressed (c : ℕ → ℝ) (C : ℝ) :=
  ∀ k : ℕ, 0 < k → ∀ᶠ i : ℕ in atTop, ∀ s ∈ Finset.range k, k*c (k*i+s)^2 ≤ C*c i^2

theorem compressed_of_profile {c : ℕ → ℝ} {D U q : ℝ} {S : ℝ → ℝ}
    (hm : Measurable S) (hs : slowReal S) (hp : ∀ x, 0 < x → 0 < S x)
    (hq : 0 ≤ q) (hd : 0 < D) (hu : 0 < U)
    (h : ∀ᶠ i in atTop, D*profile q S i ≤ |c i| ∧ |c i| ≤ U*profile q S i) :
    compressed c (32*U^2/D^2) := by
  intro k hk
  rw [eventually_all_finset]
  intro s hs'
  have ht : Tendsto (fun i => k*i+s) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun i => (Nat.le_mul_of_pos_left i hk).trans
      (Nat.le_add_right _ s)) tendsto_id
  filter_upwards [h,ht.eventually h,eventually_slow_blocks_le hm hs hp hk (Finset.mem_range.mp hs'),
    eventually_ge_atTop 1] with i hi hj he hi'
  have hx : (i:ℝ)+1 ≤ (↑(k*i+s:ℕ):ℝ)+1 := by
    exact_mod_cast (show i+1 ≤ k*i+s+1 from Nat.succ_le_succ
      ((Nat.le_mul_of_pos_left i hk).trans (Nat.le_add_right _ s)))
  have hky : (k:ℝ)*(i+1) ≤ 2*((↑(k*i+s:ℕ):ℝ)+1) := by
    push_cast
    nlinarith [show (1:ℝ) ≤ i by exact_mod_cast hi']
  have hc : (k:ℝ)*profile q S (k*i+s)^2 ≤ 32*profile q S i^2 :=
    profile_compress_le (by positivity) hx (by positivity) hky hq
      (hp _ (by positivity)).le he
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hj.2 2
  have h₂ := pow_le_pow_left₀ (mul_pos hd (profile_positive hp q i)).le hi.1 2
  rw [sq_abs,mul_pow] at h₁
  rw [sq_abs,mul_pow] at h₂
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (k:ℝ)*D^2 by positivity),
    mul_le_mul_of_nonneg_left hc (show 0 ≤ U^2*D^2 by positivity),
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg U)]

end NonparametricBayes.WhiteNoise
