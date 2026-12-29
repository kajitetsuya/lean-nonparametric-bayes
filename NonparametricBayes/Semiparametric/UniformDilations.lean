/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.RoughFunctional

/-! # Controlling slowly varying coefficients in fixed blocks
GV (2017), Theorem 12.17(iv), pp. 386–387. The constants are independent of block size, though the starting index may depend on it.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.WhiteNoise

open scoped Topology

variable {S : ℝ → ℝ} {q : ℝ} {k s : ℕ}

theorem eventually_slow_blocks_le (hm : Measurable S) (hs : slowReal S) (hp : ∀ x, 0 < x → 0 < S x)
    (hk : 0 < k) (hs' : s < k) :
    ∀ᶠ i : ℕ in atTop, S ((↑(k*i+s:ℕ):ℝ)+1) ≤ 4*S ((i:ℝ)+1) := by
  let x := fun i : ℕ => (k:ℝ)*((i:ℝ)+1)
  let y := fun i : ℕ => (↑(k*i+s:ℕ):ℝ)+1
  have hu : Tendsto (fun i : ℕ => (i:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_right one_pos.le) tendsto_natCast_atTop_atTop
  have hx : Tendsto x atTop atTop := hu.const_mul_atTop (by positivity)
  have hy : Tendsto y atTop atTop := by
    refine tendsto_atTop_mono (f := fun i : ℕ => (i:ℝ)+1) ?_ hu
    intro i
    unfold y
    exact add_le_add_left (by exact_mod_cast
      ((Nat.le_mul_of_pos_left i hk).trans (Nat.le_add_right _ s))) _
  have he : 0 < ((2:ℝ)-1)/(2+1) := by norm_num
  have hh := (tendsto_measure_volume_bad hm hs hx he).add (tendsto_measure_volume_bad hm hs hy he)
  rw [zero_add] at hh
  have h₀ := (hs k (by positivity)).comp hu
  filter_upwards [hh.eventually (gt_mem_nhds zero_lt_one),
    h₀.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2)),eventually_ge_atTop 1]
      with i hi hj hi'
  have hxy : y i ≤ x i := by
    unfold x y
    push_cast
    have h : (s:ℝ)+1 ≤ k := by exact_mod_cast hs'
    linarith
  have hyx : x i ≤ 2*y i := by
    unfold x y
    push_cast
    nlinarith [show (1:ℝ) ≤ i by exact_mod_cast hi']
  have hxp : 0 < S (x i) := hp _ (by unfold x;positivity)
  have hyp : 0 < S (y i) := hp _ (by unfold y;positivity)
  have h := good_ratio_le (show 0 < y i by unfold y;positivity) hxy
    (by linarith [show 0 < y i by unfold y;positivity]) hxp hyp one_lt_two hi
  field_simp at h
  change S (x i)/S ((i:ℝ)+1) < 2 at hj
  change S (y i) ≤ _
  linarith [(div_lt_iff₀ (hp ((i:ℝ)+1) (by positivity))).mp hj]

def profile (q : ℝ) (S : ℝ → ℝ) (i : ℕ) :=
  ((i:ℝ)+1)^(-q-1/2)*S ((i:ℝ)+1)

theorem profile_positive (hp : ∀ x, 0 < x → 0 < S x) (q : ℝ) (i : ℕ) :
    0 < profile q S i := mul_pos (by positivity) (hp _ (by positivity))

end NonparametricBayes.WhiteNoise
