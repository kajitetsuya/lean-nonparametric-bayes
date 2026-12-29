/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.DilationSets

/-! # Lower bounds for integer samples of a slowly varying function
GV (2017), Theorem 12.17(iv), p. 386. Borel measurability and the pointwise fixed-dilation definition suffice. The proof uses a common point in two scaled intervals.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.WhiteNoise

open scoped Topology

theorem good_ratio_le {S : ℝ → ℝ} {x y C : ℝ} (hy : 0 < y)
    (h₁ : y ≤ x) (h₂ : x ≤ 3*y) (hx : 0 < S x) (hs : 0 < S y) (hc : 1 < C)
    (hb : volume (bad S x ((C-1)/(C+1))) + volume (bad S y ((C-1)/(C+1))) < 1) :
    (S x)⁻¹ ≤ C*(S y)⁻¹ := by
  let u := x/y
  have hu : 1 ≤ u := (one_le_div hy).mpr h₁
  have hv : u ≤ 3 := (div_le_iff₀ hy).mpr h₂
  obtain ⟨a,ha,hb₁,hb₂⟩ := exists_simultaneous_good hu hb
  have ha₁ : a ∈ Icc (1:ℝ) 6 := ⟨ha.1,by linarith [ha.2]⟩
  have ha₂ : u*a ∈ Icc (1:ℝ) 6 := by
    obtain ⟨hl,hr⟩ := ha
    constructor <;> nlinarith
  have h₃ := abs_lt.mp (show |S (a*x)/S x-1| < (C-1)/(C+1) from
    lt_of_not_ge fun h => hb₁ ⟨h,ha₁⟩)
  have h₄ := abs_lt.mp (show |S (u*a*y)/S y-1| < (C-1)/(C+1) from
    lt_of_not_ge fun h => hb₂ ⟨h,ha₂⟩)
  rw [show u*a*y = a*x by unfold u;field_simp] at h₄
  have hl := (lt_div_iff₀ hs).mp (show 1-(C-1)/(C+1) < S (a*x)/S y by linarith [h₄.1])
  have hr := (div_lt_iff₀ hx).mp (show S (a*x)/S x < 1+(C-1)/(C+1) by linarith [h₃.2])
  have hh := hl.trans hr
  have hcp : 0 < C+1 := by linarith
  field_simp at hh ⊢
  nlinarith

theorem exists_sampled_subpower {S : ℝ → ℝ} (hm : Measurable S) (hs : slowReal S)
    (hp : ∀ x, 0 < x → 0 < S x) {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → (S n)⁻¹ ≤ C*(n:ℝ)^δ := by
  have hc := one_lt_rpow one_lt_two hd
  have he : 0 < ((2:ℝ)^δ-1)/(2^δ+1) := div_pos (by linarith) (by positivity)
  have ht : Tendsto (fun n : ℕ => n/2) atTop atTop :=
    tendsto_atTop.2 fun i => (eventually_ge_atTop (i*2)).mono fun n hn => by omega
  have hx := tendsto_natCast_atTop_atTop (R := ℝ)
  have hh :=
      (tendsto_measure_volume_bad hm hs hx he).add
        (tendsto_measure_volume_bad hm hs (hx.comp ht) he)
  rw [zero_add] at hh
  refine exists_dyadic_growth (A := fun n => (S n)⁻¹) hd ?_
  filter_upwards [hh.eventually (gt_mem_nhds zero_lt_one),eventually_ge_atTop 2] with n hn hn'
  have hy : 0 < ((n/2:ℕ):ℝ) := by exact_mod_cast (show 0 < n/2 by omega)
  exact good_ratio_le hy (by exact_mod_cast (show n/2 ≤ n by omega))
    (by exact_mod_cast (show n ≤ 3*(n/2) by omega))
    (hp n (by positivity)) (hp _ hy) hc hn

end NonparametricBayes.WhiteNoise
