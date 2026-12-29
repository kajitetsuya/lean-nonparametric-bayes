/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.EmpiricalProjection
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # One contraction for the square class and the data maximum
Ray and van der Vaart, EJS 15 (2021), Theorem 1, p. 2225 and Lemma 2, p. 2232. Only the sampling second moment is needed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LaplaceTransform

open BridgeLimit
open scoped Topology

def width (k : ℕ) : ℝ := k+1
def clip (k : ℕ) (y : ℝ) := min |y| (width k)
def clipped (k : ℕ) (y : ℝ) := clip k y ^ 2 / (2*width k)
def excess (k : ℕ) (y : ℝ) := max (y^2 - width k ^ 2) 0

theorem width_pos (k : ℕ) : 0 < width k := by unfold width; positivity

theorem clip_nonneg (k : ℕ) (y : ℝ) : 0 ≤ clip k y :=
  le_min (abs_nonneg _) (width_pos k).le

theorem clipped_zero (k : ℕ) : clipped k 0 = 0 := by
  simp [clipped,clip,min_eq_left (width_pos k).le]

theorem abs_clipped_le_abs_sub (k : ℕ) (x y : ℝ) : |clipped k x-clipped k y| ≤ |x-y| := by
  have hc : |clip k x-clip k y| ≤ |x-y| := by
    refine le_trans ?_ (abs_abs_sub_abs_le_abs_sub x y)
    unfold clip
    have he := abs_le.mp (le_refl (abs (|x| - |y|)))
    have hn := abs_nonneg (|x|-|y|)
    rw [min_def,min_def]
    split_ifs <;> exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h₀ := width_pos k
  unfold clipped
  rw [← sub_div,abs_div,sq_sub_sq,abs_mul,abs_of_pos (by positivity : 0 < 2*width k),
    div_le_iff₀ (by positivity),abs_of_nonneg (add_nonneg (clip_nonneg k x) (clip_nonneg k y))]
  rw [mul_comm |x-y|]
  have hx : clip k x ≤ width k := min_le_right _ _
  have hy : clip k y ≤ width k := min_le_right _ _
  exact mul_le_mul (by linarith) hc (abs_nonneg _) (by positivity)

theorem sq_sub_two_nonneg_and_sq_le_excess (k : ℕ) {x y : ℝ} (h : |x| ≤ y) :
    0 ≤ x^2-2*width k*clipped k x ∧ x^2-2*width k*clipped k x ≤ excess k y := by
  have hk := width_pos k
  rw [clipped,mul_div_cancel₀ _ (by positivity : 2*width k ≠ 0)]
  unfold clip excess
  rcases le_total |x| (width k) with hx|hx
  · rw [min_eq_left hx,sq_abs,sub_self];exact ⟨le_rfl,le_max_right _ _⟩
  rw [min_eq_right hx]
  exact ⟨by nlinarith [sq_abs x],le_max_of_le_left (by nlinarith [sq_abs x])⟩

variable {X : Type*} [MeasurableSpace X] {G : X → ℝ} {P : Measure X}

theorem excess_measurable (hm : Measurable G) (k : ℕ) :
    Measurable (excess k ∘ G) := by unfold excess; fun_prop

theorem excess_le (k : ℕ) (y : ℝ) : excess k y ≤ y^2 :=
  max_le (sub_le_self _ (sq_nonneg _)) (sq_nonneg _)

theorem excess_integrable (hm : Measurable G) (hi : Integrable (fun x => G x ^ 2) P)
    (k : ℕ) : Integrable (excess k ∘ G) P := by
  refine hi.mono' (excess_measurable hm k).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Function.comp_apply,Real.norm_of_nonneg (show 0 ≤ excess k (G x) from le_max_right _ _)]
  exact excess_le _ _

theorem tendsto_integral_excess (hm : Measurable G) (hi : Integrable (fun x => G x ^ 2) P) :
    Tendsto (fun k => ∫ x, excess k (G x) ∂P) atTop (𝓝 0) := by
  have ht := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun k x => excess k (G x)) (f := fun _ => 0) (fun x => G x^2)
    (fun k => (excess_measurable hm k).aestronglyMeasurable) hi
  rw [integral_zero] at ht
  apply ht
  · intro k
    filter_upwards with x
    rw [Real.norm_of_nonneg (show 0 ≤ excess k (G x) from le_max_right _ _)]
    exact excess_le _ _
  filter_upwards with x
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |G x|)] with k hk
  unfold excess width
  exact (max_eq_right (by nlinarith [sq_abs (G x),abs_nonneg (G x)])).symm

end NonparametricBayes.LaplaceTransform
