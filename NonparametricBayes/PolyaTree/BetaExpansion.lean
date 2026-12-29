/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.RootExpansion
public import NonparametricBayes.PolyaTree.GammaCountCoupling

/-! # Normalized gamma split on common uniforms
Castillo (2017), Theorem 3, pp. 2080–2081. This is a
deterministic-sequence statement at one fixed node.
The probability law of the coupling is handled separately.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Real Topology NNReal
namespace NonparametricBayes

theorem rootExpansion_countDraw_div {k : ℕ → ℕ} {p : ℝ} (hp : 0 < p)
    (hk : Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 p))
    (a : ℝ≥0) {z : ℝ × ℝ} (hz : z.2 ∈ Ioo (0:ℝ) 1) :
    RootExpansion (fun n => countDraw (k n) z/n)
      (fun n => ((a:ℝ)+k n)/n) p (√p*normalCoordinate z) := by
  constructor
  · have ht := (tendsto_const_nhds (x := (a:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [add_div,zero_add] using ht.add hk
  refine (tendsto_countDraw hp hk a hz).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [← sub_div,div_eq_iff (by positivity : √(n:ℝ) ≠ 0),mul_right_comm,
    ← pow_two,Real.sq_sqrt (Nat.cast_nonneg _),mul_div_cancel₀ _ (by positivity)]

def splitLimit (p q x y : ℝ) :=
  (√p*x*q-p*(√q*y))/((p+q)*(p+q))

theorem rootExpansion_countDraw_div_countDraw {i j : ℕ → ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hi : Tendsto (fun n => (i n:ℝ)/n) atTop (𝓝 p))
    (hj : Tendsto (fun n => (j n:ℝ)/n) atTop (𝓝 q))
    (a b : ℝ≥0) {x y : ℝ × ℝ} (hx : x.2 ∈ Ioo (0:ℝ) 1) (hy : y.2 ∈ Ioo (0:ℝ) 1) :
    RootExpansion (fun n => countDraw (i n) x/(countDraw (i n) x+countDraw (j n) y))
      (fun n => ((a:ℝ)+i n)/(((a:ℝ)+i n)+(b+j n:ℝ))) (p/(p+q))
      (splitLimit p q (normalCoordinate x) (normalCoordinate y)) := by
  have h₁ := rootExpansion_countDraw_div hp hi a hx
  have h₂ := rootExpansion_countDraw_div hq hj b hy
  have h := h₁.div (h₁.add h₂) (by positivity)
  have he : (√p*normalCoordinate x*(p+q)-p*(√p*normalCoordinate x+√q*normalCoordinate y)) /
      ((p+q)*(p+q)) = splitLimit p q (normalCoordinate x) (normalCoordinate y) := by
    unfold splitLimit
    ring
  rw [he] at h
  constructor
  · refine h.1.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [← add_div,div_div_div_cancel_right₀ (by positivity : (n:ℝ) ≠ 0)]
  refine h.2.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp only [← add_div,div_div_div_cancel_right₀ (by positivity : (n:ℝ) ≠ 0)]

end NonparametricBayes
