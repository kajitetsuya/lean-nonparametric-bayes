/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.BoundaryRisk

/-! # Failure of the product-lattice oracle inequalities
Han, arXiv:1704.07513v3, Theorem 2.3, (2.9)–(2.11), PDF pp. 7–8. The same models,
truth, complexity schedule, and priors work simultaneously for all
fixed multipliers. One may take A ≥ 640 with the displayed tests.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LatticeCounterexample

open scoped Topology

/-- The block length `⌈exp n⌉`. -/
def width (n : ℕ) := ⌈exp (n:ℝ)⌉₊

/-- The complexity price `A * √n`. -/
def tariff (A : ℝ) (n : ℕ) := A*√(n:ℝ)

/-- The squared radius assigned to the model with label `m`. -/
def squared (A : ℝ) (n : ℕ) (m : Label) := price (tariff A n) m / n

theorem width_bounds (n : ℕ) :
    0 < width n ∧ n < width n ∧ exp (n:ℝ) ≤ width n := by
  have he : exp (n:ℝ) ≤ width n := Nat.le_ceil _
  have hu : (n:ℝ) < width n := by linarith [add_one_le_exp (n:ℝ)]
  have hh : n < width n := by exact_mod_cast hu
  exact ⟨by omega,hh,he⟩

theorem tariff_ge {A : ℝ} (hA : 640 ≤ A) {n : ℕ} (hn : 0 < n) :
    640 ≤ tariff A n := by
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast show 1 ≤ n from hn
  have hs : 1 ≤ √(n:ℝ) := by simpa using sqrt_le_sqrt h
  exact hA.trans (le_mul_of_one_le_right (by linarith) hs)

theorem squared_info (A : ℝ) {n : ℕ} (hn : 0 < n) (m) :
    n * squared A n m = price (tariff A n) m := by
  rw [squared,mul_div_cancel₀ _ (by positivity)]

theorem squared_oracle (A : ℝ) (n : ℕ) : squared A n 0 = (2*A)/√(n:ℝ) := by
  by_cases hn : n = 0
  · simp [squared,hn]
  have hp : 0 < (n:ℝ) := by positivity
  simp only [squared,price,size,Prod.fst_zero,Prod.snd_zero,Nat.cast_zero,zero_add,tariff]
  field_simp
  nlinarith [congrArg (fun u => A*u) (sq_sqrt hp.le)]

theorem oracle_limits {A : ℝ} (hA : 0 < A) :
    Tendsto (fun n => squared A n 0) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => n*squared A n 0) atTop atTop := by
  have hs : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  constructor
  · simp_rw [squared_oracle]
    exact tendsto_const_nhds.div_atTop hs
  refine (hs.const_mul_atTop (by positivity : 0 < 2*A)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [squared_info A hn]
  simp [price,size,tariff]
  ring

theorem oracle_inequality_counterexample {A C D : ℝ} (hA : 640 ≤ A) (hC : 0 < C) (hD : 0 < D)
    (E : ℝ) (m : Label) :
    ∀ᶠ n : ℕ in atTop,
      let N := width n
      let b := weight (tariff A n) N (heavy N)
      let P := sample N n 0
      let u := squared A n 0
      let rhs := D*exp (-(n*u/D))
      (rhs < ∫ x, (posterior b n x).real {f | C*u < (loss N f 0)^2} ∂P) ∧
      (rhs < ∫ x, (posterior b n x).real (model m)ᶜ ∂P) ∧
      (E*u < ∫ x, (loss N (center b n x) 0)^2 ∂P) := by
  obtain ⟨hz,hi⟩ := oracle_limits (by linarith : 0 < A)
  have ht : Tendsto (fun n : ℕ => D*exp (-(n*squared A n 0/D))) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_atTop_nhds_zero.comp (hi.atTop_div_const hD)).const_mul D
  filter_upwards [eventually_gt_atTop m.1,
    (hz.const_mul C).eventually (gt_mem_nhds (by norm_num : C*0 < 4)),
    (hz.const_mul E).eventually (gt_mem_nhds (by norm_num : E*0 < 1/9)),
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/3))] with n hm hc he hd
  have hn : 0 < n := by omega
  obtain ⟨hw,hb,hs⟩ := width_bounds n
  have hu : 0 ≤ C*squared A n 0 := by
    rw [squared_oracle]
    have : 0 < A := by linarith
    positivity
  obtain ⟨h₁,h₂,h₃⟩ := boundary_risk hw (by positivity) hs
    (by linarith [tariff_ge hA hn] : 2 ≤ tariff A n) m (hm.trans hb) ⟨hu,hc⟩
  exact ⟨lt_of_lt_of_le hd h₁,lt_of_lt_of_le hd h₂,lt_of_lt_of_le he h₃⟩

end NonparametricBayes.LatticeCounterexample
