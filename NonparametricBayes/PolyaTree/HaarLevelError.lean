/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.SpikeTreeRate
public import NonparametricBayes.PolyaTree.HaarScale
public import NonparametricBayes.PolyaTree.EmpiricalHaar

/-! # Haar errors at each level of a tree
Castillo and Mismer, arXiv:1911.12106v2, Theorem 5 and proof of Theorem 3, pp. 21–24 of the PDF. If the splits at levels j ≤ k have errors of order √(2^j x_j/n) with nondecreasing x_j, the Haar coefficients at level k have errors of order √(x_k/n).
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes

variable {P : Measure (ℕ → Bool)} [IsProbabilityMeasure P] {α c C : ℝ}

/-- The constant in the bound for scaled Haar coefficients. -/
def haarConstant (α C K : ℝ) : ℝ := 2*C*(3*K)*exp (2*(C/(1-(2:ℝ)^(-α))+K+1))+2*C*K

theorem flow_haar_eq {q u : List Bool → ℝ} (h : BinaryFlow q u) (l : List Bool) :
    haarMass q l = (√2)^l.length*(q l*(2*u l-1)) := by
  obtain ⟨_,_,h₁,h₂⟩ := h.2 l
  rw [haarMass,h₁,h₂]
  ring

theorem root_partial_le {x : ℕ → ℝ} (hx : Monotone x) (h₀ : 0 ≤ x 0) {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    ∑ j ∈ Finset.range k, √(2^j*(x j*a)) ≤ 3*√(2^k*(x k*a)) := by
  have h₁ (j) (hj : j ∈ Finset.range k) : √(2^j*(x j*a)) ≤ √(x k*a)*√(2^j:ℝ) := by
    rw [← sqrt_mul (mul_nonneg (h₀.trans (hx k.zero_le)) ha)]
    refine sqrt_le_sqrt ?_
    have h₂ := mul_le_mul_of_nonneg_right (hx (Finset.mem_range.mp hj).le) ha
    have h₃ : (0:ℝ) < 2^j := by positivity
    nlinarith
  refine (Finset.sum_le_sum h₁).trans ?_
  rw [← Finset.mul_sum,sqrt_mul (by positivity : (0:ℝ) ≤ 2^k)]
  exact (mul_le_mul_of_nonneg_left (root_sum_le k) (sqrt_nonneg _)).trans_eq (by ring)

/-- Accurate splits up to a level give accurate Haar coefficients at that level. -/
theorem RegularPathTruth.sqrt_le_haarConstant (h : RegularPathTruth P α c C) (hα : 0 < α)
    (hC : 0 ≤ C) {q u : List Bool → ℝ}
    (hq : BinaryFlow q u) {K : ℝ} (hK : 0 ≤ K) {n : ℕ} (hn : 0 < n) {x : ℕ → ℝ} (hx : Monotone x) (h₀ : 0 ≤ x 0)
    (l : List Bool) (h₁ : ∀ j : List Bool, j.length ≤ l.length → |u j-binaryTransition P j| ≤ K*√(2^j.length*(x j.length*(n:ℝ)⁻¹)))
    (h₂ : 3*√(2^l.length*(x l.length*(n:ℝ)⁻¹)) ≤ 1) :
    √n*|haarMass q l-haarMass (binaryMass P) l| ≤ haarConstant α C K*√(x l.length) := by
  let k := l.length
  let b := (2:ℝ)^(-α)
  obtain ⟨hb₀,hb₁⟩ : b ∈ Ioo (0:ℝ) 1 := dyadic_decay_mem_Ioo hα
  have hb : 0 < 1-b := by linarith
  have hn₀ : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hP := binaryFlow_binaryMass P
  let v := √(2^k*(x k*(n:ℝ)⁻¹))
  let d := fun j => C*b^j
  let e := fun j => if j ≤ k then K*√(2^j*(x j*(n:ℝ)⁻¹)) else 1
  have hd (j : ℕ) : 0 ≤ d j := by positivity
  have he (j : ℕ) : 0 ≤ e j := by
    simp only [e]
    split <;> positivity
  have h₃ : ∑ j ∈ Finset.range k, d j ≤ C/(1-b) := by
    rw [← Finset.mul_sum,div_eq_mul_one_div,one_div,← tsum_geometric_of_lt_one hb₀.le hb₁]
    exact mul_le_mul_of_nonneg_left
      ((summable_geometric_of_lt_one hb₀.le hb₁).sum_le_tsum _ fun j _ => by positivity) hC
  have h₄ : ∑ j ∈ Finset.range k, e j ≤ 3*K*v := by
    have h₅ (j) (hj : j ∈ Finset.range k) : e j = K*√(2^j*(x j*(n:ℝ)⁻¹)) := ite_eq_left (Finset.mem_range.mp hj).le
    rw [Finset.sum_congr rfl h₅,← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (root_partial_le hx h₀ (by positivity) k) hK).trans_eq
        (by ring)
  have h₅ := hP.uniform_le hq (C := C) (d := d) (e := e) hC
    (fun l => by rw [mul_comm]; exact (h l).1.2) hd he (fun l => (h l).2) (fun j => by
      simp only [e]
      split
      · next hj => exact h₁ j hj
      · have h₆ := (hP.2 j).2.1
        have h₇ := (hq.2 j).2.1
        exact abs_le.mpr ⟨by linarith [h₆.2,h₇.1],by linarith [h₆.1,h₇.2]⟩) l
  have hv : 0 ≤ v := sqrt_nonneg _
  have h₆ : 0 ≤ ∑ j ∈ Finset.range k, e j := Finset.sum_nonneg fun j _ => he j
  let E := exp (2*(C/(1-b)+K+1))
  have h₇ : |2^k*q l-2^k*binaryMass P l| ≤ 2*C*(3*K*v)*E := by
    refine h₅.trans (mul_le_mul (mul_le_mul_of_nonneg_left h₄ (by positivity)) (exp_le_exp.mpr ?_) (exp_pos _).le (by positivity))
    rw [← Finset.mul_sum,Finset.sum_add_distrib]
    have h₈ : 3*K*v ≤ K := by
      have h := mul_le_mul_of_nonneg_left h₂ hK
      change K*(3*v) ≤ K*1 at h
      linarith
    change 2*(∑ j ∈ Finset.range k, d j+∑ j ∈ Finset.range k, e j) ≤ _
    linarith
  have h₈ : |u l-binaryTransition P l| ≤ K*v := h₁ l le_rfl
  have h₉ : |2^k*(q l*(2*u l-1)-binaryMass P l*(2*binaryTransition P l-1))| ≤ (2*C*(3*K)*E+2*C*K)*v := by
    have ha : 2^k*(q l*(2*u l-1)-binaryMass P l*(2*binaryTransition P l-1)) =
        (2^k*q l-2^k*binaryMass P l)*(2*u l-1)+binaryMass P l*2^k*(2*(u l-binaryTransition P l)) := by ring
    have hu := (hq.2 l).2.1
    have h₁₀ : |2*u l-1| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
    have h₁₁ : 0 ≤ binaryMass P l*2^k := mul_nonneg measureReal_nonneg (by positivity)
    rw [ha]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul (binaryMass P l*2^k),abs_mul 2,abs_of_nonneg h₁₁,abs_of_pos (two_pos (α := ℝ))]
    have h₁₂ := mul_le_mul h₇ h₁₀ (abs_nonneg _) (by positivity)
    have h₁₃ := mul_le_mul (h l).1.2 (mul_le_mul_of_nonneg_left h₈ two_pos.le) (by positivity) hC
    refine (add_le_add h₁₂ h₁₃).trans_eq ?_
    ring
  have hs : (√2)^k*(√2)^k = 2^k := by rw [← mul_pow,mul_self_sqrt two_pos.le]
  have hs₀ : 0 < (√2:ℝ)^k := by positivity
  have hv₁ : √n*v = (√2)^k*√(x k) := by
    have h₁₀ : (√2)^k = √(2^k:ℝ) := by rw [← hs,sqrt_mul_self hs₀.le]
    simp only [v]
    rw [h₁₀,← sqrt_mul hn₀.le,← sqrt_mul (by positivity)]
    congr 1
    field_simp
  rw [flow_haar_eq hq,flow_haar_eq hP,← mul_sub,abs_mul,abs_of_pos hs₀]
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^k)] at h₉
  refine le_of_mul_le_mul_left ?_ hs₀
  calc _ = √n*(2^k*|q l*(2*u l-1)-binaryMass P l*(2*binaryTransition P l-1)|) := by
        rw [← hs]
        ring
    _ ≤ √n*((2*C*(3*K)*E+2*C*K)*v) := mul_le_mul_of_nonneg_left h₉ (sqrt_nonneg _)
    _ = (2*C*(3*K)*E+2*C*K)*(√n*v) := by ring
    _ = _ := by
        rw [hv₁]
        simp only [haarConstant,E]
        ring

end NonparametricBayes
