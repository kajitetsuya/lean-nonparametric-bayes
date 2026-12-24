/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.TreeDensity

/-! # Density existence under bounded perturbations of level shapes
GV (2017), §3.7(v), p. 49. The estimates use any finite
nonempty alphabet and allow zero shapes on some children.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
namespace NonparametricBayes

theorem level_shape_bound {r K d a s : ℝ} (hr : 0 < r) (hK : 0 ≤ K) (hd : 1 ≤ d)
    (ha : 0 ≤ a) (hs : 0 < s) (has : a ≤ s) (hlo : d*(r-K) ≤ s) (hhi : a ≤ r+K) :
    d^2 * ((a+1)*a/(s*(s+1))) ≤ Real.exp (2*(d*(4*K+2))*r⁻¹) := by
  let c := d*(4*K+2)*r⁻¹
  have hd' : 0 < d := by linarith
  have hc : 0 ≤ c := by unfold c;positivity
  have h1 : d*a ≤ (1+c)*s ∧ d*(a+1) ≤ (1+c)*(s+1) := by
    rcases le_or_gt r (2*K) with h|h
    · have hc' : d ≤ c := by
        unfold c
        rw [← div_eq_mul_inv,le_div_iff₀ hr]
        exact mul_le_mul_of_nonneg_left (by linarith) hd'.le
      constructor <;> nlinarith
    have he : r/2 ≤ s := by
      have := le_mul_of_one_le_left (show 0 ≤ r-K by linarith) hd
      linarith
    have hc' : d*(2*K+1) ≤ c*s := by
      calc
        _ = c*(r/2) := by unfold c;field_simp;ring
        _ ≤ _ := mul_le_mul_of_nonneg_left he hc
    constructor <;> nlinarith
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have hh : (1+c)^2 ≤ Real.exp (2*(d*(4*K+2))*r⁻¹) := by
    rw [show 2*(d*(4*K+2))*r⁻¹ = c+c by unfold c;ring,Real.exp_add,← sq]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp c]) _
  calc
    _ = d*a * (d*(a+1)) := by ring
    _ ≤ (1+c)*s * ((1+c)*(s+1)) := mul_le_mul h1.1 h1.2 (by positivity) (by positivity)
    _ = (1+c)^2*(s*(s+1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hh (by positivity)

variable {A : Type*} [Fintype A] [Nonempty A]

theorem splitSecond_level {r K : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    {a : A → ℝ≥0} (ha : ∃ i, 0 < a i) (hc : ∀ j, |(a j:ℝ)-r| ≤ K) (i : A) :
    (Fintype.card A : ℝ≥0∞)^2 * splitSecond a i ≤
      ENNReal.ofReal (Real.exp (2*(Fintype.card A*(4*K+2))*r⁻¹)) := by
  have hs := Finset.sum_pos' (s := Finset.univ) (f := a)
    (fun _ _ => zero_le) (by obtain ⟨j,hj⟩ := ha; exact ⟨j,Finset.mem_univ _,hj⟩)
  have ht : 0 < ((∑ j, a j : ℝ≥0) : ℝ) := by exact_mod_cast hs
  have hl : (Fintype.card A:ℝ)*(r-K) ≤ ((∑ j, a j : ℝ≥0) : ℝ) := by
    have hh := Finset.sum_le_sum (s := Finset.univ) (f := fun _ => r-K)
      (g := fun j => (a j:ℝ)) (fun j _ => by linarith [(abs_le.mp (hc j)).1])
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,NNReal.coe_sum] using hh
  have hu : a i ≤ ∑ j, a j := Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i)
  have he := level_shape_bound hr hK (by exact_mod_cast Fintype.card_pos (α := A) :
      (1:ℝ) ≤ Fintype.card A) (NNReal.coe_nonneg (a i)) ht (by exact_mod_cast hu) hl
      (by linarith [(abs_le.mp (hc i)).2])
  have hne : ((∑ j, a j : ℝ≥0) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hs.ne'
  have hf : splitSecond a i ≠ ∞ := by
    unfold splitSecond
    rw [div_eq_mul_inv]
    exact ENNReal.mul_ne_top (by finiteness)
      (ENNReal.inv_ne_top.mpr (mul_ne_zero hne (by positivity)))
  apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (by finiteness) hf) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_natCast,splitSecond,ENNReal.toReal_div,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.one_ne_top,
    ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.one_ne_top]
  simpa only [ENNReal.coe_toReal,ENNReal.toReal_one] using he

theorem tree_density_of_shapes [MeasurableSpace A] [MeasurableSingletonClass A]
    {a : List A → A → ℝ≥0} (ha : ∀ l, ∃ i, 0 < a l i)
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hs : Summable (fun n => (r n)⁻¹))
    {K : ℝ} (hK : 0 ≤ K) (hc : ∀ l i, |(a l i:ℝ)-r l.length| ≤ K) :
    ∃ p : (List A → A → ℝ) → (ℕ → A) → ℝ≥0∞, Measurable (Function.uncurry p) ∧
      ∀ᵐ u ∂treePrior a, (uniformPaths A).withDensity (p u) = dirichletTree A u :=
  dirichletTree_density ha (b := fun n => 2*(Fintype.card A*(4*K+2))*(r n)⁻¹)
    (fun n => by have := hr n;positivity) (hs.mul_left _)
    (fun l => splitSecond_level (hr l.length) hK (ha l) (hc l))

end NonparametricBayes
