/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.GramRows

/-! # Simultaneous two-sided stability and prediction control
Rosa, arXiv:2512.20503v1, Theorems 2 and 3, PDF pp. 12–13. In addition to the two
absolute Gram bounds we retain a direct relative comparison
of prediction norms for the actual sampling law.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.EmpiricalGram

open Matrix
attribute [local instance] isProbabilityMeasure_sample

variable {X ι : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    [Fintype ι] {R r s θ : ℝ} {n : ℕ} {f : X → ι → ℝ}

def energy (f : X → ι → ℝ) (x : Fin n → X) (v : ι → ℝ) :=
  ∑ i, (f (x i) ⬝ᵥ v)^2

omit [MeasurableSpace X] in
theorem form_eq_energy (S : Matrix ι ι ℝ) (x : Fin n → X) (v : ι → ℝ) :
    form (centered S (outerRow ∘ f) x) v =
      energy f x v - n * form S v := by
  have hh (A : Fin n → Matrix ι ι ℝ) : form (∑ i, A i) v = ∑ i, form (A i) v := by
    unfold form
    rw [sum_mulVec,dotProduct_sum]
  rw [centered,hh]
  simp only [form_sub,Function.comp_apply,form_eq_sq_dotProduct,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,energy]

def Stable (f : X → ι → ℝ) (S : Matrix ι ι ℝ) (r s : ℝ) (x : Fin n → X) :=
  ∀ v, n*(r/2)*(v ⬝ᵥ v) ≤ energy f x v ∧
    energy f x v ≤ n*(s+r/2)*(v ⬝ᵥ v) ∧ n*form S v ≤ 2*energy f x v

variable [DecidableEq ι]

omit [MeasurableSpace X] in
theorem stable_of_centered {x : Fin n → X} {S : Matrix ι ι ℝ}
    (hl : ∀ v, r*(v ⬝ᵥ v) ≤ form S v)
    (hu : (s • (1 : Matrix ι ι ℝ)-S).PosSemidef)
    (hb : θ*s ≤ r)
    (he : ∀ v, |form (centered S (outerRow ∘ f) x) v| ≤ n*θ*s/2*(v ⬝ᵥ v)) :
    Stable f S r s x := by
  intro v
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hp : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hd := he v
  rw [form_eq_energy] at hd
  have h₁ := (abs_le.mp hd).1
  have h₂ := (abs_le.mp hd).2
  have h₃ := mul_le_mul_of_nonneg_left (hl v) hn
  have h₄ := mul_le_mul_of_nonneg_left ((form_order_le hu v).trans_eq (form_eq_dotProduct s v)) hn
  have h₅ := mul_le_mul_of_nonneg_right hb (mul_nonneg hn hp)
  constructor
  · linarith
  constructor <;> linarith

theorem frame_le (hn : 0 < n) (ht : θ ∈ Ioc (0:ℝ) 1)
    (hs : 0 < s) (hr : 0 < R)
    (hf : Measurable f) (hb : ∀ᵐ x ∂P, f x ⬝ᵥ f x ≤ R)
    (hS : (s • (1 : Matrix ι ι ℝ)-population P f).PosSemidef)
    (hl : ∀ v, r*(v ⬝ᵥ v) ≤ form (population P f) v)
    (hd : θ*s ≤ r)
    (hj : (Fintype.card ι:ℝ) ≤ exp (exponent n θ s R / 800)) :
    sample P n {x | ¬ Stable f (population P f) r s x} ≤
      ENNReal.ofReal (exp (1-exponent n θ s R/800)) := by
  refine (measure_mono ?_).trans (quadratic_tail_le hn ht hs hr hf hb hS hj)
  intro x hx
  by_contra he
  exact hx (stable_of_centered hl hS hd (fun v => le_of_not_gt
    (fun h => he ⟨v,h⟩)))

end NonparametricBayes.EmpiricalGram
