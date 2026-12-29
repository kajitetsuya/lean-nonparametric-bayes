/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.TaylorGrowth

/-! # Relative moment estimates from Taylor coefficients
GV (2017), (9.9)–(9.10), p. 241. The index zero in the list
of perturbations denotes the remainder of order β. The other
indices denote the positive integer derivative orders.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real
namespace NonparametricBayes

def augmentedOrder (m : ℕ) (β : ℝ) : Fin (m+1) → ℝ :=
  Fin.cons β (fun i => (i.val+1:ℝ))

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    {p L : X → ℝ} {m : ℕ} {D : Fin m → X → ℝ} {β c δ : ℝ}

def augmentedWeight (m : ℕ) (c δ β : ℝ) : Fin (m+1) → X → ℝ :=
  Fin.cons (directionWeight c δ β) (fun j z => ‖z‖^(j.val+1))

omit [BorelSpace X] in
theorem TaylorGrowth.increment_le (h : TaylorGrowth p L m D β c)
    (hc : 0 < c) (hL : ∀ x, 0 ≤ L x) {x : X} (hx : 0 < p x)
    {t : ℝ} (ht : |t| ≤ δ) (z : X) :
    |p (x+t • z)-p x| ≤ ∑ i : Fin (m+1), |t|^(augmentedOrder m β i)*
      ((Fin.cons L D : Fin (m+1) → X → ℝ) i x*augmentedWeight m c δ β i z) := by
  obtain ⟨a,_,ha,hd,he⟩ := h x hx
  have hh := he z t
  rw [Fin.sum_univ_succ,ha,Fin.val_zero,pow_zero,mul_one] at hh
  rw [Fin.sum_univ_succ]
  simp only [augmentedOrder,augmentedWeight,Fin.cons_zero,Fin.cons_succ]
  refine (abs_sub_le _ (p x+∑ j : Fin m, a j.succ z*t^j.succ.val) _).trans (add_le_add
    (hh.trans ?_) ?_)
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (exp_mul_rpow_norm_smul_le_directionWeight hc.le ht z β)
      (hL x)).trans_eq (by ring)
  rw [add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul,abs_pow,Fin.val_succ,← Nat.cast_add_one,rpow_natCast,mul_comm (|a _ _|)]
  exact mul_le_mul_of_nonneg_left (hd j z) (by positivity)

def TaylorMoments (μ : Measure X) (p L : X → ℝ) (m : ℕ) (D : Fin m → X → ℝ) (β : ℝ) : Prop :=
  Measurable L ∧ (∀ x, 0 ≤ L x) ∧
  Integrable (fun x => (L x/p x)^2) (profileLaw μ p) ∧
  ∀ i, Measurable (D i) ∧ (∀ x, 0 ≤ D i x) ∧
    Integrable (fun x => (D i x/p x)^(2*β/(i.val+1:ℝ))) (profileLaw μ p)

variable [CompleteSpace X] [SecondCountableTopology X]

theorem TaylorMoments.relativeMoments_two_mul {μ ν : Measure X} [IsGaussian ν]
    (h : TaylorMoments μ p L m D β) (hb : 0 < β) (hm : (m:ℝ) ≤ β)
    (hi : Integrable (fun z => directionWeight c δ β z^2) ν) :
    RelativeMoments μ ν p (2*β) (augmentedOrder m β) (Fin.cons L D)
      (augmentedWeight m c δ β) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [augmentedOrder,augmentedWeight,Fin.cons_zero,
      mul_div_cancel_right₀ _ hb.ne',rpow_two]
    exact ⟨⟨hb,by linarith⟩,h.1,directionWeight_measurable _ _ _,h.2.1,
      directionWeight_nonneg _ _ _,h.2.2.1,hi⟩
  simp only [augmentedOrder,augmentedWeight,Fin.cons_succ]
  have hn : (j.val:ℝ)+1 ≤ m := by exact_mod_cast j.isLt
  obtain ⟨hd,hd',he⟩ := h.2.2.2 j
  refine ⟨⟨by positivity,by linarith⟩,hd,by fun_prop,hd',fun _ => by positivity,he,?_⟩
  have hp (z : X) : (‖z‖^(j.val+1))^(2*β/(j.val+1:ℝ)) = ‖z‖^(2*β) := by
    rw [← rpow_natCast_mul (norm_nonneg _),Nat.cast_add_one,mul_div_cancel₀ _ (by positivity)]
  simp_rw [hp]
  exact integrable_norm_rpow _ (by positivity)

theorem TaylorGrowth.shift_control {μ ν : Measure X} [IsGaussian ν]
    (h : TaylorGrowth p L m D β c) (hc : 0 < c) (hb : 0 < β) (hm : (m:ℝ) ≤ β)
    (ht : TaylorMoments μ p L m D β) (hi : Integrable (fun z => directionWeight c δ β z^2) ν) :
    ShiftControl μ ν p (2*β) δ := by
  refine ⟨m+1,_,_,_,ht.relativeMoments_two_mul hb hm hi,?_⟩
  intro t ht₀ ht'
  refine ae_of_all _ fun w hw => max_le ?_ ?_
  · simpa only [abs_of_nonneg ht₀] using h.increment_le hc ht.2.1 hw
      (show |t| ≤ δ by rwa [abs_of_nonneg ht₀]) w.2
  simpa only [abs_neg,abs_of_nonneg ht₀,neg_smul,sub_eq_add_neg] using
    h.increment_le hc ht.2.1 hw (show |-t| ≤ δ by rwa [abs_neg,abs_of_nonneg ht₀]) w.2

end NonparametricBayes
