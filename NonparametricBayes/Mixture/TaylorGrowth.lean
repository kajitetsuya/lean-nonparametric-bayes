/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.GaussianEnvelope
public import NonparametricBayes.Mixture.ScaleChange

/-! # From pointwise Taylor growth to the directional hypotheses
GV (2017), conditions (9.9)–(9.10), p. 241. The j-th envelope
bounds the coefficient of t^j, including the inverse factorial.
The remainder and all increments are tested at positive anchors.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Real
namespace NonparametricBayes
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    {p L : X → ℝ} {m : ℕ} {D : Fin m → X → ℝ} {β c δ : ℝ}

def TaylorGrowth (p L : X → ℝ) (m : ℕ) (D : Fin m → X → ℝ) (β c : ℝ) : Prop :=
  ∀ x, 0 < p x → ∃ a : Fin (m+1) → X → ℝ, (∀ i, Measurable (a i)) ∧
    (∀ z, a 0 z = p x) ∧
    (∀ i : Fin m, ∀ z, |a i.succ z| ≤ D i x*‖z‖^(i.val+1)) ∧
    ∀ z t, |p (x+t • z)-∑ j, a j z*t^j.val| ≤
      L x*exp (c*‖t • z‖^2)*‖t • z‖^β

omit [MeasurableSpace X] [BorelSpace X] in
theorem exp_mul_rpow_norm_smul_le_directionWeight (hc : 0 ≤ c) {t : ℝ} (ht : |t| ≤ δ)
    (z : X) (β : ℝ) :
    exp (c*‖t • z‖^2)*‖t • z‖^β ≤ |t|^β*directionWeight c δ β z := by
  rw [norm_smul,Real.norm_eq_abs,mul_pow,mul_rpow (abs_nonneg _) (norm_nonneg _)]
  have he : exp (c*(|t|^2*‖z‖^2)) ≤ exp (c*δ^2*‖z‖^2) := by
    rw [mul_assoc c]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) ht 2) (sq_nonneg _)) hc)
  unfold directionWeight
  rw [mul_left_comm (|t|^β)]
  exact mul_le_mul_of_nonneg_right he (by positivity)

theorem TaylorGrowth.directionalTaylor_directional [CompleteSpace X] [SecondCountableTopology X]
    (h : TaylorGrowth p L m D β c)
    {ν : Measure X} [IsGaussian ν] (hc : 0 < c) (hL : ∀ x, 0 ≤ L x)
    (hi : Integrable (directionWeight c δ β) ν) :
    DirectionalTaylor ν p L m β δ := by
  refine ⟨directionWeight c δ β,hi,directionWeight_nonneg _ _ _,?_⟩
  intro x hx
  obtain ⟨a,ha,h₀,hd,he⟩ := h x hx
  refine ⟨a,?_,h₀,?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [show a 0 = (fun _ => p x) from funext h₀] using
        (integrable_const (μ := ν) (p x))
    have ht := integrable_norm_rpow ν (Nat.cast_nonneg (j.val+1) : (0:ℝ) ≤ _)
    simp only [rpow_natCast] at ht
    refine (ht.const_mul (D j x)).mono' (ha j.succ).aestronglyMeasurable ?_
    exact ae_of_all _ fun z => by rw [Real.norm_eq_abs];exact hd j z
  intro t ht
  refine ae_of_all _ fun z => (he z t).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (exp_mul_rpow_norm_smul_le_directionWeight hc.le ht z β)
    (hL x)).trans_eq (by ring)

end NonparametricBayes
