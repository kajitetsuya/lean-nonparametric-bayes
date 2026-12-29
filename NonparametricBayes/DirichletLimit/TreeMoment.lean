/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.TreeComparison

/-! # An exponential bound for the largest cumulative path cost
Ray and van der Vaart, EJS 15 (2021), Theorems 2–3, pp. 2228–2229. A binary branch costs at most one extra exponential unit per level.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Ω → ℝ} {n : ℕ} {b : ℝ}

def mg (x : ℝ) := ENNReal.ofReal (exp (x/4))

theorem measurable_mg : Measurable mg := by unfold mg;fun_prop

theorem mg_add (x y : ℝ) : mg (x+y) = mg x * mg y := by
  rw [mg,mg,mg,add_div,exp_add,ENNReal.ofReal_mul (exp_pos _).le]

theorem mg_max_le (x y : ℝ) : mg (max x y) ≤ mg x + mg y := by
  rcases le_total x y with h|h
  · rw [max_eq_right h]; exact le_add_self
  rw [max_eq_left h];exact le_self_add

theorem max_moment_le (hm : Measurable E)
    (he : (∫⁻ x, mg (E x) ∂P) ≤ ENNReal.ofReal (exp b)) :
    (∫⁻ w, mg (max (E w.1) (E w.2)) ∂P.prod P) ≤ ENNReal.ofReal (exp (1+b)) := by
  have ht : Measurable (fun w : Ω × Ω => mg (E w.1)) :=
    measurable_mg.comp (hm.comp measurable_fst)
  refine (lintegral_mono (fun w : Ω × Ω => mg_max_le (E w.1) (E w.2))).trans ?_
  rw [lintegral_add_left ht]
  have hf := (measurePreserving_fst (μ := P) (ν := P)).lintegral_comp (measurable_mg.comp hm)
  have hg := (measurePreserving_snd (μ := P) (ν := P)).lintegral_comp (measurable_mg.comp hm)
  refine (add_le_add (hf.trans_le he) (hg.trans_le he)).trans ?_
  rw [exp_add,ENNReal.ofReal_mul (exp_pos _).le,← two_mul]
  exact mul_le_mul_left (by
    rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith [add_one_le_exp 1])) _

theorem joined_moment_le (hn : 0 < n) (hm : Measurable E)
    (he : (∫⁻ x, mg (E x) ∂P) ≤ ENNReal.ofReal (exp b)) :
    (∫⁻ w, mg (joinedCost n (E w.1.1) (E w.1.2) w.2) ∂(P.prod P).prod (splitLaw n))
      ≤ ENNReal.ofReal (exp (b+5)) := by
  have h₁ : Measurable (fun w : Ω × Ω => mg (max (E w.1) (E w.2))) :=
    measurable_mg.comp ((hm.comp measurable_fst).max (hm.comp measurable_snd))
  have h₂ : Measurable (fun z => mg (energy n z)) := measurable_mg.comp (energy_measurable _)
  have := isProbabilityMeasureBeta (by positivity : 0 < ((n:ℝ≥0):ℝ))
    (by positivity : 0 < ((n:ℝ≥0):ℝ))
  have : IsProbabilityMeasure (splitLaw n) := by unfold splitLaw;infer_instance
  simp only [joinedCost,mg_add]
  simp_rw [mul_comm (mg (energy n _))]
  rw [lintegral_prod_mul h₁.aemeasurable h₂.aemeasurable]
  refine (mul_le_mul (max_moment_le hm he)
    (lintegral_splitLaw_le_ofReal_exp (by positivity : 0 < (n:ℝ≥0))) bot_le bot_le).trans_eq ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  congr 2
  ring

end NonparametricBayes.KieferCoupling
