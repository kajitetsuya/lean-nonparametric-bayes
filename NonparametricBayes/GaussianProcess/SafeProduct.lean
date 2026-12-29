/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.ContaminatedRisk
public import NonparametricBayes.Contraction.ExponentialEvidence
public import NonparametricBayes.Testing.IID

/-! # Paying for adaptive deletion by adding a small constant
Castillo, Egels, Lazzarini, and Szabó, arXiv:2611.11582v1, Theorems 1 and 2. For every retained set, selected by any
rule, the same product dominates its exponential score. There is
no union over subsets or independence assumption on the mask.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RobustRegression

open Hellinger
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ] {n : ℕ}
    {P : Measure X} [IsProbabilityMeasure P] {u : X → Θ → ℝ} {p : ℝ}

def padded (n : ℕ) (p : ℝ) (u : X → Θ → ℝ) (x : Fin n → X) (θ : Θ) :=
  ∏ i, (ENNReal.ofReal (exp (u (x i) θ)) + price p)

def plain (n : ℕ) (u : X → Θ → ℝ) (x : Fin n → X) (θ : Θ) :=
  ENNReal.ofReal (exp (∑ i, u (x i) θ))

theorem padded_measurable (hu : Measurable (Function.uncurry u)) (n : ℕ) (p : ℝ) :
    Measurable (Function.uncurry (padded n p u)) := by
  unfold Function.uncurry padded
  apply Finset.measurable_prod
  intro i _
  have he : Measurable (fun z : (Fin n → X) × Θ => u (z.1 i) z.2) :=
    hu.comp (show Measurable (fun z : (Fin n → X) × Θ => (z.1 i,z.2)) by fun_prop)
  exact he.exp.ennreal_ofReal.add measurable_const

theorem plain_measurable (hu : Measurable (Function.uncurry u)) (n : ℕ) :
    Measurable (Function.uncurry (plain n u)) := by
  unfold Function.uncurry plain
  refine Measurable.ennreal_ofReal (Measurable.exp (Finset.measurable_fun_sum _ ?_))
  exact fun i _ => hu.comp (show Measurable (fun z : (Fin n → X) × Θ => (z.1 i,z.2)) by fun_prop)

theorem padded_mean_le (hu : Measurable (Function.uncurry u)) (θ : Θ)
    (h : (∫⁻ z, ENNReal.ofReal (exp (u z θ)) ∂P) ≤ 1)
    (hp : n*exp (-p) ≤ 1) :
    (∫⁻ x, padded n p u x θ ∂sampleLaw P n) ≤ ENNReal.ofReal (exp 1) := by
  have he : Measurable (fun z => ENNReal.ofReal (exp (u z θ))) :=
    (hu.comp measurable_prodMk_right).exp.ennreal_ofReal
  unfold padded sampleLaw
  have hh : Measurable (fun z => ENNReal.ofReal (exp (u z θ))+price p) := he.add measurable_const
  rw [lintegral_pi_prod (fun _ : Fin n => hh)]
  simp only [lintegral_add_left he,lintegral_const,measure_univ,mul_one,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]
  have ht : 1+price p ≤ ENNReal.ofReal (exp (exp (-p))) := by
    rw [price,← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one (exp_pos _).le,add_comm]
    exact ENNReal.ofReal_le_ofReal (add_one_le_exp _)
  refine (pow_le_pow_left ((add_le_add h le_rfl).trans ht) n).trans ?_
  rw [← ENNReal.ofReal_pow (exp_pos _).le,← exp_natCast_mul]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr hp)

theorem plain_mean_le (hu : Measurable (Function.uncurry u)) (θ : Θ) (n : ℕ)
    (h : (∫⁻ z, ENNReal.ofReal (exp (u z θ)) ∂P) ≤ 1) :
    (∫⁻ x, plain n u x θ ∂sampleLaw P n) ≤ 1 := by
  have he : Measurable (fun z => ENNReal.ofReal (exp (u z θ))) :=
    (hu.comp measurable_prodMk_right).exp.ennreal_ofReal
  simp only [plain,sampleLaw,exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le)]
  rw [lintegral_pi_prod (fun _ => he)]
  exact Finset.prod_le_one fun _ _ => h

omit [MeasurableSpace X] [MeasurableSpace Θ] in
theorem ofReal_le_padded (u : X → Θ → ℝ) (x : Fin n → X) (θ : Θ) (p : ℝ)
    (J : Finset (Fin n)) :
    ENNReal.ofReal (exp ((∑ i ∈ Jᶜ, u (x i) θ)-J.card*p)) ≤ padded n p u x θ := by
  have he : (∑ i ∈ Jᶜ, u (x i) θ)-J.card*p =
      ∑ i, if i ∈ J then -p else u (x i) θ := by
    rw [← Finset.sum_add_sum_compl J]
    rw [Finset.sum_congr rfl (g := fun _ => -p) (fun i hi => ite_eq_left hi),
      Finset.sum_congr (rfl : Jᶜ = Jᶜ) (g := fun i => u (x i) θ)
        (fun i hi => ite_eq_right (Finset.mem_compl.mp hi)),Finset.sum_const,nsmul_eq_mul]
    ring
  rw [he,exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le)]
  refine Finset.prod_le_prod fun i _ => ?_
  split
  · exact le_add_self
  exact le_self_add

end NonparametricBayes.RobustRegression
