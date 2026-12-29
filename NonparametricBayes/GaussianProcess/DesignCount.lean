/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.BlockMass
public import NonparametricBayes.GaussianProcess.FrameComparison

/-! # One-dimensional Gram concentration for occupancy counts
Rosa, arXiv:2512.20503v1, Theorem 1. The scalar specialization of the matrix bound
controls a fixed coordinate at its own expected count scale.
A positive probability is sufficient for the obstruction.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RidgeRegression

open UnseenBasis EmpiricalGram Matrix
attribute [local instance] isProbabilityMeasure_sample

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {n : ℕ} {A : Set X}

def hits (A : Set X) (x : Fin n → X) := ∑ i, flag A (x i)

def singleRow (A : Set X) (x : X) (_ : Fin 1) := flag A x

omit [MeasurableSpace X] in
theorem flag_sq (A : Set X) (x : X) : flag A x ^ 2 = flag A x := by
  by_cases h : x ∈ A <;> simp [flag,h]

theorem population_eq (ha : MeasurableSet A) :
    population P (singleRow A) = P.real A • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  have he : i = j := Subsingleton.elim _ _
  subst j
  change (∫ x, flag A x * flag A x ∂P) = _
  simp only
      [← sq,flag_sq,integral_flag_eq_measureReal P ha,Matrix.smul_apply,Matrix.one_apply_eq,
        smul_eq_mul,mul_one]

theorem measure_sample_le (ha : MeasurableSet A) (hn : 0 < n) (hp : 0 < P.real A) :
    sample P n {x | n*P.real A/2 < |hits A x-n*P.real A|} ≤
      ENNReal.ofReal (exp (1-n*P.real A/800)) := by
  have hf : Measurable (singleRow A) :=
    Measurable.of_eval (fun _ => measurable_const.indicator ha)
  have hb : ∀ᵐ x ∂P, singleRow A x ⬝ᵥ singleRow A x ≤ 1 := by
    refine ae_of_all _ fun x => ?_
    by_cases h : x ∈ A <;> simp [singleRow,dotProduct,flag,h]
  have hs : (P.real A • (1 : Matrix (Fin 1) (Fin 1) ℝ) -
      population P (singleRow A)).PosSemidef := by
    rw [population_eq ha,sub_self];exact PosSemidef.zero
  have hθ : (1:ℝ) ∈ Ioc (0:ℝ) 1 := ⟨zero_lt_one,le_rfl⟩
  have hj : (Fintype.card (Fin 1):ℝ) ≤ exp (exponent n 1 (P.real A) 1 / 800) := by
    rw [Fintype.card_fin,Nat.cast_one,one_le_exp_iff]
    unfold exponent;positivity
  have h := quadratic_tail_le hn hθ hp zero_lt_one hf hb hs hj
  simp only [EmpiricalGram.exponent,one_pow,mul_one,div_one] at h
  refine (measure_mono ?_).trans h
  intro x hx
  refine ⟨fun _ => 1,?_⟩
  rw [form_eq_energy,population_eq ha,form_eq_dotProduct]
  change n*P.real A/2 < |hits A x-n*P.real A| at hx
  simpa [hits,energy,singleRow,dotProduct,flag_sq] using hx

end NonparametricBayes.RidgeRegression
