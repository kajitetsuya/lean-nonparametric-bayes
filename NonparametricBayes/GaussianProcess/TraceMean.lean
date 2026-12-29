/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.CompactRows

/-! # Centering traces against population means
Rosa, arXiv:2512.20503v1, Theorem 2. Passing the expectation through the entries is
sufficient. The matrix argument can be any deterministic matrix
when conditioning on the original sample.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.EmpiricalGram

open Matrix

variable {X ι : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    [Fintype ι] [DecidableEq ι] {V : X → Matrix ι ι ℝ}

def average (P : Measure X) (V : X → Matrix ι ι ℝ) :=
  Matrix.of fun i j => ∫ x, V x i j ∂P

omit [IsProbabilityMeasure P] [DecidableEq ι] in
theorem integrable_trace_and_integral_trace_eq_trace_average
    (h : ∀ i j, Integrable (fun x => V x i j) P)
    (A : Matrix ι ι ℝ) :
    Integrable (fun x => trace (V x * A)) P ∧
      (∫ x, trace (V x * A) ∂P) = trace (average P V * A) := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,average,Matrix.of_apply]
  have hi (i) : Integrable (fun x => ∑ j, V x i j*A j i) P :=
    integrable_finsetSum _ fun j _ => (h i j).mul_const _
  refine ⟨integrable_finsetSum _ fun i _ => hi i,?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (h i j).mul_const (A j i))]
  simp_rw [integral_mul_const]

theorem integral_work_eq_work (h : ∀ i j, Integrable (fun x => V x i j) P)
    (U Y : Matrix ι ι ℝ) (k : ℕ) :
    (∫ x, work U (V x) Y k ∂P) = work U (average P V) Y k := by
  unfold work
  simp only [Matrix.sub_mul,trace_sub]
  obtain ⟨hi,he⟩ := integrable_trace_and_integral_trace_eq_trace_average h (Y^(2*k+1))
  rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul,he]

theorem integral_charge_eq_charge (h : ∀ i j, Integrable (fun x => V x i j) P)
    (U Y : Matrix ι ι ℝ) (k : ℕ) :
    (∫ x, charge U (V x) Y k ∂P) = charge U (average P V) Y k := by
  obtain ⟨hi,he⟩ := integrable_trace_and_integral_trace_eq_trace_average h (Y^(2*k))
  unfold charge
  rw [integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul,he]

omit [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] in
theorem average_hermitian (h : ∀ᵐ x ∂P, (V x).IsHermitian) :
    (average P V).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply,star_trivial,average,Matrix.of_apply]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  simpa using congrArg (fun A : Matrix ι ι ℝ => A i j) hx.eq

end NonparametricBayes.EmpiricalGram
