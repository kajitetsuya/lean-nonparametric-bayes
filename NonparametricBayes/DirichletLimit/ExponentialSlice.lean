/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.FiniteApproximation

/-! # Projection errors on a good normalization event
GV (2017), Theorem 12.2, pp. 364–365, A single algebraic identity controls all coordinates after normalizing the exponentials.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.OuterTest

open BridgeLimit

variable {X I : Type*} [MeasurableSpace X] {n m : ℕ}

def raw (x : Fin n → X) (y : Fin n → ℝ) (f : X → ℝ) :=
  √(n:ℝ)*((∑ i, (y i/∑ j, y j)*f (x i))-empirical f x)

def table (f : I → X → ℝ) (a : Fin m → I) (x : Fin n → X) (i : Fin n) (j : Fin m) :=
  f (a j) (x i)

def noise (y : Fin n → ℝ) (i : Fin n) := y i-1

def sampleMean (y : Fin n → ℝ) := (n:ℝ)⁻¹*∑ i, y i

theorem table_measurable {f : I → X → ℝ} (hf : ∀ j, Measurable (f j)) (a : Fin m → I)
    (n : ℕ) : Measurable (table (n := n) f a) :=
  Measurable.of_eval fun i => Measurable.of_eval fun j => (hf (a j)).comp (measurable_pi_apply i)

theorem bootstrap_eq {f : I → X → ℝ} (hf : ∀ j, Measurable (f j))
    (i : Fin n) {x : Fin n → X} {y : Fin n → ℝ} (hy : OnFace (fun _ => 1) (proportions y)) (j : I) :
    bootstrap x i f y j = raw x y (f j) := by
  unfold bootstrap fluctuation atMeasure weighted
  rw [Function.comp_apply,atomicDraw_coe _ _ _ hy,integral_atomicMass x
    (fun k => (hy.2 k).1) (hf _).stronglyMeasurable]
  rfl

theorem noise_mean_eq (hn : 0 < n) (y : Fin n → ℝ) :
    sampleMean (noise y) = sampleMean y-1 := by
  simp only [sampleMean,noise,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one,mul_sub,inv_mul_cancel₀ (by positivity : (n:ℝ) ≠ 0)]

omit [MeasurableSpace X] in
theorem raw_sub (x : Fin n → X) (y : Fin n → ℝ) (f g : X → ℝ) :
    raw x y f - raw x y g = raw x y (f-g) := by
  simp only [raw,empirical,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  ring

omit [MeasurableSpace X] in
theorem raw_eq (hn : 0 < n) (x : Fin n → X) (y : Fin n → ℝ)
    (hy : 0 < sampleMean y) (f : X → ℝ) :
    raw x y f = (sampleMean y)⁻¹*((√(n:ℝ))⁻¹*
      ∑ i, (noise y i - sampleMean (noise y))*f (x i)) := by
  have h₀ : ∑ i, y i ≠ 0 := by
    intro h
    rw [sampleMean,h,mul_zero] at hy
    exact hy.false
  have hp : 0 < (n:ℝ) := by positivity
  rw [noise_mean_eq hn]
  simp only [noise,sub_sub_sub_cancel_right,sub_mul,← Finset.mul_sum,Finset.sum_sub_distrib]
  simp only [raw,empirical,sampleMean,div_mul_eq_mul_div,← Finset.sum_div]
  field_simp
  rw [sq_sqrt hp.le]

omit [MeasurableSpace X] in
theorem abs_raw_le (hn : 0 < n) (x : Fin n → X) (y : Fin n → ℝ)
    (hy : |sampleMean (noise y)| ≤ 1/2) (f : X → ℝ) :
    |raw x y f| ≤ 2*|(√(n:ℝ))⁻¹*∑ i, (noise y i - sampleMean (noise y))*f (x i)| := by
  rw [noise_mean_eq hn] at hy
  have hp : 0 < sampleMean y := by linarith [(abs_le.mp hy).1]
  rw [raw_eq hn x y hp,abs_mul,abs_of_pos (inv_pos.mpr hp)]
  exact mul_le_mul_of_nonneg_right ((inv_le_iff_one_le_mul₀ hp).mpr
    (by linarith [(abs_le.mp hy).1])) (abs_nonneg _)

end NonparametricBayes.OuterTest
