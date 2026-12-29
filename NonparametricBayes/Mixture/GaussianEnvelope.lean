/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Exponential growth under Gaussian shifts
GV (2017), (9.9)–(9.10), p. 241 and Lemma 9.10, pp. 242–243.
A scale chosen from Fernique's theorem suffices for the squared
relative moment of the Taylor envelope. No explicit Gaussian
density formula is needed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
namespace NonparametricBayes
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X]

def directionWeight (c δ β : ℝ) (z : X) :=
  exp (c*δ^2*‖z‖^2)*‖z‖^β

omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem directionWeight_nonneg (c δ β : ℝ) (z : X) : 0 ≤ directionWeight c δ β z := by
  unfold directionWeight
  positivity

omit [NormedSpace ℝ X] in
theorem directionWeight_measurable (c δ β : ℝ) :
    Measurable (directionWeight c δ β : X → ℝ) := by
  unfold directionWeight
  fun_prop

theorem integrable_norm_rpow [CompleteSpace X] [SecondCountableTopology X] (ν : Measure X)
    [IsGaussian ν] {β : ℝ} (hb : 0 ≤ β) :
    Integrable (fun z => ‖z‖^β) ν := by
  have h := (IsGaussian.memLp_id ν (ENNReal.ofReal β) ENNReal.ofReal_ne_top).integrable_norm_rpow'
  simpa only [ENNReal.toReal_ofReal hb,id_eq] using h

omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem sq_directionWeight_le_exp (c δ β : ℝ) (z : X) :
    directionWeight c δ β z^2 ≤ exp (4*c*δ^2*‖z‖^2)+‖z‖^(4*β) := by
  let t := c*δ^2*‖z‖^2
  have he : exp (4*c*δ^2*‖z‖^2) = exp t^4 := by
    rw [show 4*c*δ^2*‖z‖^2 = ((4:ℕ):ℝ)*t by unfold t;push_cast;ring,exp_natCast_mul]
  have hh : ‖z‖^(4*β) = (‖z‖^β)^4 := by
    rw [mul_comm,← rpow_mul_natCast (norm_nonneg z)]
    norm_num
  rw [he,hh,directionWeight,mul_pow]
  change exp t ^ 2*(‖z‖^β)^2 ≤ _
  nlinarith [sq_nonneg ((exp t)^2-(‖z‖^β)^2),sq_nonneg (exp t*‖z‖^β)]

theorem exists_gaussian_direction_weight [CompleteSpace X] [SecondCountableTopology X]
    (ν : Measure X) [IsGaussian ν]
    {c β : ℝ} (hc : 0 < c) (hb : 0 < β) :
    ∃ δ : ℝ, 0 < δ ∧ Integrable (directionWeight c δ β) ν ∧
      Integrable (fun z => directionWeight c δ β z^2) ν := by
  obtain ⟨C,hC,h⟩ := IsGaussian.exists_integrable_exp_sq ν
  let δ := √(C/(4*c))
  have hd : 0 < δ := by unfold δ;positivity
  have he : 4*c*δ^2 = C := by
    rw [show δ = √(C/(4*c)) by rfl,sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity)]
  have hm := directionWeight_measurable (X := X) c δ β
  have hi : Integrable (fun z => directionWeight c δ β z^2) ν := by
    apply (h.add (integrable_norm_rpow ν (by positivity : 0 ≤ 4*β))).mono'
      (hm.pow_const 2).aestronglyMeasurable
    refine ae_of_all _ fun z => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have ht := sq_directionWeight_le_exp c δ β z
    rw [he] at ht
    exact ht
  refine ⟨δ,hd,?_,hi⟩
  apply ((integrable_const (1:ℝ)).add hi).mono' hm.aestronglyMeasurable
  refine ae_of_all _ fun z => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (directionWeight_nonneg _ _ _ _)]
  change directionWeight c δ β z ≤ 1+directionWeight c δ β z^2
  nlinarith [sq_nonneg (directionWeight c δ β z-1)]

end NonparametricBayes
