/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.SquareSpill

/-! # A finite-sample sequence tail bound
Agapiou and Castillo, arXiv:2308.04916v3, Theorems 1–2, PDF pp. 7–9. Retained coordinates are paid
through prior thickness. Beyond the cut only a second moment,
a two-sided reserve, and the truth energy enter the bound.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

attribute [local instance] isMarkovKernel_observe isMarkovKernel_reverseLaw isMarkovKernel_dataLaw
    isMarkovKernel_productUpdate
  isProbabilityMeasure_scaleLaw isProbabilityMeasure_productPrior

/-- The absolute moment of order `q` of the law `H`. -/
def moment (H : Measure ℝ) (q : ℝ) := ∫⁻ z, ENNReal.ofReal (|z|^q) ∂H

def highFactor (H : Measure ℝ) (b q : ℝ) :=
  (reserve H b)⁻¹ * (ENNReal.ofReal (exp 4) * moment H q)

theorem scale_square_eq (H : Measure ℝ) (s : ℝ) :
    (∫⁻ f, ENNReal.ofReal (f^2) ∂scaleLaw H s) =
      ENNReal.ofReal (s^2) * moment H 2 := by
  rw [scaleLaw,lintegral_map (by fun_prop) (by fun_prop),moment,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun z => by rw [mul_pow,ENNReal.ofReal_mul (sq_nonneg _),rpow_two,sq_abs]

theorem inv_reserve_le_highFactor (H : Measure ℝ) (a s g b : ℝ) (v : ℝ≥0∞) :
    (reserve H b)⁻¹ * (ENNReal.ofReal (exp 4) *
      ∫⁻ f, v⁻¹ * excessSquare a g f ∂scaleLaw H s) ≤
      highFactor H b 2 * v⁻¹ * ENNReal.ofReal (s^2) := by
  have he : (∫⁻ f, excessSquare a g f ∂scaleLaw H s) ≤ ENNReal.ofReal (s^2) * moment H 2 := by
    rw [← scale_square_eq]
    exact lintegral_mono fun f => by by_cases h : f ∈ spill a g <;> simp [excessSquare,h]
  rw [lintegral_const_mul _ (excess_measurable a g)]
  exact (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl he))).trans_eq
    (by unfold highFactor;ring)

variable {I : Type*}

def highEnergy (L : Finset I) (s : I → ℝ) :=
  ∑' i, if i ∈ L then 0 else ENNReal.ofReal ((s i)^2)

theorem split_cost_eq (L : Finset I) (u : ℝ) (F : I → ℝ≥0∞) :
    (∑' i, if i ∈ L then ENNReal.ofReal (exp (-u)) else F i) =
      L.card*ENNReal.ofReal (exp (-u)) + ∑' i, if i ∈ L then 0 else F i := by
  let U (i) := if i ∈ L then ENNReal.ofReal (exp (-u)) else 0
  have hu : ∑' i, U i = L.card*ENNReal.ofReal (exp (-u)) := by
    rw [tsum_eq_sum (s := L) fun i hi => by simp [U,hi]]
    simp [U,nsmul_eq_mul]
  rw [← hu,← tsum_add]
  exact tsum_congr fun i => by by_cases h : i ∈ L <;> simp [U,h]

variable [Countable I] {H : Measure ℝ} [IsProbabilityMeasure H]
    {t s g a r : I → ℝ} {b u : ℝ} {v d : ℝ≥0∞}

theorem frequency_risk_le (L : Finset I) (ha : ∀ i, 1 ≤ a i) (ht : ∀ i ∈ L, t i ≠ 0)
    (hl : ∀ i ∈ L, Resolves H (t i) (s i) (g i) (a i) (r i) u)
    (hh : ∀ i ∉ L, |t i*s i| ≤ b) (hv : v ≠ 0) (hu : v ≠ ∞)
    (hd : (∑' i, baseCost L a r t g i) + 2*v ≤ d) :
    (∫⁻ y, productUpdate (productPrior H s) t y {f | d < sequenceLoss g f} ∂dataLaw t g) ≤
      (∑' i, noiseCost (a i)) + (L.card*ENNReal.ofReal (exp (-u)) +
        highFactor H b 2 * v⁻¹ * highEnergy L s) := by
  have hm : Measurable (sequenceLoss g) := Measurable.tsum fun _ => by fun_prop
  let F (i : I) (x : ℝ) := v⁻¹*excessSquare (a i) (g i) x
  have hc (f : I → ℝ) (he : d < sequenceLoss g f)
      (hf : ∀ i ∈ L, |t i*(f i-g i)| ≤ r i) :
      1 ≤ ∑' i, if i ∈ L then 0 else F i (f i) :=
    by simpa only [F,Finset.mem_coe] using one_le_excess_required L ha ht hf hv hu
         (lt_of_le_of_lt hd he)
  refine (frequency_split_le (A := {f | d < sequenceLoss g f})
      (measurableSet_lt measurable_const hm) (↑L) a r ha hl hh F
    (fun _ _ => measurable_const.mul (excess_measurable _ _))
    (fun _ _ _ h => excess_support h) (fun f hf h => by
      simpa only [Finset.mem_coe] using hc f hf h)).trans ?_
  simp only [Finset.mem_coe]
  rw [split_cost_eq,highEnergy,← ENNReal.tsum_mul_left]
  refine add_le_add le_rfl (add_le_add le_rfl (tsum_le_tsum fun i => ?_))
  by_cases h : i ∈ L
  · simp [h]
  simp only [ite_eq_right h]
  exact inv_reserve_le_highFactor _ _ _ _ _ _

end NonparametricBayes.HeavyTailedSeries
