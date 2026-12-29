/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.RoutedLabels

/-! # Bias and posterior variance for an observed split
GV (2017), §3.7, pp. 49–50 and Theorem 7.16, p. 175.
The input is a single marginal law. Other coordinates may
have arbitrary dependence with this split.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes

variable {Ω : Type*} [MeasurableSpace Ω] {V : Measure Ω} [IsProbabilityMeasure V]
    {a : ℕ → ℝ≥0} {z : Ω → Bool → ℝ}

omit [IsProbabilityMeasure V] in
theorem updated_split_risk_le {n : ℕ} {y : Fin n → ℕ → Bool} {l : List Bool}
    (ha : 0 < a l.length) (hz : Measurable z)
    (hV : V.map z = dirichletLaw (updatedSplit a y l)) (t : ℝ) :
    splitRisk V t (fun u => z u false) ≤
      (t - ((a l.length:ℝ) + visits y (false::l)) / (2*a l.length + visits y l))^2 +
      1/(2*a l.length + visits y l) := by
  have hu : 0 < updatedSplit a y l false := by unfold updatedSplit;positivity
  have he := dirichlet_coordinate_risk_le (a := updatedSplit a y l) ⟨false,hu⟩ false t
  dsimp only at he
  rw [updatedSplit_total_eq,splitRisk,← hV,
    integral_map hz.aemeasurable (show Measurable (fun p : Bool → ℝ => (t-p false)^2) by
      fun_prop).aestronglyMeasurable] at he
  simpa only [splitRisk,updatedSplit,NNReal.coe_add,NNReal.coe_natCast,count_routedLabels_eq_visits]
      using he

variable {P : Measure (ℕ → Bool)} [IsProbabilityMeasure P]

def splitInverseSize (a : ℕ → ℝ≥0) (x : ℕ → ℕ → Bool) (n : ℕ) (l : List Bool) :=
  1 / (2*(a l.length:ℝ) + visits (prefixSample n x) l)

def splitFluctuation (P : Measure (ℕ → Bool)) (a : ℕ → ℝ≥0) (x : ℕ → ℕ → Bool)
    (n : ℕ) (l : List Bool) :=
  regularizedAverage (splitNoise P l) ((binaryCell l).indicator 1) (a l.length) n x

omit [IsProbabilityMeasure V] in
theorem split_risk_decomposition_le (P : Measure (ℕ → Bool))
    {x : ℕ → ℕ → Bool} {n : ℕ} {l : List Bool} (ha : 0 < a l.length)
    (hz : Measurable z) (hV : V.map z = dirichletLaw (updatedSplit a (prefixSample n x) l)) :
    splitRisk V (binaryTransition P l) (fun u => z u false) ≤
      (2*(a l.length:ℝ)*(binaryTransition P l-1/2)*splitInverseSize a x n l -
        splitFluctuation P a x n l)^2 + splitInverseSize a x n l := by
  refine (updated_split_risk_le ha hz hV (binaryTransition P l)).trans_eq ?_
  rw [splitFluctuation,regularized_split_eq,splitInverseSize]
  congr 2
  have hn := visits_nonneg (prefixSample n x) l
  have hh : 0 < 2*(a l.length:ℝ) + visits (prefixSample n x) l := by positivity
  field_simp
  ring

omit [IsProbabilityMeasure V] in
theorem split_risk_upper_le (P : Measure (ℕ → Bool)) [IsProbabilityMeasure P]
    {x : ℕ → ℕ → Bool} {n : ℕ} {l : List Bool} (ha : 0 < a l.length)
    (hz : Measurable z) (hV : V.map z = dirichletLaw (updatedSplit a (prefixSample n x) l)) :
    splitRisk V (binaryTransition P l) (fun u => z u false) ≤
      2*(binaryTransition P l-1/2)^2 +
        (2*nodeEnvelope P (fun j => a j) x l + (a l.length:ℝ)⁻¹) := by
  have ha' : 0 < (a l.length:ℝ) := by exact_mod_cast ha
  have hf : |splitFluctuation P a x n l|^2 ≤ nodeEnvelope P (fun j => a j) x l := by
    rw [sq_abs]
    exact (ratioEnvelope_bound
      (visitError_le (A := binaryCell l) (B := binaryCell (false::l))
        (by rw [binaryCell_cons];exact inter_subset_left) ((binaryFlow_binaryMass P).2 l).2.1)
      ha' x).2 n
  have hv := visits_nonneg (prefixSample n x) l
  have hu : splitInverseSize a x n l ≤ (a l.length:ℝ)⁻¹ := by
    rw [splitInverseSize,inv_eq_one_div]
    exact one_div_le_one_div_of_le ha' (by linarith)
  have hh : (2*(a l.length:ℝ)*splitInverseSize a x n l)^2 ≤ 1 := by
    have h' : 2*(a l.length:ℝ)*splitInverseSize a x n l ≤ 1 := by
      rw [splitInverseSize,mul_one_div,div_le_iff₀ (by positivity)]
      linarith
    exact (pow_le_pow_left₀ (by unfold splitInverseSize;positivity) h' 2).trans_eq (one_pow _)
  apply (split_risk_decomposition_le P ha hz hV).trans
  rw [sq_abs] at hf
  have ht := mul_le_mul_of_nonneg_right hh (sq_nonneg (binaryTransition P l - 1/2))
  have he := sq_nonneg (2*(a l.length:ℝ)*(binaryTransition P l-1/2)*splitInverseSize a x n l +
      splitFluctuation P a x n l)
  nlinarith

theorem split_sampling_limit {l : List Bool} (hl : 0 < binaryMass P l) (a : ℕ → ℝ≥0) :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => P),
      Tendsto (fun n => splitFluctuation P a x n l) atTop (𝓝 0) ∧
      Tendsto (fun n => splitInverseSize a x n l) atTop (𝓝 0) := by
  have ht := visitError_tendsto (measurableSet_binaryCell l) (measurableSet_binaryCell (false::l))
    (P := P) ((binaryFlow_binaryMass P).2 l).2.2.1 hl (a l.length)
  simpa only [splitFluctuation,splitNoise,splitInverseSize,visits_eq_sum_range] using ht

end NonparametricBayes
