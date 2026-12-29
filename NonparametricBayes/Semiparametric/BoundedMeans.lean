/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Consistency.OuterLimit
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! # Means of bounded functions in outer probability
Elementary tools for convergence in outer probability along growing samples: Chebyshev's inequality for bounded functions, the weak law of large numbers, and the choice of one vanishing rate from countably many tolerances. Ray and van der Vaart, Annals of Statistics 48 (2020), use these facts without comment in the proof of Theorem 1, pp. 14–16 of the PDF.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes.BoundedMeans

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P] {f : X → ℝ} {B : ℝ}

omit [IsProbabilityMeasure P] in
theorem integral_coordinate {n : ℕ} [IsProbabilityMeasure P] {f : X → ℝ} (hf : AEStronglyMeasurable f P) (i : Fin n) :
    ∫ x : Fin n → X, f (x i) ∂(Measure.pi fun _ => P) = ∫ x, f x ∂P := by
  have h₂ := measurePreserving_eval (fun _ : Fin n => P) i
  have h₃ := integral_map (f := f) h₂.measurable.aemeasurable (by rw [h₂.map_eq]; exact hf)
  rw [h₂.map_eq] at h₃
  exact h₃.symm

/-- Chebyshev's inequality for a sum of functions of the coordinates. -/
theorem coordinate_tail_le {n : ℕ} {Y : Fin n → X → ℝ} (hY : ∀ i, MemLp (Y i) 2 P) {v : ℝ}
    (hv : ∑ i, variance (Y i) P ≤ v) {s : ℝ} (hs : 0 < s) :
    (Measure.pi fun _ : Fin n => P) {x | s ≤ |∑ i, Y i (x i)-∑ i, ∫ x, Y i x ∂P|} ≤ ENNReal.ofReal (v/s^2) := by
  have hi (i : Fin n) : MemLp (fun x : Fin n → X => Y i (x i)) 2 (Measure.pi fun _ => P) :=
    (hY i).comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => P) i)
  have h := meas_ge_le_variance_div_sq (memLp_finsetSum' Finset.univ fun i _ => hi i) hs
  have he : (∫ x, (∑ i, fun x : Fin n → X => Y i (x i)) x ∂Measure.pi fun _ => P) = ∑ i, ∫ x, Y i x ∂P := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => (hi i).integrable one_le_two]
    exact Finset.sum_congr rfl fun i _ => integral_coordinate (hY i).aestronglyMeasurable i
  rw [he,variance_sum_pi hY] at h
  simp only [Finset.sum_apply] at h
  exact h.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hv (sq_nonneg s)))

/-- Chebyshev's inequality for a sum of values of a bounded function. -/
theorem sum_tail_le (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (n : ℕ) {s : ℝ} (hs : 0 < s) :
    (Measure.pi fun _ : Fin n => P) {x | s ≤ |∑ i, f (x i)-n*∫ x, f x ∂P|} ≤ ENNReal.ofReal (n*B^2/s^2) := by
  have h :=
      coordinate_tail_le (P := P) (n := n) (Y := fun _ => f) (v := n*B^2)
        (fun _ => MemLp.of_bound hf.aestronglyMeasurable B (ae_of_all _ hB)) (by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_left ((variance_le_sq_of_bounded (ae_of_all _ fun x => abs_le.mp (hB x)) hf.aemeasurable).trans_eq ?_) (by positivity)
    ring) hs
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using h

/-- Two events with probabilities below and at one half do not cover the space. -/
theorem exists_outside {A C : Set X} (hA : P A < 2⁻¹) (hC : P C ≤ 2⁻¹) : ∃ x, x ∉ A ∧ x ∉ C := by
  by_contra h
  push Not at h
  have h₁ : A ∪ C = univ := eq_univ_of_forall fun x => (em (x ∈ A)).imp id (h x)
  have h₂ := (measure_union_le (μ := P) A C).trans_lt (ENNReal.add_lt_add_of_lt_of_le (hC.trans_lt (by simp)).ne hA hC)
  rw [h₁,measure_univ,ENNReal.inv_two_add_inv_two] at h₂
  exact lt_irrefl _ h₂

/-- The weak law of large numbers for a bounded function. -/
theorem eventually_mean_le (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p : Σ n : ℕ, Fin n → X in outerLimit atTop (fun n => Measure.pi fun _ : Fin n => P), |(p.1:ℝ)⁻¹*∑ i, f (p.2 i)-∫ x, f x ∂P| ≤ δ := by
  have h : Tendsto (fun n : ℕ => ENNReal.ofReal (B^2/δ^2/n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat (B^2/δ^2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h (.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn₀ : (0:ℝ) < n := by positivity
  refine (measure_mono fun x hx => ?_).trans
      ((sum_tail_le hf hB n (mul_pos hn₀ hδ)).trans_eq (congrArg _ (by field_simp)))
  change ¬ |(n:ℝ)⁻¹*∑ i, f (x i)-∫ x, f x ∂P| ≤ δ at hx
  have e : ∑ i, f (x i)-n*∫ x, f x ∂P = n*((n:ℝ)⁻¹*∑ i, f (x i)-∫ x, f x ∂P) := by field_simp
  change n*δ ≤ |∑ i, f (x i)-n*∫ x, f x ∂P|
  rw [e,abs_mul,abs_of_pos hn₀]
  exact mul_le_mul_of_nonneg_left (not_le.mp hx).le hn₀.le

/-- If a monotone property holds eventually at each positive tolerance, it holds eventually along one vanishing sequence of tolerances. -/
theorem exists_tolerance {I : Type*} {l : Filter I} {p : I → ℝ → Prop} (h : ∀ ε, 0 < ε → ∀ᶠ i in l, p i ε)
    (hp : ∀ i ε ε', ε ≤ ε' → p i ε → p i ε') {s : I → ℝ} (hs : Tendsto s l (𝓝 0)) (hs₀ : ∀ᶠ i in l, 0 < s i) :
    ∃ δ : I → ℝ, Tendsto δ l (𝓝 0) ∧ ∀ᶠ i in l, p i (δ i) := by
  let S := fun i => {ε | 0 < ε ∧ p i ε}
  have hb (i : I) : BddBelow (S i) := ⟨0,fun _ h => h.1.le⟩
  refine ⟨fun i => sInf (S i)+s i,?_,?_⟩
  · refine tendsto_order.2 ⟨fun a ha => ?_,fun a ha => ?_⟩
    · filter_upwards [hs₀] with i hi
      have h₁ : 0 ≤ sInf (S i) := Real.sInf_nonneg fun _ h => h.1.le
      linarith
    · filter_upwards [h (a/2) (half_pos ha),hs.eventually_lt_const (half_pos ha)] with i h₁ h₂
      have h₃ : sInf (S i) ≤ a/2 := csInf_le (hb i) ⟨half_pos ha,h₁⟩
      linarith
  · filter_upwards [h 1 one_pos,hs₀] with i h₁ h₂
    obtain ⟨ε,hε,h₃⟩ := exists_lt_of_csInf_lt (s := S i) ⟨1,one_pos,h₁⟩ (lt_add_of_pos_right _ h₂)
    exact hp i _ _ h₃.le hε.2

end NonparametricBayes.BoundedMeans
