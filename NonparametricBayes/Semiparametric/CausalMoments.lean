/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.CausalModel
public import NonparametricBayes.DirichletLimit.EnvelopeMean

/-! # Moments of response probabilities near the truth
Ray and van der Vaart, Annals of Statistics 48 (2020), proof of Theorem 1, pp. 14–15 of the PDF. If a response probability is close to the truth in three numerical senses, its empirical and population moments are close as well. All bounds are deterministic.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter

namespace NonparametricBayes.CausalInference

open BridgeLimit

variable {Z : Type*} [MeasurableSpace Z]

/-- The response probability with logit `η` is within `δ` of `b` in three senses. -/
structure Retained (F : Measure Z) (a b : Z → ℝ) (δ : ℝ) {n : ℕ} (x : Fin n → Z × Response) (η : Z → ℝ) : Prop where
  multiplier : |∑ i, multiplierError a (x i)*(sigmoid (η (x i).1)-b (x i).1)| ≤ δ*√n
  squares : ∑ i, (sigmoid (η (x i).1)-b (x i).1)^2 ≤ δ^2*n
  distance : ∫ z, (sigmoid (η z)-b z)^2 ∂F ≤ δ^2

/-- The averages at the truth are within `δ` of their limits, and `c` is an efficient center up to `δ`. -/
structure CenteredSample (F : Measure Z) (a b : Z → ℝ) (δ V c : ℝ) {n : ℕ} (x : Fin n → Z × Response) : Prop where
  information : |(n:ℝ)⁻¹*∑ i, observed (x i).2*a (x i).1^2*(b (x i).1*(1-b (x i).1))-V| ≤ δ
  center : |√n*((n:ℝ)⁻¹*∑ i, influenceTerm a b (x i)-c)| ≤ δ
  mean : |empirical b (fun i => (x i).1)-∫ z, b z ∂F| ≤ δ
  second : |empirical (fun z => b z^2) (fun i => (x i).1)-∫ z, b z^2 ∂F| ≤ δ

variable {F : Measure Z} [IsProbabilityMeasure F] {a b : Z → ℝ} {δ V c : ℝ} {n : ℕ} {x : Fin n → Z × Response} {η : Z → ℝ}

omit [IsProbabilityMeasure F] in
theorem Retained.mono {δ' : ℝ} (h : Retained F a b δ x η) (hδ : 0 ≤ δ) (hδ' : δ ≤ δ') : Retained F a b δ' x η :=
  ⟨h.multiplier.trans (by gcongr),h.squares.trans (by gcongr),h.distance.trans (by gcongr)⟩

omit [IsProbabilityMeasure F] in
theorem CenteredSample.mono {δ' : ℝ} (h : CenteredSample F a b δ V c x) (hδ : δ ≤ δ') : CenteredSample F a b δ' V c x :=
  ⟨h.information.trans hδ,h.center.trans hδ,h.mean.trans hδ,h.second.trans hδ⟩

/-- The population moments of a retained function. -/
theorem population_close (hb : Measurable b) (hb₁ : ∀ z, b z ∈ Icc (0:ℝ) 1) (hη : Measurable η) (hδ : 0 ≤ δ)
    (h : ∫ z, (sigmoid (η z)-b z)^2 ∂F ≤ δ^2) :
    |(∫ z, sigmoid (η z) ∂F)-∫ z, b z ∂F| ≤ δ ∧ |(∫ z, sigmoid (η z)^2 ∂F)-∫ z, b z^2 ∂F| ≤ 2*δ ∧
      |variance (fun z => sigmoid (η z)) F-variance b F| ≤ 4*δ := by
  have hp : Measurable fun z => sigmoid (η z) := continuous_sigmoid.measurable.comp hη
  have hp₁ (z : Z) : sigmoid (η z) ∈ Icc (0:ℝ) 1 := ⟨sigmoid_nonneg _,sigmoid_le_one _⟩
  have hi {f : Z → ℝ} (hf : Measurable f) (hf₁ : ∀ z, |f z| ≤ 1) : Integrable f F := Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ hf₁)
  have b₁ (z : Z) : |sigmoid (η z)| ≤ 1 := abs_le.mpr ⟨by linarith [(hp₁ z).1],(hp₁ z).2⟩
  have b₂ (z : Z) : |b z| ≤ 1 := abs_le.mpr ⟨by linarith [(hb₁ z).1],(hb₁ z).2⟩
  have b₃ (z : Z) : |sigmoid (η z)-b z| ≤ 1 := abs_le.mpr ⟨by linarith [(hp₁ z).1,(hb₁ z).2],by linarith [(hp₁ z).2,(hb₁ z).1]⟩
  have b₄ {f : Z → ℝ} (hf : ∀ z, |f z| ≤ 1) (z : Z) : |f z^2| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hf z)
  have hd : Measurable fun z => sigmoid (η z)-b z := hp.sub hb
  have h₁ : ∫ z, |sigmoid (η z)-b z| ∂F ≤ δ := by
    refine abs_le_of_sq_le_sq' ?_ hδ |>.2
    have hv := variance_nonneg (fun z => |sigmoid (η z)-b z|) F
    have hm : MemLp (fun z => |sigmoid (η z)-b z|) 2 F := MemLp.of_bound (continuous_abs.measurable.comp hd).aestronglyMeasurable 1
      (ae_of_all _ fun z => by rw [norm_eq_abs,abs_abs]; exact b₃ z)
    rw [variance_eq_sub hm] at hv
    simp only [Pi.pow_apply,sq_abs] at hv
    linarith
  have h₂ : |(∫ z, sigmoid (η z) ∂F)-∫ z, b z ∂F| ≤ δ := by
    rw [← integral_sub (hi hp b₁) (hi hb b₂)]
    exact abs_integral_le_integral_abs.trans h₁
  have h₃ : |(∫ z, sigmoid (η z)^2 ∂F)-∫ z, b z^2 ∂F| ≤ 2*δ := by
    rw [← integral_sub (hi (hp.pow_const 2) (b₄ b₁)) (hi (hb.pow_const 2) (b₄ b₂))]
    refine abs_integral_le_integral_abs.trans ((integral_mono ((hi (hp.pow_const 2) (b₄ b₁)).sub (hi (hb.pow_const 2) (b₄ b₂))).abs
      ((hi hd b₃).abs.const_mul 2) fun z => ?_).trans ?_)
    · change |sigmoid (η z)^2-b z^2| ≤ 2*|sigmoid (η z)-b z|
      have e : sigmoid (η z)^2-b z^2 = (sigmoid (η z)+b z)*(sigmoid (η z)-b z) := by ring
      rw [e,abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [(hp₁ z).1,(hb₁ z).1],by linarith [(hp₁ z).2,(hb₁ z).2]⟩) (abs_nonneg _)
    · rw [integral_const_mul]
      linarith
  refine ⟨h₂,h₃,?_⟩
  have m₁ : MemLp (fun z => sigmoid (η z)) 2 F := MemLp.of_bound hp.aestronglyMeasurable 1 (ae_of_all _ b₁)
  have m₂ : MemLp b 2 F := MemLp.of_bound hb.aestronglyMeasurable 1 (ae_of_all _ b₂)
  rw [variance_eq_sub m₁,variance_eq_sub m₂]
  simp only [Pi.pow_apply]
  have h₄ {f : Z → ℝ} (hf : Measurable f) (hf₁ : ∀ z, |f z| ≤ 1) : |∫ z, f z ∂F| ≤ 1 := by
    refine abs_integral_le_integral_abs.trans ((integral_mono (hi hf hf₁).abs (integrable_const 1) hf₁).trans_eq (by simp))
  have h₅ : |(∫ z, sigmoid (η z) ∂F)^2-(∫ z, b z ∂F)^2| ≤ 2*δ := by
    rw [sq_sub_sq,abs_mul]
    exact mul_le_mul ((abs_add_le _ _).trans (by linarith [h₄ hp b₁,h₄ hb b₂])) h₂ (abs_nonneg _) zero_le_two
  rw [abs_le] at *
  constructor <;> linarith [h₃.1,h₃.2,h₅.1,h₅.2]

/-- The empirical moments of a retained function. -/
theorem empirical_close_le (hb : Measurable b) (hb₁ : ∀ z, b z ∈ Icc (0:ℝ) 1) (hη : Measurable η)
    (hδ : 0 ≤ δ) (hn : 0 < n)
    (h : Retained F a b δ x η) (hs : CenteredSample F a b δ V c x) :
    |empirical (fun z => sigmoid (η z)) (fun i => (x i).1)-∫ z, sigmoid (η z) ∂F| ≤ 5*δ ∧
      |empirical (fun z => sigmoid (η z)^2) (fun i => (x i).1)-∫ z, sigmoid (η z)^2 ∂F| ≤ 5*δ := by
  have hn₀ : (0:ℝ) < n := by positivity
  obtain ⟨h₁,h₂,_⟩ := population_close hb hb₁ hη hδ h.distance
  have h₃ := mean_abs_le hδ h.squares
  have h₄ {f : Fin n → ℝ} {k : ℝ} (hk : 0 ≤ k) (hf : ∀ i, |f i| ≤ k*|sigmoid (η (x i).1)-b (x i).1|) : |(n:ℝ)⁻¹*∑ i, f i| ≤ k*δ := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr hn₀)]
    calc _ ≤ (n:ℝ)⁻¹*(k*(δ*n)) := by
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hf i).trans ?_)) (by positivity)
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left h₃ hk
      _ = _ := by field_simp
  have h₅ : |empirical (fun z => sigmoid (η z)) (fun i => (x i).1)-empirical b (fun i => (x i).1)| ≤ 1*δ := by
    unfold empirical
    rw [← mul_sub,← Finset.sum_sub_distrib]
    exact h₄ zero_le_one fun i => by rw [one_mul]
  have h₆ : |empirical (fun z => sigmoid (η z)^2) (fun i => (x i).1)-empirical (fun z => b z^2) (fun i => (x i).1)| ≤ 2*δ := by
    unfold empirical
    rw [← mul_sub,← Finset.sum_sub_distrib]
    refine h₄ zero_le_two fun i => ?_
    rw [sq_sub_sq,abs_mul]
    have h₇ := hb₁ (x i).1
    refine mul_le_mul_of_nonneg_right (abs_le.mpr ⟨?_,?_⟩) (abs_nonneg _) <;>
      linarith [sigmoid_nonneg (η (x i).1),sigmoid_le_one (η (x i).1),h₇.1,h₇.2]
  have h₇ := hs.mean
  have h₈ := hs.second
  rw [abs_le] at *
  refine ⟨⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2,h₅.1,h₅.2,h₆.1,h₆.2,h₇.1,h₇.2,h₈.1,h₈.2]

/-- The logarithm of a number near the exponential of a nonnegative number. -/
theorem log_close {u m r : ℝ} (hm : 0 ≤ m) (hr : r ≤ 1/2) (h : |u-exp m| ≤ r) : 0 < u ∧ |log u-m| ≤ 2*r := by
  have h₁ : 1 ≤ exp m := one_le_exp hm
  have h₂ := abs_le.mp h
  have hr₀ : 0 ≤ r := (abs_nonneg _).trans h
  have hu : 0 < u := by linarith
  refine ⟨hu,abs_le.mpr ⟨?_,?_⟩⟩
  · have h₃ : exp m*(1-r) ≤ u := by nlinarith
    have h₄ : -(2*r) ≤ log (1-r) := by
      have h₅ := one_sub_inv_le_log_of_pos (show 0 < 1-r by linarith)
      have h₆ : (1-r)⁻¹ ≤ 1+2*r := by
        rw [inv_le_comm₀ (by linarith) (by linarith),← one_div,div_le_iff₀ (by linarith)]
        nlinarith
      linarith
    have h₅ := log_le_log (by nlinarith) h₃
    rw [log_mul (exp_pos m).ne' (by linarith),log_exp] at h₅
    linarith
  · have h₃ : u ≤ exp m*(1+r) := by nlinarith
    have h₄ := log_le_log hu h₃
    rw [log_mul (exp_pos m).ne' (by linarith),log_exp] at h₄
    linarith [log_le_sub_one_of_pos (show 0 < 1+r by linarith)]

end NonparametricBayes.CausalInference
