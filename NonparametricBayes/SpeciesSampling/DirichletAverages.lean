/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.SpeciesSampling.GammaMoments
import NonparametricBayes.SpeciesSampling.WeakTools
import EmpiricalProcess.Probability.LindebergFeller
import EmpiricalProcess.CubeRoot.Bootstrap

/-! # Averages with Dirichlet weights
Used for GV (2017), Lemma 14.39, p. 471, and Franssen and van der Vaart (2022), Theorem 1. A row consists of independent points in any measurable space with independent gamma weights. The weighted average of a class of functions, centered at its mean, has Gaussian limits for finitely many functions. The weights can have different parameters, zero included, and the points can have different laws. The conditions are limits of averaged second moments and a Lindeberg condition for an envelope.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonparametricBayes.DirichletAverages
open GammaMoments

variable {T Θ : Type*} [MeasurableSpace Θ]

/-- The square of a number above a threshold, and zero below it. -/
def excess (R x : ℝ) : ℝ := {x : ℝ | R < x}.indicator (fun x => x^2) x

theorem excess_nonneg (R x : ℝ) : 0 ≤ excess R x := indicator_nonneg (fun _ _ => sq_nonneg _) _

theorem excess_anti {R R' : ℝ} (h : R ≤ R') (x : ℝ) : excess R' x ≤ excess R x := by
  unfold excess
  by_cases h' : R' < x
  · rw [indicator_of_mem (s := {x : ℝ | R' < x}) h',indicator_of_mem (s := {x : ℝ | R < x}) (h.trans_lt h')]
  · rw [indicator_of_notMem (s := {x : ℝ | R' < x}) h']
    exact excess_nonneg R x

theorem excess_add_le {R c x : ℝ} (hR : 0 ≤ R) (hc : c ≤ R) : excess (2*R) (x+c) ≤
    4*excess R x := by
  unfold excess
  by_cases h : 2*R < x+c
  · have h₁ : R < x := by linarith
    rw [indicator_of_mem (s := {x : ℝ | 2*R < x}) (a := x+c) h,indicator_of_mem (s := {x : ℝ | R < x}) h₁]
    have h₂ : (x+c)^2 ≤ (2*x)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    exact h₂.trans_eq (by ring)
  · rw [indicator_of_notMem (s := {x : ℝ | 2*R < x}) (a := x+c) h]
    exact mul_nonneg (by norm_num) (excess_nonneg R x)

theorem excess_eq {k r x : ℝ} (hk : 0 < k) : excess r (k*x) = k^2*excess (r/k) x := by
  unfold excess
  by_cases h : r < k*x
  · rw [indicator_of_mem (s := {x : ℝ | r < x}) (a := k*x) h,indicator_of_mem (s := {x : ℝ | r/k < x}) ((div_lt_iff₀' hk).mpr h)]
    ring
  · rw [indicator_of_notMem (s := {x : ℝ | r < x}) (a := k*x) h,indicator_of_notMem (s := {x : ℝ | r/k < x}) (fun h' => h ((div_lt_iff₀' hk).mp h')),mul_zero]

variable {m : ℕ → ℕ} (a : ∀ n, Fin (m n) → ℝ≥0) (ρ : ∀ n, Fin (m n) → Measure Θ) (φ : Θ → T → ℝ)

/-- The law of a row of independent weights and points. -/
def rowLaw (n : ℕ) : Measure (Fin (m n) → ℝ × Θ) := Measure.pi fun i => (gammaCell (a n i)).prod (ρ n i)

/-- The mean of the weighted average. -/
def center (n : ℕ) (t : T) : ℝ := (∑ i, (a n i : ℝ)*∫ θ, φ θ t ∂ρ n i)/∑ i, (a n i : ℝ)

/-- The scaled sum of the weighted and centered points. -/
def scaledSum (n : ℕ) (x : Fin (m n) → ℝ × Θ) (t : T) : ℝ := (√(n : ℝ))⁻¹*∑ i, (x i).1*(φ (x i).2 t-center a ρ φ n t)

/-- The scaled and centered weighted average. -/
def scaledAverage (n : ℕ) (x : Fin (m n) → ℝ × Θ) (t : T) : ℝ := √(n : ℝ)*((∑ i, (x i).1*φ (x i).2 t)/(∑ i, (x i).1)-center a ρ φ n t)

omit [MeasurableSpace Θ] in
theorem average_identity_eq {n : ℕ} (hn : 0 < n) {k : ℕ} (x : Fin k → ℝ × Θ) (g : Θ → ℝ) (c : ℝ)
    (hs : ∑ i, (x i).1 ≠ 0) :
    √(n : ℝ)*((∑ i, (x i).1*g (x i).2)/(∑ i, (x i).1)-c) = (n : ℝ)/(∑ i, (x i).1)*((√(n : ℝ))⁻¹*∑ i, (x i).1*(g (x i).2-c)) := by
  have h₁ : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have h₂ : ∑ i, (x i).1*(g (x i).2-c) = ∑ i, (x i).1*g (x i).2-(∑ i, (x i).1)*c := by
    rw [Finset.sum_mul,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => mul_sub _ _ _
  rw [h₂]
  generalize ∑ i, (x i).1*g (x i).2 = p at *
  generalize ∑ i, (x i).1 = q at *
  have h₃ : (n : ℝ) = √(n : ℝ)*√(n : ℝ) := (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
  rw [h₃,Real.sqrt_mul_self h₁.le]
  field_simp

/-- The conditions for the limits of the weighted averages. -/
structure Conditions (H : Θ → ℝ) (B : ℝ) (V : T → T → ℝ) (μ : T → ℝ) : Prop where
  measurable : ∀ t, Measurable fun θ => φ θ t
  envelope_measurable : Measurable H
  envelope_nonneg : ∀ θ, 0 ≤ H θ
  envelope : ∀ θ t, abs (φ θ t) ≤ H θ
  square : ∀ n i, MemLp H 2 (ρ n i)
  bounded : ∀ n i, (a n i : ℝ) ≤ B
  total : Tendsto (fun n : ℕ => (∑ i, (a n i : ℝ))/n) atTop (𝓝 1)
  tail : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ᶠ n : ℕ in atTop, (∑ i, (a n i : ℝ)*∫ θ, excess R (H θ) ∂ρ n i)/n ≤ ε
  mean : ∀ t, Tendsto (fun n : ℕ => (∑ i, (a n i : ℝ)*∫ θ, φ θ t ∂ρ n i)/n) atTop (𝓝 (μ t))
  second : ∀ s t, Tendsto (fun n : ℕ => (∑ i, ((a n i : ℝ)*(1+(a n i : ℝ))*(∫ θ, φ θ s*φ θ t ∂ρ n i)-(a n i : ℝ)^2*((∫ θ, φ θ s ∂ρ n i)*(∫ θ, φ θ t ∂ρ n i))) : ℝ)/(n : ℝ)) atTop (𝓝 (V s t))

variable {a ρ φ} {H : Θ → ℝ} {B : ℝ} {V : T → T → ℝ} {μ : T → ℝ} [∀ n i, IsProbabilityMeasure (ρ n i)]

omit [∀ n i, IsProbabilityMeasure (ρ n i)] in
theorem Conditions.memLp (h : Conditions a ρ φ H B V μ) (n : ℕ) (i : Fin (m n)) (t : T) : MemLp (fun θ => φ θ t) 2 (ρ n i) :=
  (h.square n i).of_le (h.measurable t).aestronglyMeasurable (Eventually.of_forall fun θ => by
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    exact (h.envelope θ t).trans (le_abs_self _))

omit [∀ n i, IsProbabilityMeasure (ρ n i)] in
theorem Conditions.tendsto_center (h : Conditions a ρ φ H B V μ) (t : T) :
    Tendsto (fun n => center a ρ φ n t) atTop (𝓝 (μ t)) := by
  have h₁ := (h.mean t).div h.total one_ne_zero
  rw [div_one] at h₁
  refine h₁.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h₂ : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  exact div_div_div_cancel_right₀ h₂ _ _

/-- A bound for the center that does not depend on the function. -/
def centerBound (a : ∀ n, Fin (m n) → ℝ≥0) (ρ : ∀ n, Fin (m n) → Measure Θ) (H : Θ → ℝ) (n : ℕ) : ℝ := (∑ i, (a n i : ℝ)*∫ θ, H θ ∂ρ n i)/∑ i, (a n i : ℝ)

theorem Conditions.center_le (h : Conditions a ρ φ H B V μ) (n : ℕ) (t : T) : abs (center a ρ φ n t) ≤ centerBound a ρ H n := by
  have h₀ : 0 ≤ ∑ i, (a n i : ℝ) := Finset.sum_nonneg fun i _ => (a n i).coe_nonneg
  unfold center centerBound
  rw [abs_div,abs_of_nonneg h₀]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)) h₀
  rw [abs_mul,abs_of_nonneg (a n i).coe_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ (a n i).coe_nonneg
  exact abs_integral_le_integral_abs.trans (integral_mono ((h.memLp n i t).integrable one_le_two).abs ((h.square n i).integrable one_le_two) fun θ => h.envelope θ t)

omit [∀ n i, IsProbabilityMeasure (ρ n i)] in
theorem Conditions.centerBound_nonneg (h : Conditions a ρ φ H B V μ) (n : ℕ) : 0 ≤ centerBound a ρ H n :=
  div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (a n i).coe_nonneg (integral_nonneg h.envelope_nonneg)) (Finset.sum_nonneg fun i _ => (a n i).coe_nonneg)

theorem Conditions.exists_eventually_centerBound_le (h : Conditions a ρ φ H B V μ) : ∃ C : ℝ,
    ∀ᶠ n in atTop, centerBound a ρ H n ≤ C := by
  obtain ⟨R,hR,hR₁⟩ := h.tail 1 one_pos
  refine ⟨R+2/R,?_⟩
  filter_upwards [hR₁,h.total.eventually (lt_mem_nhds (show (1/2 : ℝ) < 1 by norm_num)),eventually_gt_atTop 0] with n h₁ h₂ hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [lt_div_iff₀ hn'] at h₂
  rw [div_le_iff₀ hn'] at h₁
  have hA : 0 < ∑ i, (a n i : ℝ) := by linarith
  have h₃ (i : Fin (m n)) : ∫ θ, H θ ∂ρ n i ≤ R+(∫ θ, excess R (H θ) ∂ρ n i)/R := by
    have hi : Integrable (fun θ => excess R (H θ)) (ρ n i) := integrable_tail (h.square n i) R
    refine (integral_mono ((h.square n i).integrable one_le_two) ((integrable_const R).add (hi.div_const R)) fun θ => le_add_indicator_lt_sq_div hR (H θ)).trans_eq ?_
    change ∫ θ, R+excess R (H θ)/R ∂ρ n i = _
    rw [integral_add (integrable_const R) (hi.div_const R),integral_div]
    simp
  unfold centerBound
  rw [div_le_iff₀ hA]
  calc ∑ i, (a n i : ℝ)*∫ θ, H θ ∂ρ n i ≤ ∑ i, ((a n i : ℝ)*R+(a n i : ℝ)*(∫ θ, excess R (H θ) ∂ρ n i)/R) := Finset.sum_le_sum fun i _ => (mul_le_mul_of_nonneg_left (h₃ i) (a n i).coe_nonneg).trans_eq (by ring)
    _ = (∑ i, (a n i : ℝ))*R+(∑ i, (a n i : ℝ)*∫ θ, excess R (H θ) ∂ρ n i)/R := by rw [Finset.sum_add_distrib,Finset.sum_mul,Finset.sum_div]
    _ ≤ (∑ i, (a n i : ℝ))*R+(2*∑ i, (a n i : ℝ))/R := add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith) hR.le)
    _ = (R+2/R)*∑ i, (a n i : ℝ) := by ring

end NonparametricBayes.DirichletAverages
end
