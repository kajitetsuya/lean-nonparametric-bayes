/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.RotationStep

/-! # Gaussian separation of two level sets
GV (2017), Theorem 11.20, pp. 319–320. The product of the
two probabilities is bounded directly, without a median term.
No regularity of the distribution of the maximum is needed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
namespace NonparametricBayes

theorem exponential_average_tail_le {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {A : Set Ω} (hA : MeasurableSet A) {m : ℕ} (hm : 0 < m)
    (w : ℕ → Ω → ℝ≥0∞) (hw : ∀ i, Measurable (w i)) (u v : ℝ)
    (hi : ∀ i, (∫⁻ p, w i p ∂ν) ≤ ENNReal.ofReal (exp v))
    (hl : ∀ p ∈ A, ENNReal.ofReal (m * exp (u+v)) ≤ ∑ i ∈ Finset.range m, w i p) :
    ν A ≤ ENNReal.ofReal (exp (-u)) := by
  apply (ENNReal.mul_le_mul_iff_right
    (ENNReal.ofReal_pos.mpr (show 0 < m * exp (u+v) by positivity)).ne'
    ENNReal.ofReal_ne_top).mp
  rw [← setLIntegral_const,← ENNReal.ofReal_mul (by positivity),mul_assoc,← exp_add,
    show u+v + -u = v by ring]
  refine (setLIntegral_mono' hA hl).trans ?_
  rw [lintegral_finsetSum _ (fun i _ => hw i)]
  refine le_trans (Finset.sum_le_sum (fun i _ => (setLIntegral_le_lintegral _ _).trans (hi i))) ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem le_arcWeight (g : E → ℝ) (p : E × E) {T M : ℝ} (hx : g p.1 ≤ T)
    (hy : T+M ≤ g p.2) {h a u : ℝ} {m : ℕ} (he : m*h = π/2)
    (ha : 0 ≤ a) (hc : 0 ≤ cos h) (hu : u ≤ a*((cos h)^m*(T+M)-T)) :
    ENNReal.ofReal (m * exp u) ≤ ∑ i ∈ Finset.range m, arcWeight g h (a*m*(cos h)^i) i p := by
  let f := fun i => g (arcPoint h i p)
  have h₀ : f 0 = g p.1 := by simp [f,arcPoint,ContinuousLinearMap.rotation_apply]
  have h₁ : f m = g p.2 := by simp [f,arcPoint,ContinuousLinearMap.rotation_apply,he]
  let z := fun i : ℕ => a*m*(cos h)^i*(cos h*f (i+1)-f i)
  have hz : m*u ≤ ∑ i ∈ Finset.range m, z i := by
    unfold z
    simp_rw [mul_assoc (a*m)]
    rw [← Finset.mul_sum,rotation_telescope_eq,h₀,h₁,mul_comm a,mul_assoc]
    refine mul_le_mul_of_nonneg_left (hu.trans ?_) (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub (mul_le_mul_of_nonneg_left hy (pow_nonneg hc _)) hx) ha
  have hh := ENNReal.ofReal_le_ofReal (le_exp_sum m z u hz)
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => (exp_pos _).le)] at hh
  exact hh

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] {μ : Measure E} [IsGaussian μ] {g : E → ℝ}

/-- An exponential bound for arbitrary measurable scores admitting
supporting affine functions of variance at most one. -/
theorem gaussian_level_separation_le (hc : (∫ x, x ∂μ) = 0)
    (hg : Measurable g) (hs : HasGaussianSupports μ g)
    {M T : ℝ} (hm : 0 < M) (ht : 0 ≤ T) :
    μ {x | g x ≤ T} * μ {x | T+M < g x} ≤ ENNReal.ofReal (exp (-(M^2/5))) := by
  obtain ⟨m,h,hn,h₀,h₁,he,hu⟩ := exists_rotation_budget hm ht
  have hcos := cos_nonneg_of_mem_Icc (show h ∈ Icc (-(π/2)) (π/2)
    from ⟨by linarith [pi_pos],h₁⟩)
  let a := 2*M/5
  have ha : 0 < a := by unfold a;positivity
  have hi (i : ℕ) : (∫⁻ p, arcWeight g h (a*m*(cos h)^i) i p ∂μ.prod μ) ≤
      ENNReal.ofReal (exp (a^2*π^2/8)) := by
    refine (arcWeight_le hc hs hg (by positivity) h i).trans
      (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_))
    have hle : a*m*(cos h)^i*h ≤ a*(π/2) := by
      rw [← he,← mul_assoc a]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hcos (cos_le_one _))) h₀
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle 2)
      zero_le_two).trans_eq (by ring)
  rw [← Measure.prod_prod]
  apply exponential_average_tail_le
    ((measurableSet_le hg measurable_const).prod (measurableSet_lt measurable_const hg))
    hn _ (fun i => measurable_arcWeight hg _ _ i) _ _ hi
  intro p hp
  apply le_arcWeight g p hp.1 (le_of_lt hp.2) he ha.le hcos
  rwa [add_comm T M]

end NonparametricBayes
