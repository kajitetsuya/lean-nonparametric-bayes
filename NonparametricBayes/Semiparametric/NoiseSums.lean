/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.EntropyChain
public import NonparametricBayes.Contraction.Product
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! # Exponential moments of noise sums and centered sums
Monard, Nickl, and Paternain, Annals of Statistics, DOI 10.1214/21-AOS2082, Section 4, journal pp. 3269–3274 (PDF pp. 15–20). The design points are independent with a common law, and the noise is standard normal in a finite-dimensional space. A bounded integrand gives Gaussian moments at every argument. A small mean square gives a better bound at small arguments.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.NonlinearInverseProblem
open Chain

variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {n : ℕ}

/-- One design point with standard normal noise. -/
def pairLaw (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (Λ : Measure X) : Measure (X × V) := Λ.prod (stdGaussian V)

/-- Independent design points and noise. -/
def noiseLaw (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (Λ : Measure X) (n : ℕ) : Measure (Fin n → X × V) :=
  Measure.pi fun _ => pairLaw V Λ

theorem isProbabilityMeasure_pairLaw (Λ : Measure X) [IsProbabilityMeasure Λ] :
    IsProbabilityMeasure (pairLaw V Λ) := by
  unfold pairLaw;infer_instance

attribute [instance] isProbabilityMeasure_pairLaw

theorem isProbabilityMeasure_noiseLaw (Λ : Measure X) [IsProbabilityMeasure Λ] :
    IsProbabilityMeasure (noiseLaw V Λ n) := by
  unfold noiseLaw;infer_instance

attribute [instance] isProbabilityMeasure_noiseLaw

theorem inner_law_eq (v : V) : (stdGaussian V).map (fun e => inner ℝ e v) =
    gaussianReal 0 (‖v‖^2).toNNReal := by
  have h : (fun e : V => inner ℝ e v) = innerSL ℝ v := funext fun e => real_inner_comm _ _
  rw [h,IsGaussian.map_eq_gaussianReal (innerSL ℝ v),integral_strongDual_stdGaussian,
    variance_dual_stdGaussian,innerSL_apply_norm]

theorem lintegral_stdGaussian_eq (v : V) (t : ℝ) :
    ∫⁻ e, ENNReal.ofReal (exp (t*inner ℝ e v)) ∂stdGaussian V = ENNReal.ofReal (exp (t^2*‖v‖^2/2)) := by
  have hl : HasLaw (fun e : V => inner ℝ e v) (gaussianReal 0 (‖v‖^2).toNNReal) (stdGaussian V) :=
    ⟨by fun_prop,inner_law_eq v⟩
  have hm : mgf (fun e : V => inner ℝ e v) (stdGaussian V) t = exp (t^2*‖v‖^2/2) := by
    rw [mgf_gaussianReal hl,coe_toNNReal _ (sq_nonneg _),zero_mul,zero_add]
    congr 1
    ring
  have hi : Integrable (fun e : V => exp (t*inner ℝ e v)) (stdGaussian V) :=
    mgf_pos_iff.mp (by rw [hm];exact exp_pos _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (exp_pos _).le)]
  exact congrArg ENNReal.ofReal hm

/-- The sum of the inner products of the noise with a function of the design. -/
def noiseSum (r : X → V) (ω : Fin n → X × V) : ℝ := ∑ i, inner ℝ (ω i).2 (r (ω i).1)

/-- The centered sum of a function of the design. -/
def centeredSum (Λ : Measure X) (q : X → ℝ) (ω : Fin n → X × V) : ℝ := ∑ i, (q (ω i).1-∫ x, q x ∂Λ)

theorem noiseSum_measurable {r : X → V} (hr : Measurable r) : Measurable (noiseSum (n := n) r) := by
  unfold noiseSum
  fun_prop

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
theorem centeredSum_measurable (Λ : Measure X) {q : X → ℝ} (hq : Measurable q) :
    Measurable (centeredSum (V := V) (n := n) Λ q) := by
  unfold centeredSum
  fun_prop

variable {Λ : Measure X} [IsProbabilityMeasure Λ]

/-- The exponential moment of a sum over independent coordinates. -/
theorem sum_moment_eq {f : X × V → ℝ} (hf : Measurable f) (t : ℝ) :
    expMoment (noiseLaw V Λ n) (fun ω => ∑ i, f (ω i)) t =
      (∫⁻ p, ENNReal.ofReal (exp (t*f p)) ∂pairLaw V Λ)^n := by
  have h (ω : Fin n → X × V) : ENNReal.ofReal (exp (t*∑ i, f (ω i))) =
      ∏ i, ENNReal.ofReal (exp (t*f (ω i))) := by
    rw [Finset.mul_sum,exp_sum,ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le]
  simp_rw [expMoment,h]
  rw [noiseLaw,lintegral_pi_prod (P := fun _ : Fin n => pairLaw V Λ)
    (f := fun _ p => ENNReal.ofReal (exp (t*f p))) fun _ => by fun_prop]
  simp

theorem noise_moment_eq {r : X → V} (hr : Measurable r) (t : ℝ) :
    expMoment (noiseLaw V Λ n) (noiseSum r) t =
      (∫⁻ x, ENNReal.ofReal (exp (t^2*‖r x‖^2/2)) ∂Λ)^n := by
  have h :=
      sum_moment_eq (Λ := Λ) (n := n) (f := fun p : X × V => inner ℝ p.2 (r p.1)) (by fun_prop) t
  refine h.trans ?_
  congr 1
  rw [pairLaw,lintegral_prod _ (by fun_prop)]
  exact lintegral_congr fun x => lintegral_stdGaussian_eq (r x) t

theorem power_exp_eq (c : ℝ) : (ENNReal.ofReal (exp c))^n = ENNReal.ofReal (exp (n*c)) := by
  rw [← ENNReal.ofReal_pow (exp_pos _).le,← exp_natCast_mul]

/-- A bounded integrand gives Gaussian exponential moments. -/
theorem noise_gaussian {r : X → V} (hr : Measurable r) {s : ℝ} (h : ∀ x, ‖r x‖ ≤ s) :
    Gaussian (noiseLaw V Λ n) (noiseSum r) (√n*s) := fun t => by
  rw [noise_moment_eq hr]
  have h₁ : ∫⁻ x, ENNReal.ofReal (exp (t^2*‖r x‖^2/2)) ∂Λ ≤ ENNReal.ofReal (exp (t^2*s^2/2)) := by
    refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)).trans_eq
      (by rw [lintegral_const,measure_univ,mul_one])
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h x) 2) (sq_nonneg t)
    linarith
  refine (pow_le_pow_left₀ bot_le h₁ n).trans_eq ?_
  rw [power_exp_eq,mul_pow,sq_sqrt (Nat.cast_nonneg n)]
  congr 2
  ring

/-- A small mean square controls the exponential moments at small arguments. -/
theorem noise_le {r : X → V} (hr : Measurable r) {B m t : ℝ} (h : ∀ x, ‖r x‖ ≤ B)
    (ht : t^2*B^2 ≤ 2) (hm : ∫ x, ‖r x‖^2 ∂Λ ≤ m) :
    expMoment (noiseLaw V Λ n) (noiseSum r) t ≤ ENNReal.ofReal (exp (n*(t^2*m))) := by
  rw [noise_moment_eq hr,← power_exp_eq]
  refine pow_le_pow_left₀ bot_le ?_ n
  have hb (x) : ‖r x‖^2 ≤ B^2 := pow_le_pow_left₀ (norm_nonneg _) (h x) 2
  have hi : Integrable (fun x => ‖r x‖^2) Λ := Integrable.of_bound (by fun_prop) (B^2)
    (ae_of_all _ fun x => by rw [norm_of_nonneg (sq_nonneg _)];exact hb x)
  have hp (x) : exp (t^2*‖r x‖^2/2) ≤ 1+t^2*‖r x‖^2 := by
    have h₁ : 0 ≤ t^2*‖r x‖^2/2 := by positivity
    have h₂ : t^2*‖r x‖^2/2 ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left (hb x) (sq_nonneg t)]
    have h₃ := abs_exp_sub_one_sub_id_le (abs_le.mpr ⟨by linarith,h₂⟩)
    have h₄ := (abs_le.mp h₃).2
    nlinarith
  calc ∫⁻ x, ENNReal.ofReal (exp (t^2*‖r x‖^2/2)) ∂Λ
      ≤ ∫⁻ x, ENNReal.ofReal (1+t^2*‖r x‖^2) ∂Λ := lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hp x)
    _ = ENNReal.ofReal (∫ x, (1+t^2*‖r x‖^2) ∂Λ) := (ofReal_integral_eq_lintegral_ofReal
        ((integrable_const _).add (hi.const_mul _)) (ae_of_all _ fun x => add_nonneg zero_le_one (mul_nonneg (sq_nonneg _) (sq_nonneg _)))).symm
    _ ≤ _ := by
      rw [integral_add (integrable_const _) (hi.const_mul _),integral_const_mul]
      simp only [integral_const,probReal_univ,smul_eq_mul,mul_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have h₁ := mul_le_mul_of_nonneg_left hm (sq_nonneg t)
      have h₂ := add_one_le_exp (t^2*m)
      linarith

/-- Hoeffding's bound for centered sums. -/
theorem centered_gaussian {q : X → ℝ} (hq : Measurable q) {s : ℝ} (h : ∀ x, |q x| ≤ s) :
    Gaussian (noiseLaw V Λ n) (centeredSum Λ q) (√n*s) := fun t => by
  have hs : 0 ≤ s := by
    obtain ⟨x⟩ := Λ.nonempty_of_neZero
    exact (abs_nonneg _).trans (h x)
  have h₀ :=
      sum_moment_eq (V := V) (Λ := Λ) (n := n) (f := fun p : X × V => q p.1-∫ x, q x ∂Λ)
        (by fun_prop) t
  refine (le_of_eq h₀).trans ?_
  have h₁ := (hasSubgaussianMGF_of_mem_Icc (μ := Λ) (X := q) (a := -s) (b := s) hq.aemeasurable
    (ae_of_all _ fun x => abs_le.mp (h x)))
  have h₂ : ∫⁻ p, ENNReal.ofReal (exp (t*(q p.1-∫ x, q x ∂Λ))) ∂pairLaw V Λ ≤
      ENNReal.ofReal (exp (t^2*s^2/2)) := by
    rw [pairLaw,lintegral_prod _ (by fun_prop)]
    simp only [lintegral_const,measure_univ,mul_one]
    rw [← ofReal_integral_eq_lintegral_ofReal (h₁.integrable_exp_mul t) (ae_of_all _ fun _ => (exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ((h₁.mgf_le t).trans (le_of_eq ?_))
    congr 1
    have h₃ : ‖s- -s‖ = 2*s := by
      rw [norm_of_nonneg (by linarith)]
      ring
    push_cast
    rw [h₃]
    ring
  refine (pow_le_pow_left₀ bot_le h₂ n).trans_eq ?_
  rw [power_exp_eq,mul_pow,sq_sqrt (Nat.cast_nonneg n)]
  congr 2
  ring

omit [MeasurableSpace X] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem noiseSum_sub (r u : X → V) (ω : Fin n → X × V) :
    noiseSum r ω-noiseSum u ω = noiseSum (fun x => r x-u x) ω := by
  simp only [noiseSum,← Finset.sum_sub_distrib,inner_sub_right]

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] [IsProbabilityMeasure Λ] in
theorem centeredSum_sub {q u : X → ℝ} (hq : Integrable q Λ) (hu : Integrable u Λ) (ω : Fin n → X × V) :
    centeredSum Λ q ω-centeredSum Λ u ω = centeredSum Λ (fun x => q x-u x) ω := by
  simp only [centeredSum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_sub hq hu]
  ring

end NonparametricBayes.NonlinearInverseProblem
