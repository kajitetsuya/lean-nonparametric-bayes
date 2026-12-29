/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.EmpiricalProjection
public import NonparametricBayes.Dirichlet.BootstrapIntegral

/-! # Laplace comparison for the actual Bayesian bootstrap
Ray and van der Vaart, EJS 15 (2021), Theorem 1, p. 2225, zero base. Measurable coordinates, including tied samples.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LaplaceTransform

open BridgeLimit
variable {X : Type*} [MeasurableSpace X] {n : ℕ} {x : Fin n → X} {f : X → ℝ}

def tilt (x : Fin n → X) (f : X → ℝ) (t : ℝ) (p : ProbabilityMeasure X) :=
  exp (t*√n*(atMeasure f p - empirical f x))

def transform (Q : Measure (ProbabilityMeasure X)) (x : Fin n → X) (f : X → ℝ) (t : ℝ) :=
  ∫ p, tilt x f t p ∂Q

theorem measurable_tilt (x : Fin n → X) (hf : Measurable f) (t : ℝ) :
    Measurable (tilt x f t) :=
  (measurable_const.mul ((measurable_atMeasure hf).sub measurable_const)).exp

theorem atMeasure_eq_mix {p : Fin n → ℝ} (hp : OnFace (ones n) p)
    (x : Fin n → X) (i : Fin n) (hf : Measurable f) :
    atMeasure f (atomicDraw x (ones n) (x i) p) = mix (f ∘ x) p := by
  rw [atMeasure,atomicDraw_coe x _ _ hp,
    integral_atomicMass x (fun j => (hp.2 j).1) hf.stronglyMeasurable]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem ae_abs_atMeasure_le (x : Fin n → X) (i : Fin n) (hf : Measurable f)
    {M : ℝ} (hb : ∀ j, |f (x j)| ≤ M) :
    ∀ᵐ p ∂bayesianBootstrap x i, |atMeasure f p| ≤ M := by
  rw [bayesianBootstrap_eq, ae_map_iff (measurable_atomicDraw _ _ _).aemeasurable
    (measurableSet_le (show Measurable (fun p => |atMeasure f p|) by
      simpa only [Real.norm_eq_abs] using (measurable_atMeasure hf).norm) (measurable_const (a := M)))]
  filter_upwards [dirichletLaw_onFace (a := ones n) ⟨i,zero_lt_one⟩] with p hp
  exact (congrArg abs (atMeasure_eq_mix hp x i hf)).trans_le (abs_mix_le hp hb)

theorem bootstrap_integrable (x : Fin n → X) (i : Fin n) (hf : Measurable f)
    {M : ℝ} (hb : ∀ j, |f (x j)| ≤ M) (t : ℝ) :
    Integrable (tilt x f t) (bayesianBootstrap x i) := by
  have hn := Nat.zero_lt_of_lt i.isLt
  refine Integrable.mono' (integrable_const (exp (|t*√n| * (M+M))))
    (measurable_tilt x hf t).aestronglyMeasurable ?_
  filter_upwards [ae_abs_atMeasure_le x i hf hb] with p hp
  rw [tilt,Real.norm_of_nonneg (exp_pos _).le,exp_le_exp]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hp
    (empirical_le hn hb))) (abs_nonneg _)

theorem transform_eq_integral_dirichletLaw (x : Fin n → X) (i : Fin n) (hf : Measurable f) (t : ℝ) :
    transform (bayesianBootstrap x i) x f t =
      ∫ p, exp (mass (ones n)*mix (direction x f t) p) ∂dirichletLaw (ones n) := by
  rw [transform,bayesianBootstrap_eq,integral_map (measurable_atomicDraw _ _ _).aemeasurable
    (measurable_tilt x hf t).aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [dirichletLaw_onFace (a := ones n) ⟨i,zero_lt_one⟩] with p hp
  rw [tilt,mass_mul_mix_eq_sqrt (Nat.zero_lt_of_lt i.isLt) _ _ _ hp]
  exact congrArg (fun y => exp (t*√n*(y-empirical f x))) (atMeasure_eq_mix hp x i hf)

theorem abs_transform_le_error (x : Fin n → X) (i : Fin n) (hf : Measurable f)
    {M T t b : ℝ} (hb : ∀ j, |f (x j)| ≤ M) (ht : |t| ≤ T)
    (hd : 2*T*(M/√n) ≤ 1/6) (hv : t^2*varianceRow x f ≤ b) :
    |transform (bayesianBootstrap x i) x f t - exp (t^2*varianceRow x f/2)| ≤
      error n (2*T*(M/√n)) b := by
  have hn := Nat.zero_lt_of_lt i.isLt
  rw [transform_eq_integral_dirichletLaw _ i hf,← quad_eq hn]
  have h :=
      abs_integral_dirichletLaw_le_error (α := ones n) ⟨i,zero_lt_one⟩ (abs_direction_le hn hb ht)
        hd
    (direction_centered_eq_zero x f t) ((quad_eq hn x f t).trans_le hv)
  rw [ones_mass_eq] at h ⊢
  exact h

end NonparametricBayes.LaplaceTransform
