/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.BoundedTilt
public import NonparametricBayes.Series.StableGeometry

/-! # Stability modulo constants for log-linear sieves
GV (2017), Theorem 9.1 and Lemmas 9.2–9.4, pp. 234–237.
The deterministic hypotheses involve only a common reference
law, the raw functions, and the parameter metric.
-/
@[expose] public section
open MeasureTheory Set Real
open scoped ENNReal
namespace NonparametricBayes
open Hellinger
variable {X E : Type*} [MeasurableSpace X] [PseudoMetricSpace E]
    {μ P Q : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {M D U t : ℝ} {f g : X → ℝ}

theorem BoundedTilt.finiteKL_and_toReal_kl_le_exp_mul (hp : BoundedTilt μ P f M)
    (hq : BoundedTilt μ Q g M)
    (h : squareEnergy μ (fun x => f x-g x) ≤ ENNReal.ofReal t) (ht : 0 ≤ t) :
    FiniteKL P Q ∧ (kl P Q).toReal ≤ exp (4*M)*t := by
  obtain ⟨hk,he⟩ := hp.finiteKL_and_kl_le hq
  have hl := he.trans (mul_le_mul' le_rfl h)
  rw [← ENNReal.ofReal_mul (exp_pos _).le] at hl
  exact ⟨hk,(ENNReal.toReal_mono ENNReal.ofReal_ne_top hl).trans_eq
    (ENNReal.toReal_ofReal (by positivity))⟩

theorem BoundedTilt.root_le (hp : BoundedTilt μ P f M) (hq : BoundedTilt μ Q g M)
    (hd : 0 ≤ D) (hu : 0 ≤ U) (ht : 0 ≤ t) (hc : exp (4*M)*D ≤ U^2)
    (h : squareEnergy μ (fun x => f x-g x) ≤ ENNReal.ofReal (D*t^2)) :
    √(hellingerSq P Q).toReal ≤ U*t := by
  obtain ⟨hk,he⟩ := hp.finiteKL_and_toReal_kl_le_exp_mul hq h (by positivity)
  apply (sqrt_le_iff).mpr
  refine ⟨by positivity,(ENNReal.toReal_mono hk.ne (hellingerSq_le_kl _ _)).trans (he.trans ?_)⟩
  rw [← mul_assoc,mul_pow]
  exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)

theorem BoundedTilt.le_root (hp : BoundedTilt μ P f M) (hq : BoundedTilt μ Q g M)
    (hd : 0 ≤ D) (hu : 0 ≤ U) (hc : D*(4*exp (2*M)) ≤ U^2)
    (h : ∀ c : ℝ, ENNReal.ofReal (t^2) ≤ ENNReal.ofReal D *
      squareEnergy μ (fun x => f x-g x-c)) :
    t ≤ U*√(hellingerSq P Q).toReal := by
  obtain ⟨c,he⟩ := hp.energy_le hq
  have hl := (h c).trans (mul_le_mul' le_rfl he)
  rw [← mul_assoc,← ENNReal.ofReal_mul hd] at hl
  have hm := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (hellingerSq_ne_top _ _)) hl
  rw [ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)] at hm
  apply le_of_sq_le_sq _ (by positivity : 0 ≤ U*√(hellingerSq P Q).toReal)
  rw [mul_pow,sq_sqrt ENNReal.toReal_nonneg]
  exact hm.trans (mul_le_mul_of_nonneg_right hc ENNReal.toReal_nonneg)

/-- On `S`, the `L²` distance between log densities, modulo constants, is within a factor `D` of
the squared parameter distance in units of `σ`. -/
def StableLogFamily (μ : Measure X) (F : E → X → ℝ) (S : Set E) (D σ : ℝ) : Prop :=
  ∀ θ ∈ S, ∀ η ∈ S,
    squareEnergy μ (fun x => F θ x-F η x) ≤ ENNReal.ofReal (D*(dist θ η/σ)^2) ∧
    ∀ c : ℝ, ENNReal.ofReal ((dist θ η/σ)^2) ≤ ENNReal.ofReal D *
      squareEnergy μ (fun x => F θ x-F η x-c)

variable [MeasurableSpace E] {prior : Measure E} {q : E → Measure X} [∀ θ, IsProbabilityMeasure (q θ)]
    {F : E → X → ℝ} {S : Set E} {z : E} {σ r v C : ℝ} {d : ℕ}

theorem StableLogFamily.localGeometry (h : StableLogFamily μ F S D σ)
    (hp : BoundedTilt μ P f M) (hq : ∀ θ ∈ S, BoundedTilt μ (q θ) (F θ) M)
    (hu : 1 ≤ U) (hd : 0 ≤ D) (hs : 0 < σ) (hr : 0 < r)
    (hu₁ : exp (4*M)*D ≤ U^2) (hu₂ : D*(4*exp (2*M)) ≤ U^2)
    (hz : z ∈ S) (ha : squareEnergy μ (fun x => f x-F z x) ≤ ENNReal.ofReal (D*r^2))
    (hc : 0 ≤ C) (hg : BallGrowth prior S C d)
    (hv : C*(1+8*(4*U^2*(2+U)))^d ≤ exp v) (he : (d:ℝ) ≤ v)
    (ht : 4*exp (4*M)*D*r^2 ≤ t) :
    LocalGeometry P q prior S (fun θ => √(hellingerSq P (q θ)).toReal) r v t := by
  have hu' : 0 ≤ U := zero_le_one.trans hu
  refine localGeometry_of_stable hu hs hr hz hc hg hv he ?_
    (hp.root_le (hq z hz) hd hu' hr.le hu₁ ha) ?_ ?_
  · intro θ hθ hdist
    have hj : dist z θ/σ ≤ r := by
      rw [dist_comm,div_le_iff₀ hs,mul_comm]
      exact hdist
    have hl := (h z hz θ hθ).1.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hj 2) hd))
    have hk := (squareEnergy_triangle μ (h := F θ) hp.1 (hq z hz).1).trans
      (mul_le_mul' le_rfl (add_le_add ha hl))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← show ENNReal.ofReal 2 = 2 by norm_num,← ENNReal.ofReal_mul (by norm_num)] at hk
    obtain ⟨hf,hb⟩ := hp.finiteKL_and_toReal_kl_le_exp_mul (hq θ hθ) hk (by positivity)
    exact ⟨hf,hb.trans (by linarith)⟩
  · intro θ hθ
    exact (hq θ hθ).le_root (hq z hz) hd hu' hu₂ (h θ hθ z hz).2
  intro θ hθ η hη
  exact (hq θ hθ).root_le (hq η hη) hd hu' (by positivity) hu₁ (h θ hθ η hη).1

end NonparametricBayes
