/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.GeometryContraction
public import NonparametricBayes.Contraction.HellingerTriangle

/-! # Normalized parameter distances and Hellinger contraction
GV (2017), Theorem 9.1, pp. 234–237. A changing scale σ absorbs
the normalization of the coefficient norm. No interior assumption
on the approximating point is needed.
-/
@[expose] public section
open MeasureTheory Set Metric Real
open scoped ENNReal
namespace NonparametricBayes
open Hellinger
variable {E X : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [MeasurableSpace X]
    {P : Measure X} [IsProbabilityMeasure P] {q : E → Measure X}
    [∀ θ, IsProbabilityMeasure (q θ)] {prior : Measure E} {S : Set E}
    {r v t U σ C : ℝ} {d : ℕ} {z : E}

theorem localGeometry_of_stable (hu : 1 ≤ U) (hs : 0 < σ) (hr : 0 < r)
    (hz : z ∈ S) (hc : 0 ≤ C) (hg : BallGrowth prior S C d)
    (hv : C*(1+8*(4*U^2*(2+U)))^d ≤ exp v) (hd : (d:ℝ) ≤ v)
    (hk : ∀ θ ∈ S, dist θ z ≤ σ*r → FiniteKL P (q θ) ∧ (kl P (q θ)).toReal ≤ t)
    (ha : √(hellingerSq P (q z)).toReal ≤ U*r)
    (hl : ∀ θ ∈ S, dist θ z/σ ≤ U*√(hellingerSq (q θ) (q z)).toReal)
    (hb : ∀ θ ∈ S, ∀ η ∈ S, √(hellingerSq (q θ) (q η)).toReal ≤ U*(dist θ η/σ)) :
    LocalGeometry P q prior S (fun θ => √(hellingerSq P (q θ)).toReal) r v t := by
  have hu' : 0 < U := lt_of_lt_of_le zero_lt_one hu
  let w := σ*r/(4*U)
  have hw : 0 < w := by unfold w; positivity
  refine ⟨z,w,4*U^2*(2+U),C,d,hz,hw,by positivity,hc,hg,hv,hd,?_,?_,?_⟩
  · intro θ hθ
    exact hk θ hθ.1 ((mem_ball.mp hθ.2).le.trans
      (div_le_self (by positivity) (by linarith)))
  · intro θ _
    exact (sq_sqrt ENNReal.toReal_nonneg).le
  intro j hj
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hjr : r ≤ j*r := le_mul_of_one_le_left hr.le hj'
  constructor
  · intro θ hθ
    have he := hellinger_triangle (q θ) P (q z)
    rw [hellingerSq_symm (q θ) P] at he
    have ht : √(hellingerSq P (q θ)).toReal ≤ 2*(j*r) := hθ.2.2
    have hm : √(hellingerSq (q θ) (q z)).toReal ≤ (2+U)*(j*r) := by
      linarith [mul_le_mul_of_nonneg_left hjr hu'.le]
    calc
      dist θ z ≤ U*((2+U)*(j*r))*σ := (div_le_iff₀ hs).mp
        ((hl θ hθ.1).trans (mul_le_mul_of_nonneg_left hm hu'.le))
      _ = 4*U^2*(2+U)*(j*w) := by unfold w; field_simp
  intro θ hθ η hη h
  have ht : √(hellingerSq (q θ) (q η)).toReal ≤ j*r/4 := calc
    _ ≤ U*(dist θ η/σ) := hb θ hθ.1 η hη.1
    _ ≤ U*(j*w/σ) := by gcongr
    _ = j*r/4 := by unfold w; field_simp
  have hm := pow_le_pow_left₀ (sqrt_nonneg _) ht 2
  rw [sq_sqrt ENNReal.toReal_nonneg] at hm
  linarith [sq_nonneg ((j:ℝ)*r)]

end NonparametricBayes
