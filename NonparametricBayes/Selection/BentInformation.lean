/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.BentShift

/-! # Uniform information and test constants
Han, arXiv:1704.07513v3, Assumption A, Lemma 2.1, PDF pp. 5–6.
Here c₁ = c₃ = κg = 1, c₂ = 1/10, κΓ = d₀ = 0. One can use
c₅ = c₇ = 1/160, c₆ = 2, with separate error bounds.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LatticeCounterexample

variable {n : ℝ}

theorem experiment_bounds (hn : 0 ≤ n) (N : ℕ) (f g : Signal) :
    let L := fun x => shiftScore (shift N n f) x - shiftScore (shift N n g) x
    let K := ∫ x, L x ∂sample N n f
    Integrable L (sample N n f) ∧ n*(loss N f g)^2/10 ≤ K ∧ K ≤ n*(loss N f g)^2 ∧
    ∀ t : ℝ, (∫⁻ x, ENNReal.ofReal (exp (t*(L x-K))) ∂sample N n f) ≤
      ENNReal.ofReal (exp (t^2*(n*(loss N f g)^2))) := by
  intro L K
  obtain ⟨hi,he⟩ := shift_information (shift N n f) (shift N n g)
  obtain ⟨hl,hu⟩ := distortion_bounds hn N f g
  have hk : K = designSum (shift N n g) (shift N n f)/2 := he
  refine ⟨hi,by linarith,by linarith,fun t => ?_⟩
  rw [hk]
  unfold L sample
  rw [lintegral_shiftLaw_eq]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
    (by linarith [mul_le_mul_of_nonneg_left hu (sq_nonneg t)]))

theorem testable_sample (hn : 0 ≤ n) (N : ℕ) (f g : Signal) :
    let e := ENNReal.ofReal (exp (-(n*(loss N f g)^2/160)))
    Testable (sample N n g) (sample N n) {k | (loss N k f)^2 ≤ (loss N f g)^2/160} e e := by
  intro e
  let A := {k | (loss N k f)^2 ≤ (loss N f g)^2/160}
  let D := designSum (shift N n g) (shift N n f)
  have hl : n*(loss N f g)^2 ≤ 5*D := (distortion_bounds hn N f g).1
  have ha (k) (hk : k ∈ A) : designSum (shift N n f) (shift N n k) ≤ D/4 := by
    change (loss N k f)^2 ≤ (loss N f g)^2/160 at hk
    linarith [(distortion_bounds hn N k f).2,mul_le_mul_of_nonneg_left hk hn,
      mul_nonneg hn (sq_nonneg (loss N f g))]
  obtain ⟨φ,hm,hu,hs,hp⟩ := testable_normal_half_ball_test (shift N n g) (shift N n f)
    (v := 1) one_ne_zero (shift N n) (A := A) (K := sample N n) (fun _ _ => rfl) ha
  have he : ENNReal.ofReal (exp (-(D/(32*((1 : ℝ≥0):ℝ))))) ≤ e := by
    rw [NNReal.coe_one]
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith))
  exact ⟨φ,hm,hu,hs.trans he,fun k hk => (hp k hk).trans he⟩

end NonparametricBayes.LatticeCounterexample
