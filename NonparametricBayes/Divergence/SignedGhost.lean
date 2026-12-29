/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Divergence.GhostMoment

/-! # Integrating the uniform sign average
GV (2017), Lemma K.4, p. 610. The averaging measure is finite and
all random costs are nonnegative, so no higher moment is assumed.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes
variable {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : I → Ω → ℝ}

theorem signedSum_measurable (hm : ∀ i, Measurable (X i)) (s : I → Bool) :
    Measurable (fun ω => signedSum (fun i => X i ω) s) := by
  apply Finset.measurable_sum
  intro i _
  cases s i <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop

theorem ghost_energy_le {p : ℝ} (hp : 0 < p) (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X P) :
    (∫⁻ z, ENNReal.ofReal (|(∑ i, X i z.1) - ∑ i, X i z.2|^p) ∂P.prod P) ≤
      ENNReal.ofReal (2 * Real.exp (p^2/2)) *
        ∫⁻ z, ENNReal.ofReal ((∑ i, (X i z.1 - X i z.2)^2) ^ (p/2)) ∂P.prod P := by
  classical
  let N := Fintype.card (I → Bool)
  let D := fun i (z : Ω × Ω) => X i z.1 - X i z.2
  let F := fun s (z : Ω × Ω) => ENNReal.ofReal (|signedSum (fun i => D i z) s|^p)
  have hD (i) : Measurable (D i) := ((hm i).comp measurable_fst).sub ((hm i).comp measurable_snd)
  have hF (s) : Measurable (F s) :=
    ((continuous_abs.measurable.comp (signedSum_measurable hD s)).pow_const p).ennreal_ofReal
  have h₀ (s) : (∫⁻ z, F s z ∂P.prod P) =
      (∫⁻ z, ENNReal.ofReal (|(∑ i, X i z.1) - ∑ i, X i z.2|^p) ∂P.prod P) :=
    signed_ghost_integral_eq hm hi s (h := fun t => ENNReal.ofReal (|t| ^ p)) (by fun_prop)
  have hn : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  apply (ENNReal.mul_le_mul_iff_right hn (by finiteness)).mp
  let c := ENNReal.ofReal (2 * Real.exp (p^2/2))
  let G := fun z : Ω × Ω => ENNReal.ofReal ((∑ i, (D i z)^2) ^ (p/2))
  calc
    _ = ∑ s, ∫⁻ z, F s z ∂P.prod P := by
      simp only [h₀, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
    _ = ∫⁻ z, ∑ s, F s z ∂P.prod P := (lintegral_finsetSum _ (fun s _ => hF s)).symm
    _ ≤ ∫⁻ z, (N : ℝ≥0∞) * c * G z ∂P.prod P := by
      apply lintegral_mono
      intro z
      have ht := ENNReal.ofReal_le_ofReal (sign_moment_sum_le hp (fun i => D i z))
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_natCast] at ht
      exact ht
    _ = _ := by
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by finiteness) ENNReal.ofReal_ne_top),
        mul_assoc]

end NonparametricBayes
