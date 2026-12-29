/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Divergence.SignMoments
public import NonparametricBayes.Divergence.PairSwap
public import NonparametricBayes.Hellinger.Centering

/-! # Symmetrization for moments
GV (2017), Lemma K.4, p. 610. The coordinates need only be integrable.
The conclusions use extended nonnegative integrals and include infinite
higher moments.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes
variable {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]

theorem power_mean_le {f : Ω → ℝ} (hf : Integrable f P) {p : ℝ} (hp : 1 ≤ p) :
    ENNReal.ofReal (|∫ ω, f ω ∂P|^p) ≤ ∫⁻ ω, ENNReal.ofReal (|f ω|^p) ∂P := by
  by_cases he : (∫⁻ ω, ENNReal.ofReal (|f ω|^p) ∂P) = ∞
  · rw [he]; exact le_top
  have h₀ : 0 ≤ p := by linarith
  have hm : AEStronglyMeasurable (fun ω => |f ω|^p) P :=
    (Real.continuous_rpow_const h₀).comp_aestronglyMeasurable hf.abs.aestronglyMeasurable
  have hn : 0 ≤ᵐ[P] fun ω => |f ω|^p := .of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hi := (lintegral_ofReal_ne_top_iff_integrable hm hn).mp he
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn]
  apply ENNReal.ofReal_le_ofReal
  exact (Real.rpow_le_rpow (abs_nonneg _) abs_integral_le_integral_abs h₀).trans
    ((convexOn_rpow hp).map_integral_le (Real.continuous_rpow_const h₀).continuousOn
      isClosed_Ici (.of_forall fun _ => abs_nonneg _) hf.abs hi)

/-- Subtract an independent copy of an integrable centered variable. -/
theorem ghost_moment_le {f : Ω → ℝ} (hm : Measurable f) (hf : Integrable f P)
    (hz : (∫ ω, f ω ∂P) = 0) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ ω, ENNReal.ofReal (|f ω|^p) ∂P) ≤
      ∫⁻ z, ENNReal.ofReal (|f z.1 - f z.2|^p) ∂P.prod P := by
  have hu : Measurable (fun z : Ω × Ω => ENNReal.ofReal (|f z.1 - f z.2|^p)) := by fun_prop
  rw [lintegral_prod _ hu.aemeasurable]
  apply lintegral_mono
  intro ω
  have he := power_mean_le (f := fun z => f ω - f z) ((integrable_const _).sub hf) hp
  rw [integral_sub (integrable_const _) hf, hz, sub_zero, integral_const, probReal_univ, one_smul] at he
  exact he

/-- Reversing a prescribed set of pairs has precisely the effect of
signing the vector of differences. -/
theorem signed_ghost_integral_eq {X : I → Ω → ℝ} (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X P) (s : I → Bool) {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    (∫⁻ z, h (signedSum (fun i => X i z.1 - X i z.2) s) ∂P.prod P) =
      ∫⁻ z, h ((∑ i, X i z.1) - ∑ i, X i z.2) ∂P.prod P := by
  let Q := fun i => P.map (X i)
  have hQ (i) : IsProbabilityMeasure (Q i) :=
    ⟨by unfold Q; rw [Measure.map_apply (hm i) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  let F := fun z : Ω × Ω => fun i => (X i z.1, X i z.2)
  let g := fun z : I → ℝ × ℝ => fun i => if s i then z i else (z i).swap
  let w := fun z : I → ℝ × ℝ => h ((∑ i, (z i).1) - ∑ i, (z i).2)
  have hF : Measurable F := by unfold F; fun_prop
  have hg : Measurable g := by
    apply Measurable.of_eval
    intro i
    cases hs : s i <;> simp only [g,hs,ite_true,Bool.false_eq_true,ite_false] <;> fun_prop
  have hw : Measurable w := by unfold w; fun_prop
  have he : ((P.prod P).map F).map g = (P.prod P).map F := by
    rw [show (P.prod P).map F = _ from iid_pairs_map hm hi]
    exact swap_pairs_eq Q s
  have ht := congrArg (fun μ => ∫⁻ z, w z ∂μ) he
  simp only [lintegral_map hw hg, lintegral_map hw hF, lintegral_map
    (show Measurable (fun z => w (g z)) from hw.comp hg) hF] at ht
  apply Eq.trans _ ht
  apply lintegral_congr
  intro z
  unfold w
  rw [← Finset.sum_sub_distrib, signedSum]
  apply congrArg h
  apply Finset.sum_congr rfl
  intro i _
  cases hs : s i <;> simp [g,F,hs,neg_sub]

end NonparametricBayes
