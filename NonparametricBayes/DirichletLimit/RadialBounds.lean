/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.RadialTransform

/-! # Finite-sample Dirichlet transform bounds
Ray and van der Vaart, EJS 15 (2021), Theorem 1, p. 2225. The radial error has order inverse total mass at bounded energy.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LaplaceTransform

variable {I : Type*} [Fintype I]

def mass (α : I → ℝ≥0) : ℝ := ↑(∑ i, α i)

theorem radial_integrable {α : I → ℝ≥0} (ha : ∃ i, 0 < α i) {u : I → ℝ}
    {d : ℝ} (hu : ∀ i, |u i| ≤ d) (hd : d < 1) :
    Integrable (fun p => exp (mass α * cumulant (mix u p))) (dirichletLaw α) ∧
      (∫ p, exp (mass α * cumulant (mix u p)) ∂dirichletLaw α) = exp (energy α u) := by
  refine ⟨?_,integral_dirichletLaw_eq_exp_energy ha hu hd⟩
  by_contra h
  exact (exp_pos _).ne'
      ((integral_dirichletLaw_eq_exp_energy ha hu hd).symm.trans (integral_undef h))

theorem mass_pos {α : I → ℝ≥0} (ha : ∃ i, 0 < α i) : 0 < mass α := by
  obtain ⟨i, hi⟩ := ha
  unfold mass
  exact_mod_cast Finset.sum_pos' (fun j _ => show 0 ≤ α j by positivity) ⟨i,Finset.mem_univ _,hi⟩

theorem dirichlet_integrable {α : I → ℝ≥0} (ha : ∃ i, 0 < α i) {u : I → ℝ}
    {d : ℝ} (hu : ∀ i, |u i| ≤ d) :
    Integrable (fun p => exp (mass α * mix u p)) (dirichletLaw α) := by
  refine Integrable.mono' (integrable_const (exp (mass α*d)))
    (by apply Measurable.aestronglyMeasurable; unfold mix; fun_prop) ?_
  filter_upwards [dirichletLaw_onFace ha] with p hp
  rw [Real.norm_of_nonneg (exp_pos _).le]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (abs_mix_le hp hu)) (mass_pos ha).le)

/-- The upper bound is the transform after gamma restoration. Two more
restored transforms control the difference, also in degenerate directions. -/
theorem abs_integral_dirichletLaw_le_mass {α : I → ℝ≥0} (ha : ∃ i, 0 < α i) {u : I → ℝ}
    (hu : ∀ i, |u i| ≤ 1/6) :
    |(∫ p, exp (mass α * mix u p) ∂dirichletLaw α) - exp (energy α u)| ≤
      4/mass α * (exp (energy α (fun i => 3*u i)) + exp (energy α (fun i => -u i))) := by
  have h₁ (i : I) : |3*u i| ≤ 1/2 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3)]
    linarith [hu i]
  have h₂ (i : I) : |-u i| ≤ 1/6 := by rw [abs_neg]; exact hu i
  obtain ⟨hr, er⟩ := radial_integrable ha hu (by norm_num)
  obtain ⟨hs, es⟩ := radial_integrable ha h₁ (by norm_num)
  obtain ⟨ht, et⟩ := radial_integrable ha h₂ (by norm_num)
  have hi := dirichlet_integrable ha hu
  have hle : (∫ p, exp (mass α * mix u p) ∂dirichletLaw α) ≤ exp (energy α u) := by
    rw [← er]
    apply integral_mono_ae hi hr
    filter_upwards [dirichletLaw_onFace ha] with p hp
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (identity_le ((le_abs_self _).trans_lt ((abs_mix_le hp hu).trans_lt (by norm_num))))
      (mass_pos ha).le)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hle),← er,← es,← et,
    ← integral_sub hr hi,← integral_add hs ht,← integral_const_mul]
  apply integral_mono_ae (hr.sub hi) ((hs.add ht).const_mul _)
  filter_upwards [dirichletLaw_onFace ha] with p hp
  have he := radial_error_le (mass_pos ha) ((abs_mix_le hp hu).trans (by norm_num))
  simpa only [Pi.sub_apply, Pi.add_apply, mix, mul_assoc,Finset.mul_sum,neg_mul,
    Finset.sum_neg_distrib] using he

end NonparametricBayes.LaplaceTransform
