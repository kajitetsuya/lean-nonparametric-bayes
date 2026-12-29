/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.RadialEnergy

/-! # Weighted Gaussian comparison with a vanishing remainder
Ray and van der Vaart, EJS 15 (2021), Theorem 1, p. 2225. No lower bound on the projected variance.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LaplaceTransform

variable {I : Type*} [Fintype I]

def error (a d b : ℝ) := (8/a + 2*d*b)*exp (18*b)

/-- Uniform over all directions with the specified energy and maximum. -/
theorem abs_integral_dirichletLaw_le_error {α : I → ℝ≥0} (ha : ∃ i, 0 < α i) {u : I → ℝ}
    {d b : ℝ} (hu : ∀ i, |u i| ≤ d) (hd : d ≤ 1/6)
    (hz : ∑ i, (α i : ℝ)*u i = 0) (hb : quad α u ≤ b) :
    |(∫ p, exp (mass α * mix u p) ∂dirichletLaw α) - exp (quad α u / 2)| ≤
      error (mass α) d b := by
  have h (i : I) := (hu i).trans hd
  have h₀ := (quad_nonneg α u).trans hb
  have hd₀ : 0 ≤ d := by
    obtain ⟨i,_⟩ := ha
    exact (abs_nonneg _).trans (hu i)
  have hm := mass_pos ha
  have he (c : ℝ) (hc : |c| ≤ 3) : energy α (fun i => c*u i) ≤ 18*b :=
    (energy_le_quad h hc hz).trans (by linarith)
  have he₁ : energy α u ≤ 18*b := by simpa using he 1 (by norm_num)
  have he₂ : energy α (fun i => -u i) ≤ 18*b := by simpa using he (-1) (by norm_num)
  refine (abs_sub_le _ (exp (energy α u)) _).trans ?_
  unfold error
  rw [add_mul]
  refine add_le_add ((abs_integral_dirichletLaw_le_mass ha h).trans ?_)
    ((exp_gap_le he₁ (by linarith : quad α u/2 ≤ 18*b)).trans ?_)
  · refine (mul_le_mul_of_nonneg_left (add_le_add (exp_le_exp.mpr (he 3 (by norm_num)))
      (exp_le_exp.mpr he₂)) (by positivity : 0 ≤ 4/mass α)).trans ?_
    exact le_of_eq (by ring)
  · exact mul_le_mul_of_nonneg_right ((abs_energy_le hu (by linarith) hz).trans
      (mul_le_mul_of_nonneg_left hb (by positivity))) (exp_pos _).le

theorem error_tendsto {J : Type*} {l : Filter J} {a d : J → ℝ}
    (ha : Tendsto a l atTop) (hd : Tendsto d l (nhds 0)) (b : ℝ) :
    Tendsto (fun j => error (a j) (d j) b) l (nhds 0) := by
  simpa [error] using ((tendsto_const_nhds (x := (8:ℝ))).div_atTop ha |>.add
    ((hd.const_mul 2).mul_const b)).mul_const (exp (18*b))

end NonparametricBayes.LaplaceTransform
