/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.RadialLog

/-! # Laplace transform with restored total for arbitrary Dirichlet weights
Ray and van der Vaart, EJS 15 (2021), Theorem 1, p. 2225. Shape zero cells are allowed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LaplaceTransform

variable {I : Type*} [Fintype I]

def mix (u p : I → ℝ) := ∑ i, u i * p i

def energy (α : I → ℝ≥0) (u : I → ℝ) := ∑ i, (α i : ℝ) * cumulant (u i)

theorem abs_mix_le {α : I → ℝ≥0} {p u : I → ℝ} {d : ℝ} (hp : OnFace α p)
    (hu : ∀ i, |u i| ≤ d) : |mix u p| ≤ d := by
  unfold mix
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, d*p i := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul,abs_of_nonneg (hp.2 i).1]
      exact mul_le_mul_of_nonneg_right (hu i) (hp.2 i).1
    _ = d := by rw [← Finset.mul_sum, hp.1, mul_one]

theorem integral_gammaCell_eq_exp_cumulant {x : ℝ} (a : ℝ≥0) (hx : x < 1) :
    (∫ y, exp (x*y) ∂gammaCell a) = exp (a*cumulant x) := by
  change mgf id (gammaCell a) x = _
  rw [mgf_gammaCell_eq _ hx,rpow_def_of_pos (sub_pos.mpr hx),← exp_neg,cumulant]
  congr 1
  ring

theorem integral_dirichletLaw_eq_exp_energy {α : I → ℝ≥0} (ha : ∃ i, 0 < α i) {u : I → ℝ}
    {d : ℝ} (hu : ∀ i, |u i| ≤ d) (hd : d < 1) :
    (∫ p, exp ((↑(∑ i, α i) : ℝ) * cumulant (mix u p)) ∂dirichletLaw α) =
      exp (energy α u) := by
  let F := fun y : I → ℝ => exp (mix u y)
  have hm : Measurable F := by unfold F mix; fun_prop
  have he : (∫ y, F y ∂Measure.pi (fun i => gammaCell (α i))) = exp (energy α u) := by
    unfold F mix energy
    simp_rw [exp_sum]
    rw [integral_fintype_prod_eq_prod (f := fun i (y : ℝ) => exp (u i*y))]
    exact Finset.prod_congr rfl fun i _ => integral_gammaCell_eq_exp_cumulant _
        ((le_abs_self _).trans_lt ((hu i).trans_lt hd))
  rw [← map_restoreMass_eq_pi_gammaCell,integral_map measurable_restoreMass.aemeasurable
    hm.aestronglyMeasurable] at he
  have hi : Integrable (fun z => F (restoreMass z))
      ((dirichletLaw α).prod (gammaCell (∑ i, α i))) := by
    by_contra h
    exact (exp_pos _).ne' (he.symm.trans (integral_undef h))
  rw [integral_prod _ hi] at he
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards [dirichletLaw_onFace ha] with p hp
  rw [← integral_gammaCell_eq_exp_cumulant _
      ((le_abs_self _).trans_lt ((abs_mix_le hp hu).trans_lt hd))]
  simp only [F, mix,restoreMass,Finset.sum_mul,mul_assoc]

end NonparametricBayes.LaplaceTransform
