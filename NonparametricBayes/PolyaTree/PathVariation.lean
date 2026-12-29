/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.BinaryMass
public import NonparametricBayes.PolyaTree.BranchRatio

/-! # Path variation from finite masses
GV (2017), Theorem 7.16, pp. 175–176. Uniform bounds on
level distances transfer to the full variation distance by Fatou.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
namespace NonparametricBayes

variable {P Q : Measure (ℕ → Bool)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem lintegral_uniformPaths_eq_ofReal_levelVariation (n : ℕ) (P Q : Measure (ℕ → Bool))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    (∫⁻ x, ENNReal.ofReal (|(pathScale Bool n * P (pathCell x n)).toReal -
        (pathScale Bool n * Q (pathCell x n)).toReal|) ∂uniformPaths Bool) =
      ENNReal.ofReal (levelVariation (binaryMass P) (binaryMass Q) n) := by
  let c := pathScale Bool n
  let f := fun l => ENNReal.ofReal (|binaryMass P l - binaryMass Q l|)
  have he (x : ℕ → Bool) :
      ENNReal.ofReal (|(pathScale Bool n * P (pathCell x n)).toReal -
        (pathScale Bool n * Q (pathCell x n)).toReal|) = c * f (pathNode x n) := by
    unfold f binaryMass Measure.real c
    rw [binaryCell_eq_pathCell,ENNReal.toReal_mul,ENNReal.toReal_mul,← mul_sub,abs_mul,
      abs_of_nonneg ENNReal.toReal_nonneg,ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (pathScale_mem_Ioo_zero Bool n).2.ne]
  simp_rw [he]
  rw [lintegral_const_mul' _ _ (pathScale_mem_Ioo_zero Bool n).2.ne,lintegral_eq_sum_binaryLevel,
      Finset.mul_sum,
    levelVariation,ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hs : c * uniformPaths Bool (binaryCell l) = 1 := by
    obtain ⟨x,hx⟩ := binaryCell_nonempty l
    have hp : pathNode x n = l := by
      rw [← mem_binaryLevel_iff_length_eq.mp hl]
      exact hx
    have hu := binaryCell_eq_pathCell x n
    rw [hp] at hu
    rw [hu]
    exact uniformPaths_cell_eq_one n x
  rw [mul_left_comm,hs,mul_one]

theorem tvDist_le_of_level_bounds (hp : P ≪ uniformPaths Bool) (hq : Q ≪ uniformPaths Bool)
    {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ n, levelVariation (binaryMass P) (binaryMass Q) n ≤ b) :
    tvDist P Q ≤ b := by
  let M := uniformPaths Bool
  let f := fun n (x : ℕ → Bool) =>
    ENNReal.ofReal (|(pathScale Bool n * P (pathCell x n)).toReal -
      (pathScale Bool n * Q (pathCell x n)).toReal|)
  have hm (n) : Measurable (f n) := by
    have ha := (cell_mass_measurable P n).mono ((pathFiltration Bool).le n) le_rfl
    have hc := (cell_mass_measurable Q n).mono ((pathFiltration Bool).le n) le_rfl
    exact (continuous_abs.measurable.comp
      ((measurable_const.mul ha).ennreal_toReal.sub
        (measurable_const.mul hc).ennreal_toReal)).ennreal_ofReal
  have hv : (∫⁻ x, atTop.liminf (fun n => f n x) ∂M) ≤ ENNReal.ofReal b := by
    refine (lintegral_liminf_le hm).trans (liminf_le_of_frequently_le' (.of_forall ?_))
    intro n
    exact (lintegral_uniformPaths_eq_ofReal_levelVariation n P Q).trans_le
        (ENNReal.ofReal_le_ofReal (h n))
  have ht (R : Measure (ℕ → Bool)) [IsProbabilityMeasure R] (hr : R ≪ M) :
      ∀ᵐ x ∂M, Tendsto (fun n => (pathScale Bool n * R (pathCell x n)).toReal)
        atTop (𝓝 (R.rnDeriv M x).toReal) := by
    filter_upwards [tendsto_path_density hr (c := pathScale Bool)
      (fun n => (pathScale_mem_Ioo_zero Bool n).2.ne)
        uniformPaths_cell_eq_one,Measure.rnDeriv_ne_top R M]
      with x hx hn using (ENNReal.tendsto_toReal hn).comp hx
  have hi : Integrable (fun x => |(P.rnDeriv M x).toReal - (Q.rnDeriv M x).toReal|) M :=
    (Measure.integrable_toReal_rnDeriv.sub Measure.integrable_toReal_rnDeriv).abs
  apply (ENNReal.ofReal_le_ofReal_iff hb).mp
  rw [tvDist_eq hp hq,ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => abs_nonneg _)]
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hv
  filter_upwards [ht P hp,ht Q hq] with x hx hy using
    (ENNReal.tendsto_ofReal (hx.sub hy).abs).liminf_eq.symm

end NonparametricBayes
