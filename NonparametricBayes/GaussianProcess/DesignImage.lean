/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.DesignPersistence
public import NonparametricBayes.GaussianProcess.AnchoredDensity
public import NonparametricBayes.GaussianProcess.GaussianInformation

/-! # The empirical Gaussian image in a one-coordinate design
GV (2017), Theorem 11.23, p. 323. The closed linear span of the
paths in the empirical space is a line. Its signed isometric
coordinate is z / √(n+1). All n in this file index n+1 observations.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Metric Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes

theorem gaussian_decentering_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) {r : ℝ} (hr : 0 < r) :
    decentering μ 0 r = 0 := by
  have hz : (0 : E) ∈ closure (range (covDirection μ)) :=
    subset_closure ⟨0,by simp [covDirection]⟩
  apply le_antisymm _ (decentering_nonneg hz hr)
  exact csInf_le ⟨0,zero_mem_lowerBounds_shiftCosts μ 0 r⟩
    (show (0:ℝ) ∈ shiftCosts μ 0 r from
      ⟨0,le_rfl,by norm_num,0,subset_closure (zero_mem_shiftBody le_rfl),by simpa using hr.le⟩)

/-- The radius `a / √(n + 1)`. -/
def designRadius (a : ℝ) (n : ℕ) := a / √((n:ℝ)+1)

def designLine (n : ℕ) : ℝ →L[ℝ] ℝ :=
  (√((n:ℝ)+1))⁻¹ • ContinuousLinearMap.id ℝ ℝ

theorem designLine_apply (n : ℕ) (z : ℝ) : designLine n z = designRadius z n := by
  simp [designLine,designRadius,div_eq_mul_inv,mul_comm]

theorem dist_designLine_eq_sqrt (n : ℕ) (z y : ℝ) :
    dist (designLine n z) (designLine n y) =
      √((∑ i ∈ Finset.range (n+1), (signalDesign z i - signalDesign y i)^2) / ((n:ℝ)+1)) := by
  have he (i : ℕ) : signalDesign z i - signalDesign y i = signalDesign (z-y) i := by
    by_cases hi : i = 0 <;> simp [signalDesign,hi]
  simp_rw [he]
  rw [signalDesign_empirical_eq,Real.dist_eq,← map_sub,designLine_apply,designRadius,
    abs_div,abs_of_nonneg (sqrt_nonneg _)]

/-- The law of the prior path in the empirical space, as a Gaussian law on a line. -/
def designImage (n : ℕ) := (gaussianReal 0 1).map (designLine n)

theorem designImage_gaussian (n : ℕ) : IsGaussian (designImage n) := by
  unfold designImage
  infer_instance

attribute [local instance] designImage_gaussian

theorem designImage_mean (n : ℕ) : (∫ w, w ∂designImage n) = 0 :=
  gaussian_map_center integral_id_gaussianReal (designLine n)

theorem designImage_support (n : ℕ) : 0 ∈ (designImage n).support := by
  rw [gaussian_support (designImage_mean n)]
  exact subset_closure ⟨0,by simp [covDirection]⟩

theorem measure_designImage_ball_eq (n : ℕ) (a : ℝ) :
    designImage n (ball 0 (designRadius a n)) = gaussianReal 0 1 (ball 0 a) := by
  rw [designImage,Measure.map_apply (designLine n).measurable measurableSet_ball]
  refine congrArg (gaussianReal 0 1) ?_
  ext z
  simp only [mem_preimage,mem_ball,dist_zero_right,Real.norm_eq_abs,designLine_apply,
    designRadius,abs_div,abs_of_nonneg (sqrt_nonneg _)]
  exact div_lt_div_iff_of_pos_right (by positivity)

theorem gaussianConcentration_eq_neg (n : ℕ) {a : ℝ} (ha : 0 < a) :
    gaussianConcentration (designImage n) 0 (designRadius a n) =
      -log ((gaussianReal 0 1).real (ball 0 a)) := by
  have hp : 0 < designRadius a n := by unfold designRadius;positivity
  simp only [gaussianConcentration,gaussian_decentering_zero _ hp,measureReal_def,
    measure_designImage_ball_eq,zero_sub]

theorem designRadius_information_eq (a : ℝ) (n : ℕ) :
    ((n:ℝ)+1)*(designRadius a n)^2 = a^2 := by
  rw [designRadius,div_pow,sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity)]

theorem tendsto_designRadius (a : ℝ) : Tendsto (designRadius a) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  exact tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp ht)

theorem exists_design_budget :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ n, gaussianConcentration (designImage n) 0 (designRadius D n) ≤
      ((n:ℝ)+1)*(designRadius D n)^2 := by
  let γ := gaussianReal 0 1
  let D := max 1 (-log (γ.real (ball 0 1)))
  have hD : 1 ≤ D := le_max_left _ _
  have hp : 0 < γ.real (ball 0 1) := ENNReal.toReal_pos
    (normal_ball_positive _ _ one_ne_zero zero_lt_one).ne' (measure_ne_top _ _)
  have hv : γ.real (ball 0 1) ≤ γ.real (ball 0 D) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (ball_subset_ball hD))
  refine ⟨D,hD,fun n => ?_⟩
  rw [gaussianConcentration_eq_neg n (zero_lt_one.trans_le hD),designRadius_information_eq]
  exact (neg_le_neg (log_le_log hp hv)).trans
    ((le_max_right _ _).trans (by nlinarith))

theorem exists_le_gaussianConcentration (B : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ n, B ≤ gaussianConcentration (designImage n) 0 (designRadius d n) := by
  let γ := gaussianReal 0 1
  let a (n : ℕ) := 1/((n:ℝ)+1)
  have hm : Antitone (fun n => ball (0:ℝ) (a n)) := by
    intro i j hij
    exact ball_subset_ball (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hij 1))
  have he : (⋂ n, ball (0:ℝ) (a n)) = {0} := by
    ext x
    rw [mem_iInter,mem_singleton_iff,← dist_eq_zero]
    refine ⟨fun h => le_antisymm ?_ dist_nonneg,fun h n => mem_ball.mpr ?_⟩
    · exact le_of_tendsto_of_tendsto tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
        (.of_forall fun n => (mem_ball.mp (h n)).le)
    rw [h]
    unfold a
    positivity
  have hz := tendsto_measure_iInter_atTop (μ := γ)
    (fun n => (show MeasurableSet (ball (0:ℝ) (a n)) from measurableSet_ball).nullMeasurableSet)
    hm ⟨0,measure_ne_top _ _⟩
  have ha : γ {0} = 0 := gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton _)
  rw [he,ha] at hz
  obtain ⟨j,hj⟩ := (hz.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (exp_pos (-B))))).exists
  have hp : 0 < a j := by unfold a; positivity
  have ht : 0 < γ.real (ball 0 (a j)) := ENNReal.toReal_pos
    (normal_ball_positive _ _ one_ne_zero hp).ne' (measure_ne_top _ _)
  have hu := log_le_log ht ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hj.le).trans_eq
    (ENNReal.toReal_ofReal (exp_pos _).le))
  rw [log_exp] at hu
  refine ⟨a j,hp,fun n => ?_⟩
  rw [gaussianConcentration_eq_neg n hp]
  exact le_neg.mpr hu

end NonparametricBayes
