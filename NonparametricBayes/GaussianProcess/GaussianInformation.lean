/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.GaussianSieve

/-! # Information scales of fixed Gaussian priors
GV (2017), Theorem 11.21, pp. 321–322. For a fixed nonconstant
Gaussian law the upper rate equation forces divergence of n ε².
The lower rate inequality in turn forces δ to vanish. These
arguments use neither monotonicity of the sequences nor a fixed
power law for the small-ball function.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Metric
open scoped ENNReal Topology
namespace NonparametricBayes

section
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- A local bound below forces growth of the exponent when the
center has zero mass. The radius need not tend to zero. -/
theorem tendsto_ball_information {x : X} (hx : μ {y | dist y x = 0} = 0)
    {r : ℕ → ℝ} (hr : ∀ᶠ n in atTop, 0 < r n)
    (hb : ∀ᶠ n in atTop, ENNReal.ofReal (exp (-(n*(r n)^2))) ≤ μ (ball x (r n))) :
    Tendsto (fun n : ℕ => (n:ℝ)*(r n)^2) atTop atTop := by
  let a (n : ℕ) := 1/(n+1:ℝ)
  have hm : Antitone (fun n => ball x (a n)) := by
    intro i j hij
    exact ball_subset_ball (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hij 1))
  have he : (⋂ n, ball x (a n)) = {y | dist y x = 0} := by
    ext y
    rw [mem_iInter,mem_ofPred_eq]
    refine ⟨fun h => le_antisymm ?_ dist_nonneg,fun h n => mem_ball.mpr ?_⟩
    · exact le_of_tendsto_of_tendsto tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
        (.of_forall fun n => (mem_ball.mp (h n)).le)
    rw [h]
    unfold a
    positivity
  have hz := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (show MeasurableSet (ball x (a n)) from measurableSet_ball).nullMeasurableSet)
    hm ⟨0,measure_ne_top _ _⟩
  rw [he,hx] at hz
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨j,hj⟩ := (hz.eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr (exp_pos (-b))))).exists
  have hp : 0 < a j := by unfold a;positivity
  have hu := tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_pos hp)
  filter_upwards [hu.eventually (eventually_ge_atTop b),hr,hb] with n hn h hn'
  rcases le_total (r n) (a j) with hle|hle
  · have hh := (hn'.trans (measure_mono (ball_subset_ball hle))).trans_lt hj
    have ht := exp_lt_exp.mp ((ENNReal.ofReal_lt_ofReal_iff (exp_pos _)).mp hh)
    linarith
  exact hn.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hle 2) (Nat.cast_nonneg _))

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {μ : Measure E} [IsGaussian μ] {w : E}

theorem gaussian_zero_atom (hc : (∫ x, x ∂μ) = 0) (hn : μ ≠ Measure.dirac 0) :
    μ {(0:E)} = 0 := by
  by_contra hz
  apply hn
  apply Measure.ext_of_charFunDual
  funext L
  have hu : μ.map L = Measure.dirac 0 := by
    by_cases hv : (variance L μ).toNNReal = 0
    · rw [IsGaussian.map_eq_gaussianReal L,hv,gaussianReal_zero_var,
        IsGaussian.integral_dual L,hc,map_zero]
    have ht : μ.map L ≪ volume := by
      rw [IsGaussian.map_eq_gaussianReal L]
      exact gaussianReal_absolutelyContinuous _ hv
    have he := ht (measure_singleton (μ := volume) (0:ℝ))
    rw [Measure.map_apply L.measurable (measurableSet_singleton _)] at he
    exact (hz (measure_mono_null (singleton_subset_iff.mpr (by simp)) he)).elim
  rw [charFunDual_eq_charFun_map_one,charFunDual_eq_charFun_map_one,hu,
    Measure.map_dirac' L.measurable,map_zero]

theorem tendsto_gaussian_information (hc : (∫ x, x ∂μ) = 0) (hn : μ ≠ Measure.dirac 0)
    (hw : w ∈ μ.support) {r : ℕ → ℝ} (hr : ∀ᶠ n in atTop, 0 < r n)
    (h : ∀ᶠ n in atTop, gaussianConcentration μ w (r n) ≤ n*(r n)^2) :
    Tendsto (fun n : ℕ => (n:ℝ)*(r n)^2) atTop atTop := by
  refine tendsto_ball_information (x := 0) (μ := μ) ?_ hr ?_
  · simpa using gaussian_zero_atom hc hn
  filter_upwards [hr,h] with n hn' hc'
  exact (gaussian_concentration_mass hc hw hn' hc').1

theorem gaussian_ball_le (hc : (∫ x, x ∂μ) = 0) (hw : w ∈ μ.support)
    {r t : ℝ} (hr : 0 < r) (h : t ≤ gaussianConcentration μ w r) :
    μ (ball w r) ≤ ENNReal.ofReal (exp (-t)) := by
  have hh := h.trans (gaussian_small_ball_of_support hc hw hr).1
  have hp := (Measure.mem_support_iff_forall _).mp hw (ball w r) (ball_mem_nhds w hr)
  have hf := measure_ne_top μ (ball w r)
  have he := exp_le_exp.mpr (show log (μ.real (ball w r)) ≤ -t by linarith)
  rw [measureReal_def,exp_log (ENNReal.toReal_pos hp.ne' hf)] at he
  exact (ENNReal.ofReal_toReal hf).symm.trans_le (ENNReal.ofReal_le_ofReal he)

theorem tendsto_gaussian_radius (hc : (∫ x, x ∂μ) = 0) (hw : w ∈ μ.support)
    {δ t : ℕ → ℝ} (hδ : ∀ᶠ n in atTop, 0 < δ n) (ht : Tendsto t atTop atTop)
    (h : ∀ᶠ n in atTop, t n ≤ gaussianConcentration μ w (δ n)) :
    Tendsto δ atTop (𝓝 0) := by
  have hz : Tendsto (fun n => ENNReal.ofReal (exp (-t n))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ENNReal.tendsto_ofReal (tendsto_exp_neg_atTop_nhds_zero.comp ht)
  refine Metric.tendsto_nhds.mpr fun a ha => ?_
  have hp := (Measure.mem_support_iff_forall _).mp hw (ball w a) (ball_mem_nhds w ha)
  filter_upwards [hδ,h,hz.eventually (gt_mem_nhds hp)] with n hn hi hj
  rw [Real.dist_eq,sub_zero,abs_of_pos hn]
  exact lt_of_not_ge fun hh =>
    hj.not_ge ((measure_mono (ball_subset_ball hh)).trans (gaussian_ball_le hc hw hn hi))

end NonparametricBayes
