/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.CoxLink
public import NonparametricBayes.Survival.HazardPaths

/-! # Breslow's estimator and the Poisson part of the posterior hazard process in the Cox model
GV (2017), Theorem 13.36, p. 427. Given the regression coefficient, the posterior of the cumulative hazard function has a Poisson part with the intensity (1-s)^R q(x,s)/s, where R is the total relative risk at time x. Its mean is of the order 1/n. The paths of the cumulative hazard function and of Breslow's estimator are continuous from the right.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.CoxHazard
open HazardMoments hiding moment
open PartialLikelihood CoxBounds CoxDensity CoxLink HazardMarks HazardPaths HazardSums HazardProcess JumpMoments
open SmoothPrior hiding updated

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- Breslow's estimator of the cumulative hazard function for the coefficient β, for data with distinct failure times. -/
def breslow (d : Fin n → ℝ × Bool) (Z : Fin n → E) (β : E) (t : ℝ) : ℝ := ∑ i ∈ fails d, if (d i).1 ≤ t then (total d Z β (d i).1)⁻¹ else 0

theorem breslow_nonneg (d : Fin n → ℝ × Bool) (Z : Fin n → E) (β : E) (t : ℝ) : 0 ≤ breslow d Z β t := Finset.sum_nonneg fun i _ => by
  split_ifs
  · exact (inv_pos.mpr (total_pos d Z β i)).le
  · exact le_rfl

theorem breslow_mono (d : Fin n → ℝ × Bool) (Z : Fin n → E) (β : E) : Monotone (breslow d Z β) := fun s t hst => Finset.sum_le_sum fun i _ => by
  by_cases h : (d i).1 ≤ s
  · rw [ite_eq_left h,ite_eq_left (h.trans hst)]
  · rw [ite_eq_right h]
    split_ifs
    · exact (inv_pos.mpr (total_pos d Z β i)).le
    · exact le_rfl

theorem continuousWithinAt_breslow (d : Fin n → ℝ × Bool) (Z : Fin n → E) (β : E) (t : ℝ) :
    ContinuousWithinAt (breslow d Z β) (Ici t) t := by
  refine tendsto_finsetSum _ fun i _ => ?_
  by_cases h : (d i).1 ≤ t
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [ite_eq_left h,ite_eq_left (h.trans hs)]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (not_le.mp h))] with s hs
    rw [ite_eq_right h,ite_eq_right (not_le.mpr hs)]

/-- The cumulative hazard function is continuous from the right where it is finite. -/
theorem continuousWithinAt_toReal_cumulative {N : Measure (ℝ × ℝ)} {b : ℝ} (h : cumulative N b ≠ ⊤)
    (t : Iic b) : ContinuousWithinAt (fun s : Iic b => (cumulative N s).toReal) (Ici t) t := by
  let μ : Measure ℝ := (hazardMeasure N).restrict (Iic b)
  have h₀ : μ univ ≠ ⊤ := by
    rw [Measure.restrict_apply_univ,hazardMeasure_apply]
    exact h
  have h₁ (s : ℝ) (hs : s ≤ b) : cumulative N s = μ (Iic s) := by
    rw [Measure.restrict_apply measurableSet_Iic,inter_eq_left.mpr (Iic_subset_Iic.mpr hs),hazardMeasure_apply]
  have h₂ : (⋂ r > (t : ℝ), Iic r) = Iic (t : ℝ) := by
    ext x
    simp only [mem_iInter,mem_Iic]
    exact ⟨fun h => le_of_forall_gt_imp_ge_of_dense h,fun h r hr => h.trans hr.le⟩
  have h₃ : Tendsto (fun s : ℝ => μ (Iic s)) (𝓝[>] (t : ℝ)) (𝓝 (μ (Iic (t : ℝ)))) := by
    have := tendsto_measure_biInter_gt (μ := μ) (s := fun r : ℝ => Iic r) (a := (t : ℝ)) (fun _ _ => measurableSet_Iic.nullMeasurableSet) (fun i j _ hij => Iic_subset_Iic.mpr hij) ⟨t+1,lt_add_one _,ne_top_of_le_ne_top h₀ (measure_mono (subset_univ _))⟩
    rwa [h₂] at this
  have h₄ : ContinuousWithinAt (fun s : ℝ => μ (Iic s)) (Ici (t : ℝ)) t := continuousWithinAt_Ioi_iff_Ici.mp h₃
  have h₅ : ContinuousWithinAt (fun s : ℝ => (μ (Iic s)).toReal) (Ici (t : ℝ)) t := (ENNReal.tendsto_toReal (ne_top_of_le_ne_top h₀ (measure_mono (subset_univ _)))).comp h₄
  have h₆ : ContinuousWithinAt (fun s : Iic b => (μ (Iic (s : ℝ))).toReal) (Ici t) t := ContinuousWithinAt.comp (g := fun s : ℝ => (μ (Iic s)).toReal) (f := fun s : Iic b => (s : ℝ)) (t := Ici (t : ℝ)) h₅ continuous_subtypeVal.continuousWithinAt fun s hs => hs
  refine h₆.congr (fun s _ => ?_) ?_
  · rw [h₁ s s.2]
  · rw [h₁ t t.2]

variable [MeasurableSpace E] [BorelSpace E] {α : Measure ℝ} [SigmaFinite α] {q : ℝ → ℝ → ℝ} {q₀ : ℝ → ℝ} {a b l A B C γ κ : ℝ}

theorem cumulative_eq (hq : Measurable (Function.uncurry q)) (d : Fin n → ℝ × Bool) (Z : Fin n → E)
    (β : E) (t : ℝ) :
    cumulative (updated α q d Z β) t = ∫⁻ x in Iic t, (∫⁻ s, sizeDensity (q x) s*(ENNReal.ofReal ((1-s)^total d Z β x)*ENNReal.ofReal s)) ∂α := by
  have m₀ : Measurable fun z : ℝ × ℝ => (β,z.1) := measurable_const.prodMk measurable_fst
  have m₂ : Measurable fun z : ℝ × ℝ => total d Z β z.1 := Measurable.comp (g := fun p : E × ℝ => total d Z p.1 p.2) (f := fun z : ℝ × ℝ => (β,z.1)) (measurable_total d Z) m₀
  have m₃ : Measurable fun z : ℝ × ℝ => ENNReal.ofReal ((1-z.2)^total d Z β z.1) := ((measurable_const.sub measurable_snd).pow m₂).ennreal_ofReal
  have m₁ : Measurable ({z : ℝ × ℝ | z.1 ≤ t}.indicator size) := measurable_size.indicator (measurableSet_upto t)
  rw [cumulative,through,updated,lintegral_withDensity_eq_lintegral_mul _ m₃ m₁,lintegral_intensity α hq (m₃.mul m₁),← lintegral_indicator measurableSet_Iic]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ≤ t
  · rw [indicator_of_mem (s := Iic t) hx]
    refine lintegral_congr fun s => ?_
    rw [Pi.mul_apply,indicator_of_mem (s := {z : ℝ × ℝ | z.1 ≤ t}) (a := (x,s)) hx]
    rfl
  · rw [indicator_of_notMem (s := Iic t) hx]
    refine (lintegral_congr fun s => ?_).trans lintegral_zero
    rw [Pi.mul_apply,indicator_of_notMem (s := {z : ℝ × ℝ | z.1 ≤ t}) (a := (x,s)) hx,mul_zero,mul_zero]

/-- The Poisson part has a finite mean. -/
theorem cumulative_ne_top (h : Intensity α q q₀ a b l A B C γ κ) (d : Fin n → ℝ × Bool)
    (Z : Fin n → E) (β : E) : cumulative (updated α q d Z β) b ≠ ⊤ := by
  rw [cumulative_eq h.measurable]
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := B)) h.mass) ?_
  refine (lintegral_mono_ae (h.ae_mem.mono fun x hx => ?_)).trans_eq (setLIntegral_const _ _)
  have h₁ (s : ℝ) : sizeDensity (q x) s*(ENNReal.ofReal ((1-s)^total d Z β x)*ENNReal.ofReal s) ≤ (Ioo (0 : ℝ) 1).indicator (fun s => ENNReal.ofReal (q x s)) s := by
    by_cases hs : s ∈ Ioo (0 : ℝ) 1
    · have p₁ := sub_pos.mpr hs.2
      rw [sizeDensity,indicator_of_mem hs,indicator_of_mem hs]
      have h₂ : ENNReal.ofReal ((1-s)^total d Z β x) ≤ 1 := ENNReal.ofReal_le_one.mpr (Real.rpow_le_one p₁.le (by linarith [hs.1]) (total_nonneg β x))
      refine (mul_le_mul' le_rfl ((mul_le_mul' h₂ le_rfl).trans_eq (one_mul _))).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hs.1.le) (h.nonneg x s hs))]
      congr 1
      have := hs.1.ne'
      field_simp
    · rw [sizeDensity,indicator_of_notMem hs,zero_mul]
      exact zero_le
  refine (lintegral_mono h₁).trans ?_
  rw [lintegral_indicator measurableSet_Ioo,← ofReal_integral_eq_lintegral_ofReal (h.integrable x hx) ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs => h.nonneg x s hs))]
  exact ENNReal.ofReal_le_ofReal (h.integral_le x hx)

/-- The mean of the Poisson part is of the order 1/R. -/
theorem toReal_cumulative_le_add (h : Intensity α q q₀ a b l A B C γ κ) (d : Fin n → ℝ × Bool)
    (Z : Fin n → E) (β : E) {y : ℝ} (hy : κ < y) (hy' : ∀ x ≤ b, y ≤ total d Z β x) :
    (cumulative (updated α q d Z β) b).toReal ≤ (A+C)/(y-κ)*(α (Iic b)).toReal := by
  have hA := h.upper_nonneg
  have hC := h.constant_nonneg
  have y₀ : 0 ≤ y := h.singular_nonneg.trans hy.le
  have h₀ : cumulative (updated α q d Z β) b ≤ ENNReal.ofReal ((A+C)/(y-κ))*α (Iic b) := by
    rw [cumulative_eq h.measurable]
    refine (lintegral_mono_ae (h.ae_mem.mono fun x hx => ?_)).trans_eq (setLIntegral_const _ _)
    have f₁ := Nat.floor_le y₀
    have f₂ := Nat.lt_floor_add_one y
    have h₁ (s : ℝ) : sizeDensity (q x) s*(ENNReal.ofReal ((1-s)^total d Z β x)*ENNReal.ofReal s) ≤ sizeDensity (q x) s*(ENNReal.ofReal ((1-s)^⌊y⌋₊)*ENNReal.ofReal s) := by
      by_cases hs : s ∈ Ioo (0 : ℝ) 1
      · have p₁ := sub_pos.mpr hs.2
        refine mul_le_mul' le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge p₁ (by linarith [hs.1]) (f₁.trans (hy' x hx.2))
      · rw [sizeDensity,indicator_of_notMem hs,zero_mul,zero_mul]
    have h₂ : |q₀ x| ≤ A := abs_le.mpr ⟨by linarith [h.lower x hx,h.lower_pos],h.upper x hx⟩
    refine (lintegral_mono h₁).trans ((inner_le (h.near x hx) h₂ hC h.exponent_pos h.singular_nonneg (hy.trans f₂)).trans (ENNReal.ofReal_le_ofReal ?_))
    exact div_le_div_of_nonneg_left (add_nonneg hA hC) (sub_pos.mpr hy) (by linarith)
  have h₅ := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h.mass) h₀
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (div_nonneg (add_nonneg hA hC) (sub_pos.mpr hy).le)] at h₅

end NonparametricBayes.CoxHazard
end
