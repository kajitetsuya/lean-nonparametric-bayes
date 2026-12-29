/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.Survival.HazardLimit
import EmpiricalProcess.Bracketing.Monotone
import EmpiricalProcess.Donsker.Predicates
import Mathlib.Probability.StrongLaw

/-! # The Bernstein–von Mises theorem for the cumulative hazard function
GV (2017), Theorem 13.23, p. 417. For independent observations of min(X,C) and 1{X ≤ C}, the conditions of the theorem for a fixed data sequence hold almost surely. The number at risk is uniformly close to its mean by the Glivenko–Cantelli theorem, and the sums of n/Y² converge by the law of large numbers.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction
noncomputable section
namespace NonparametricBayes.SurvivalData
open HazardMarks HazardLimit RandomCensoring

variable (R : Measure (ℝ × Bool)) [IsProbabilityMeasure R]

/-- The probability to be at risk at a time. -/
def survival (x : ℝ) : ℝ := R.real {z | x ≤ z.1}

/-- The variance function of the limit: the integral of the inverse square of the probability to be at risk over the failures up to a time. -/
def variance (t : ℝ) : ℝ := ∫ z, {z : ℝ × Bool | z.2 = true ∧ z.1 ≤ t}.indicator (fun z => (survival R z.1^2)⁻¹) z ∂R

theorem survival_antitone : Antitone (survival R) := fun _ _ hst => measureReal_mono fun _ hz => le_trans hst hz

theorem measurableSet_failure (t : ℝ) : MeasurableSet {z : ℝ × Bool | z.2 = true ∧ z.1 ≤ t} :=
  (measurable_snd (measurableSet_singleton true)).inter (measurable_fst measurableSet_Iic)

/-- The weight with the time stopped at b. -/
def stopped (b : ℝ) (z : ℝ × Bool) : ℝ := (survival R (min z.1 b)^2)⁻¹

/-- The variance function with the time stopped at b. -/
def stoppedVariance (b t : ℝ) : ℝ := ∫ z, {z : ℝ × Bool | z.2 = true ∧ z.1 ≤ t}.indicator (stopped R b) z ∂R

omit [IsProbabilityMeasure R] in
theorem stoppedVariance_eq {b t : ℝ} (ht : t ≤ b) : stoppedVariance R b t = variance R t := by
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ {z : ℝ × Bool | z.2 = true ∧ z.1 ≤ t}
  · simp only [indicator_of_mem hz,stopped,min_eq_left (hz.2.trans ht)]
  · simp only [indicator_of_notMem hz]

theorem measurable_stopped (b : ℝ) : Measurable (stopped R b) :=
  (((survival_antitone R).measurable.comp (measurable_fst.min measurable_const)).pow_const 2).inv

variable {R} {a b : ℝ}

theorem stopped_nonneg_and_stopped_le (hb : 0 < survival R b) (z : ℝ × Bool) : 0 ≤ stopped R b z ∧
    stopped R b z ≤ (survival R b^2)⁻¹ := by
  have h₁ := survival_antitone R (min_le_right z.1 b)
  exact ⟨by unfold stopped; positivity,inv_anti₀ (by positivity) (pow_le_pow_left₀ hb.le h₁ 2)⟩

theorem integrable_failure (hb : 0 < survival R b) (t : ℝ) : Integrable ({z : ℝ × Bool | z.2 = true ∧ z.1 ≤ t}.indicator (stopped R b)) R :=
  (Integrable.of_bound (measurable_stopped R b).aestronglyMeasurable (survival R b^2)⁻¹ (ae_of_all _ fun z => by
    rw [Real.norm_of_nonneg (stopped_nonneg_and_stopped_le hb z).1]
    exact (stopped_nonneg_and_stopped_le hb z).2)).indicator (measurableSet_failure t)

/-- Without atoms in the law of the failure times, the variance function is continuous. -/
theorem stoppedVariance_continuous (hb : 0 < survival R b) (h : ∀ x : ℝ, R {z | z.2 = true ∧ z.1 = x} = 0) : Continuous (stoppedVariance R b) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (survival R b^2)⁻¹) (Eventually.of_forall fun s => (integrable_failure hb s).aestronglyMeasurable) (Eventually.of_forall fun s => ae_of_all _ fun z => ?_) (integrable_const _) ?_
  · refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [Real.norm_of_nonneg (stopped_nonneg_and_stopped_le hb z).1]
    exact (stopped_nonneg_and_stopped_le hb z).2
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp (h t)] with z hz
    refine tendsto_const_nhds.congr' ?_
    by_cases hz₁ : z.2 = true
    · have hz₂ : z.1 ≠ t := fun h' => hz ⟨hz₁,h'⟩
      rcases hz₂.lt_or_gt with h' | h'
      · filter_upwards [lt_mem_nhds h'] with s hs
        rw [indicator_of_mem (s := {z : ℝ × Bool | z.2 = true ∧ z.1 ≤ t}) ⟨hz₁,h'.le⟩,indicator_of_mem (s := {z : ℝ × Bool | z.2 = true ∧ z.1 ≤ s}) ⟨hz₁,hs.le⟩]
      · filter_upwards [gt_mem_nhds h'] with s hs
        rw [indicator_of_notMem (s := {z : ℝ × Bool | z.2 = true ∧ z.1 ≤ t}) fun h₁ => h'.not_ge h₁.2,indicator_of_notMem (s := {z : ℝ × Bool | z.2 = true ∧ z.1 ≤ s}) fun h₁ => hs.not_ge h₁.2]
    · refine Eventually.of_forall fun s => ?_
      change {z : ℝ × Bool | z.2 = true ∧ z.1 ≤ t}.indicator (stopped R b) z = {z : ℝ × Bool | z.2 = true ∧ z.1 ≤ s}.indicator (stopped R b) z
      rw [indicator_of_notMem (s := {z : ℝ × Bool | z.2 = true ∧ z.1 ≤ t}) fun h₁ => hz₁ h₁.1,indicator_of_notMem (s := {z : ℝ × Bool | z.2 = true ∧ z.1 ≤ s}) fun h₁ => hz₁ h₁.1]

theorem stoppedVariance_mono (hb : 0 < survival R b) : Monotone (stoppedVariance R b) := fun s t hst =>
  integral_mono (integrable_failure hb s) (integrable_failure hb t) fun z =>
      indicator_le_indicator_of_subset (s := {z : ℝ × Bool | z.2 = true ∧ z.1 ≤ s})
        (t := {z : ℝ × Bool | z.2 = true ∧ z.1 ≤ t}) (fun _ hz => ⟨hz.1,hz.2.trans hst⟩)
          (fun z => (stopped_nonneg_and_stopped_le hb z).1) z

/-- The mean of the first n values of a function of the data. -/
def average (f : ℝ × Bool → ℝ) (n : ℕ) (ω : ℕ → ℝ × Bool) : ℝ := (∑ i : Fin n, f (ω i))/n

theorem ae_tendsto_average {f : ℝ × Bool → ℝ} (hf : Measurable f) (hi : Integrable f R) :
    ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ => R,
      Tendsto (fun n => average f n ω) atTop (𝓝 (∫ z, f z ∂R)) := by
  have hm (i : ℕ) := measurePreserving_eval_infinitePi (fun _ : ℕ => R) i
  have hind := iIndepFun_infinitePi (P := fun _ : ℕ => R) (X := fun _ => f) fun _ => hf
  have hid (i : ℕ) : IdentDistrib (fun ω : ℕ → ℝ × Bool => f (ω i)) (fun ω => f (ω 0)) (Measure.infinitePi fun _ : ℕ => R) (Measure.infinitePi fun _ : ℕ => R) := by
    have h₁ : IdentDistrib (fun ω : ℕ → ℝ × Bool => ω i) (fun ω => ω 0) (Measure.infinitePi fun _ : ℕ => R) (Measure.infinitePi fun _ : ℕ => R) :=
      ⟨(measurable_pi_apply i).aemeasurable,(measurable_pi_apply 0).aemeasurable,(hm i).map_eq.trans (hm 0).map_eq.symm⟩
    exact h₁.comp hf
  have h₂ := strong_law_ae_real (fun (i : ℕ) (ω : ℕ → ℝ × Bool) => f (ω i)) ((hm 0).integrable_comp_of_integrable hi) (fun i j hij => hind.indepFun hij) hid
  have h₃ : ∫ ω, f (ω 0) ∂(Measure.infinitePi fun _ : ℕ => R) = ∫ z, f z ∂R := by
    have h₄ := integral_map (hm 0).measurable.aemeasurable (f := f) (μ := Measure.infinitePi fun _ : ℕ => R) hf.aestronglyMeasurable
    rw [(hm 0).map_eq] at h₄
    exact h₄.symm
  filter_upwards [h₂] with ω hω
  rw [h₃] at hω
  refine hω.congr fun n => ?_
  rw [average,Finset.sum_range]

/-- The fraction at risk converges uniformly to the probability to be at risk. -/
theorem ae_eventually_abs_atRisk_le (R : Measure (ℝ × Bool)) [IsProbabilityMeasure R] :
    ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ => R, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x : ℝ,
      |(atRisk (fun i : Fin n => ω i) x : ℝ)/n-survival R x| ≤ ε := by
  have hm (i : ℕ) := measurePreserving_eval_infinitePi (fun _ : ℕ => R) i
  have hX (i : ℕ) : Measurable fun ω : ℕ → ℝ × Bool => (ω i).1 := measurable_fst.comp (measurable_pi_apply i)
  have hind := iIndepFun_infinitePi (P := fun _ : ℕ => R) (X := fun _ => Prod.fst) fun _ => measurable_fst
  have hmap (i : ℕ) : (Measure.infinitePi fun _ : ℕ => R).map (fun ω : ℕ → ℝ × Bool => (ω i).1) = R.map Prod.fst := by
    exact (Measure.map_map measurable_fst (hm i).measurable).symm.trans (congrArg (Measure.map Prod.fst) (hm i).map_eq)
  obtain ⟨Δ,-,h₁,h₂⟩ := exists_measurable_majorant_tendsto_monotoneUnitClass (Measure.infinitePi fun _ : ℕ => R) (fun i ω => (ω i).1) hX (fun i j hij => hind.indepFun hij) (fun i => ⟨(hX i).aemeasurable,(hX 0).aemeasurable,(hmap i).trans (hmap 0).symm⟩)
  filter_upwards [h₂] with ω hω ε hε
  filter_upwards [hω.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))] with n hn x
  have hf : (Ici x).indicator (fun _ => (1 : ℝ)) ∈ monotoneUnitClass := by
    refine ⟨Or.inl fun s t hst => ?_,fun s => ⟨indicator_nonneg (fun _ _ => zero_le_one) s,indicator_le_self' (fun _ _ => zero_le_one) s⟩⟩
    by_cases hs : x ≤ s
    · rw [indicator_of_mem (s := Ici x) hs,indicator_of_mem (s := Ici x) (hs.trans hst)]
    · rw [indicator_of_notMem (s := Ici x) hs]
      exact indicator_nonneg (fun _ _ => zero_le_one) t
  have h₃ := (le_iSup₂_of_le _ hf le_rfl).trans ((h₁ n ω).trans hn.le)
  have h₄ := (ENNReal.ofReal_le_ofReal_iff hε.le).mp h₃
  have h₅ : empDev ((Measure.infinitePi fun _ : ℕ => R).map fun ω : ℕ → ℝ × Bool => (ω 0).1) (fun i ω => (ω i).1) n ((Ici x).indicator fun _ => (1 : ℝ)) ω = (atRisk (fun i : Fin n => ω i) x : ℝ)/n-survival R x := by
    classical
    rw [empDev,hmap,integral_indicator_const _ measurableSet_Ici,smul_eq_mul,mul_one,map_measureReal_apply measurable_fst measurableSet_Ici,Finset.sum_range,atRisk,Finset.card_filter,inv_mul_eq_div]
    congr 2
    push_cast
    exact Finset.sum_congr rfl fun i _ => indicator_apply _ _ _
  rwa [h₅] at h₄

/-- Two failures of independent observations are almost surely at distinct times. -/
theorem ae_failures_distinct_eq (h : ∀ x : ℝ, R {z | z.2 = true ∧ z.1 = x} = 0) :
    ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ => R, ∀ i j : ℕ, (ω i).2 = true → (ω j).2 = true → (ω i).1 =
      (ω j).1 → i = j := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  by_cases hij : i = j
  · exact ae_of_all _ fun _ _ _ _ => hij
  have hind := (iIndepFun_infinitePi (P := fun _ : ℕ => R) (X := fun _ x => x) fun _ => measurable_id).indepFun hij
  have hm (i : ℕ) := measurePreserving_eval_infinitePi (fun _ : ℕ => R) i
  have h₁ := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable).mp hind
  have h₂ : (Measure.infinitePi fun _ : ℕ => R).map (fun ω : ℕ → ℝ × Bool => (ω i,ω j)) = R.prod R := h₁.trans (congrArg₂ Measure.prod (hm i).map_eq (hm j).map_eq)
  have hs : MeasurableSet {p : (ℝ × Bool) × (ℝ × Bool) | ¬(p.1.2 = true ∧ p.2.2 = true ∧ p.1.1 = p.2.1)} := by
    refine MeasurableSet.compl (((measurable_snd.comp measurable_fst) (measurableSet_singleton true)).inter (((measurable_snd.comp measurable_snd) (measurableSet_singleton true)).inter (measurableSet_eq_fun (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd))))
  have h₃ : ∀ᵐ p ∂R.prod R, ¬(p.1.2 = true ∧ p.2.2 = true ∧ p.1.1 = p.2.1) := by
    refine (Measure.ae_prod_iff_ae_ae hs).mpr (ae_of_all _ fun z => ?_)
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (h z.1)] with w hw hw'
    exact hw ⟨hw'.2.1,hw'.2.2.symm⟩
  rw [← h₂] at h₃
  filter_upwards [ae_of_ae_map ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable h₃] with ω hω h₄ h₅ h₆
  exact absurd ⟨h₄,h₅,h₆⟩ hω

/-- Convergence of monotone functions at all rational points extends to all points if the limit is continuous. -/
theorem tendsto_monotone {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ} (hf : ∀ n, Monotone (f n)) (hF : Continuous F)
    (h : ∀ q : ℚ, Tendsto (fun n => f n q) atTop (𝓝 (F q))) (t : ℝ) :
      Tendsto (fun n => f n t) atTop (𝓝 (F t)) := by
  refine tendsto_order.mpr ⟨fun c hc => ?_,fun c hc => ?_⟩
  · obtain ⟨δ,hδ,h₁⟩ := Metric.eventually_nhds_iff.mp ((hF.tendsto t).eventually (lt_mem_nhds hc))
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (sub_lt_self t hδ)
    have h₂ := h₁ (show dist (q : ℝ) t < δ by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
    filter_upwards [(h q).eventually (lt_mem_nhds h₂)] with n hn
    exact hn.trans_le (hf n hq'.le)
  · obtain ⟨δ,hδ,h₁⟩ := Metric.eventually_nhds_iff.mp ((hF.tendsto t).eventually (gt_mem_nhds hc))
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_add_of_pos_right t hδ)
    have h₂ := h₁ (show dist (q : ℝ) t < δ by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
    filter_upwards [(h q).eventually (gt_mem_nhds h₂)] with n hn
    exact (hf n hq.le).trans_lt hn

/-- The inverse squares are close if the values are close. -/
theorem inverse_square_le {s p u ε : ℝ} (hs : 0 < s) (hu : s ≤ u) (hu' : u ≤ 1) (hp : |p-u| ≤ ε)
    (hε : ε ≤ s/2) : |(p^2)⁻¹-(u^2)⁻¹| ≤ 12/s^4*ε := by
  have h₁ := abs_le.mp hp
  have hu₀ := hs.trans_le hu
  have hp₀ : s/2 ≤ p := by linarith
  have hp₁ : 0 < p := by linarith
  have hε₀ : 0 ≤ ε := (abs_nonneg _).trans hp
  rw [show (p^2)⁻¹-(u^2)⁻¹ = -((p-u)*(p+u))/(p^2*u^2) by field_simp; ring,abs_div,abs_neg,abs_mul,abs_of_pos (show 0 < p+u by linarith),abs_of_pos (show 0 < p^2*u^2 by positivity),div_le_iff₀ (by positivity)]
  have h₂ : abs (p-u)*(p+u) ≤ ε*3 := mul_le_mul hp (by linarith) (by linarith) hε₀
  have h₃ : (s/2)^2*s^2 ≤ p^2*u^2 := mul_le_mul (pow_le_pow_left₀ (by linarith) hp₀ 2) (pow_le_pow_left₀ hs.le hu 2) (by positivity) (by positivity)
  calc _ ≤ ε*3 := h₂
    _ = 12/s^4*ε*((s/2)^2*s^2) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₃ (by positivity)

/-- The conditions of the theorem for a fixed data sequence hold almost surely. -/
theorem typical (h₀ : ∀ᵐ z ∂R, a ≤ z.1) (h : ∀ x : ℝ, R {z | z.2 = true ∧ z.1 = x} = 0) (hb : 0 < survival R b) :
    ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ => R, Typical (fun n (i : Fin n) => ω i) a b (survival R b/2) (variance R) := by
  have h₁ : ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ => R, ∀ i, a ≤ (ω i).1 := ae_all_iff.mpr fun i => (measurePreserving_eval_infinitePi (fun _ : ℕ => R) i).quasiMeasurePreserving.ae h₀
  have h₂ : ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ => R, ∀ q : ℚ, Tendsto (fun n => average ({z : ℝ × Bool | z.2 = true ∧ z.1 ≤ q}.indicator (stopped R b)) n ω) atTop (𝓝 (stoppedVariance R b q)) :=
    ae_all_iff.mpr fun q => ae_tendsto_average
      ((measurable_stopped R b).indicator (measurableSet_failure q)) (integrable_failure hb q)
  filter_upwards [h₁,h₂,ae_eventually_abs_atRisk_le R,ae_failures_distinct_eq h] with ω h₁ h₂ h₃ h₄
  refine ⟨half_pos hb,fun n i => h₁ i,fun n i j hi hj hij => Fin.ext (h₄ i j hi hj hij),?_,fun t ht => ?_⟩
  · filter_upwards [h₃ _ (half_pos hb),eventually_gt_atTop 0] with n hn hn₀
    have hn₁ : (0 : ℝ) < n := by exact_mod_cast hn₀
    have h₅ := (abs_le.mp (hn b)).1
    have h₆ : survival R b/2 ≤ (atRisk (fun i : Fin n => ω i) b : ℝ)/n := by linarith
    exact (le_div_iff₀ hn₁).mp h₆
  · have hm (n : ℕ) : Monotone fun t => average ({z : ℝ × Bool | z.2 = true ∧ z.1 ≤ t}.indicator (stopped R b)) n ω := fun s t hst =>
      div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun i _ => indicator_le_indicator_of_subset
          (s := {z : ℝ × Bool | z.2 = true ∧ z.1 ≤ s}) (t := {z : ℝ × Bool | z.2 = true ∧ z.1 ≤ t})
            (fun _ hz => ⟨hz.1,hz.2.trans hst⟩) (fun z => (stopped_nonneg_and_stopped_le hb z).1) _)
              (Nat.cast_nonneg n)
    have h₅ := tendsto_monotone hm (stoppedVariance_continuous hb h) h₂ t
    rw [stoppedVariance_eq R ht.2] at h₅
    have h₆ : Tendsto (fun n : ℕ => (∑ i : Fin n, if (ω i).2 = true ∧ (ω i).1 ≤ t then (n : ℝ)/(atRisk (fun i : Fin n => ω i) (ω i).1 : ℝ)^2 else 0)-average ({z : ℝ × Bool | z.2 = true ∧ z.1 ≤ t}.indicator (stopped R b)) n ω) atTop (𝓝 0) := by
      refine Metric.tendsto_atTop'.mpr fun ε hε => ?_
      have hs : 0 < 12/survival R b^4 := by positivity
      obtain ⟨N,hN⟩ := eventually_atTop.mp ((h₃ (min (survival R b/2) (ε/2/(12/survival R b^4))) (lt_min (half_pos hb) (by positivity))).and (eventually_gt_atTop 0))
      refine ⟨N,fun n hn => ?_⟩
      obtain ⟨hn₂,hn₀⟩ := hN n hn.le
      have hn₁ : (0 : ℝ) < n := by exact_mod_cast hn₀
      rw [Real.dist_eq,sub_zero,average,Finset.sum_div,← Finset.sum_sub_distrib]
      refine lt_of_le_of_lt ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul Finset.univ _ (ε/2/n) fun i _ => ?_)) ?_
      · by_cases hi : (ω i).2 = true ∧ (ω i).1 ≤ t
        · rw [ite_eq_left hi,indicator_of_mem (s := {z : ℝ × Bool | z.2 = true ∧ z.1 ≤ t}) hi,stopped,min_eq_left (hi.2.trans ht.2)]
          have h₇ :=
              inverse_square_le hb (survival_antitone R (hi.2.trans ht.2)) measureReal_le_one
                (hn₂ (ω i).1) (min_le_left _ _)
          have h₈ : 12/survival R b^4*min (survival R b/2) (ε/2/(12/survival R b^4)) ≤ ε/2 := (mul_le_mul_of_nonneg_left (min_le_right _ _) hs.le).trans_eq (mul_div_cancel₀ _ hs.ne')
          have h₉ : (n : ℝ)/(atRisk (fun i : Fin n => ω i) (ω i).1 : ℝ)^2 = (((atRisk (fun i : Fin n => ω i) (ω i).1 : ℝ)/n)^2)⁻¹/n := by field_simp
          rw [h₉,← sub_div,abs_div,abs_of_pos hn₁]
          exact div_le_div_of_nonneg_right (h₇.trans h₈) hn₁.le
        · rw [ite_eq_right hi,indicator_of_notMem (s := {z : ℝ × Bool | z.2 = true ∧ z.1 ≤ t}) hi,zero_div,sub_zero,abs_zero]
          positivity
      · rw [Finset.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ hn₁.ne']
        exact half_lt_self hε
    simpa only [sub_add_cancel,zero_add] using h₆.add h₅

end NonparametricBayes.SurvivalData
end
