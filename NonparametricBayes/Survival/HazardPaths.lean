/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.HazardProcess
public import Mathlib.MeasureTheory.Measure.Continuity

/-! # Paths of the cumulative hazard function
Used for GV (2017), Theorem 13.23, p. 417. The cumulative hazard function H(t) is the sum of the sizes s of the points (x,s) with x ≤ t. On an interval up to b, the path is a function of its values at countably many times, because it is right-continuous. The mean of H(t) is the sum of the means of the jumps at fixed times plus the integral of s under the intensity.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes.HazardPaths
open HazardSums KnownJumps ProcessLaw

/-- The size of a point. -/
def size (z : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal z.2

theorem measurable_size : Measurable size := measurable_snd.ennreal_ofReal

/-- The cumulative hazard function. -/
def cumulative (N : Measure (ℝ × ℝ)) (t : ℝ) : ℝ≥0∞ := through size N t

theorem measurable_cumulative (t : ℝ) : Measurable fun N : Measure (ℝ × ℝ) => cumulative N t :=
  Measure.measurable_lintegral (measurable_size.indicator (measurableSet_upto t))

theorem cumulative_mono (N : Measure (ℝ × ℝ)) : Monotone (cumulative N) := fun _ _ hst =>
  lintegral_mono fun _ => indicator_le_indicator_of_subset (fun _ hz => le_trans hz hst) (fun _ => zero_le) _

/-- The measure on the line with the cumulative hazard function as distribution function. -/
def hazardMeasure (N : Measure (ℝ × ℝ)) : Measure ℝ := (N.withDensity size).map Prod.fst

theorem hazardMeasure_apply (N : Measure (ℝ × ℝ)) (t : ℝ) : hazardMeasure N (Iic t) = cumulative N t := by
  rw [hazardMeasure,Measure.map_apply measurable_fst measurableSet_Iic,withDensity_apply _ (measurable_fst measurableSet_Iic),← lintegral_indicator (measurable_fst measurableSet_Iic)]
  rfl

/-- The values of a path at the rational times, stopped at b. -/
def skeleton (b : ℝ) (N : Measure (ℝ × ℝ)) (q : ℚ) : ℝ≥0∞ := cumulative N (min (q : ℝ) b)

theorem measurable_skeleton (b : ℝ) : Measurable (skeleton b) := Measurable.of_eval fun _ => measurable_cumulative _

/-- The path that belongs to the values at the rational times. -/
def recover (b : ℝ) (w : ℚ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ := ⨅ (q : ℚ) (_ : t < q ∨ b ≤ q), w q

theorem recover_eq_cumulative {b t : ℝ} (ht : t ≤ b) {N : Measure (ℝ × ℝ)} (h : cumulative N b ≠ ⊤)
    : recover b (skeleton b N) t = cumulative N t := by
  refine le_antisymm ?_ (le_iInf₂ fun q hq => cumulative_mono N (le_min (hq.elim le_of_lt fun h => ht.trans h) ht))
  rcases ht.eq_or_lt with rfl | ht
  · obtain ⟨q,hq⟩ := exists_rat_gt t
    refine (iInf₂_le q (Or.inl hq)).trans (le_of_eq ?_)
    rw [skeleton,min_eq_right hq.le]
  · refine le_of_not_gt fun hlt => ?_
    have h₁ : Tendsto (hazardMeasure N ∘ Iic) (𝓝[Ioi t] t) (𝓝 (hazardMeasure N (⋂ r > t, Iic r))) :=
      tendsto_measure_biInter_gt (fun r _ => measurableSet_Iic.nullMeasurableSet) (fun _ _ _ hij => Iic_subset_Iic.mpr hij) ⟨b,ht,by rwa [hazardMeasure_apply]⟩
    have h₂ : (⋂ r > t, Iic r) = Iic t := by
      ext x
      simp only [mem_iInter,mem_Iic]
      exact ⟨fun h => le_of_forall_gt_imp_ge_of_dense h,fun h r hr => h.trans (le_of_lt hr)⟩
    rw [h₂,hazardMeasure_apply] at h₁
    obtain ⟨r,hr,hr'⟩ := ((h₁.eventually (gt_mem_nhds hlt)).and (Ioo_mem_nhdsGT ht)).exists
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hr'.1
    rw [Function.comp_apply,hazardMeasure_apply] at hr
    refine (lt_of_le_of_lt (iInf₂_le q (Or.inl hq)) (lt_of_le_of_lt ?_ hr)).false
    exact cumulative_mono N ((min_le_left _ _).trans hq'.le)

variable {K : Type*} [Fintype K]

theorem cumulative_eq_sum (σ : K → ℝ) (s : K → ℝ) (t : ℝ) : cumulative (jumps σ s) t = ∑ k, if σ k ≤
    t then ENNReal.ofReal (s k) else 0 := by
  rw [cumulative,through,lintegral_jumps _ _ (measurable_size.indicator (measurableSet_upto t)),tsum_fintype]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [indicator_apply,mem_ofPred_eq,size]

theorem cumulative_add (N N' : Measure (ℝ × ℝ)) (t : ℝ) : cumulative (N+N') t = cumulative N t+cumulative N' t := lintegral_add_measure _ _ _

/-- After a small nonnegative addition, the recovered path is close to the path of the fixed jumps. -/
theorem recover_add_bounds {b t : ℝ} (ht : t ≤ b) (σ : K → ℝ) (s : K → ℝ) {w : ℚ → ℝ≥0∞} {W : ℝ≥0∞}
    (hw : ∀ q, w q ≤ W) :
    cumulative (jumps σ s) t ≤ recover b (skeleton b (jumps σ s)+w) t ∧ recover b (skeleton b (jumps σ s)+w) t ≤ cumulative (jumps σ s) t+W := by
  constructor
  · exact le_iInf₂ fun q hq => (cumulative_mono _ (le_min (hq.elim le_of_lt fun h => ht.trans h) ht)).trans le_self_add
  · obtain ⟨q,hq,hq'⟩ : ∃ q : ℚ, (t < q ∨ b ≤ q) ∧ skeleton b (jumps σ s) q = cumulative (jumps σ s) t := by
      rcases ht.eq_or_lt with rfl | ht
      · obtain ⟨q,hq⟩ := exists_rat_gt t
        exact ⟨q,Or.inl hq,by rw [skeleton,min_eq_right hq.le]⟩
      · have h₁ : ∀ᶠ r in 𝓝[>] t, ∀ k, ¬(t < σ k ∧ σ k ≤ r) := eventually_all.mpr fun k => by
          by_cases h : t < σ k
          · filter_upwards [Ioo_mem_nhdsGT h] with r hr h'
            exact (hr.2.trans_le h'.2).false
          · exact Eventually.of_forall fun _ h' => h h'.1
        obtain ⟨r,hr,hr'⟩ := (h₁.and (Ioo_mem_nhdsGT ht)).exists
        obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hr'.1
        refine ⟨q,Or.inl hq,?_⟩
        rw [skeleton,min_eq_left (hq'.le.trans hr'.2.le),cumulative_eq_sum,cumulative_eq_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have h₂ : σ k ≤ q ↔ σ k ≤ t := ⟨fun h => not_lt.mp fun h' => hr k ⟨h',h.trans hq'.le⟩,fun h => h.trans hq.le⟩
        simp only [h₂]
    refine (iInf₂_le q hq).trans ?_
    rw [Pi.add_apply,hq']
    exact add_le_add le_rfl (hw q)

theorem skeleton_add (b : ℝ) (N N' : Measure (ℝ × ℝ)) : skeleton b (N+N') = skeleton b N+skeleton b N' := funext fun _ => cumulative_add _ _ _

/-- The mean of the cumulative hazard function in the extended half-line. -/
theorem lintegral_cumulative (σ : K → ℝ) (B : K → Measure ℝ) [∀ k, IsProbabilityMeasure (B k)] (ν : Measure (ℝ × ℝ)) [SFinite ν] (t : ℝ) :
    ∫⁻ N, cumulative N t ∂processLaw σ B ν = (∑ k, if σ k ≤ t then ∫⁻ s, ENNReal.ofReal s ∂B k else 0)+cumulative ν t := by
  rw [lintegral_process σ B ν (measurable_cumulative t)]
  have h₁ (s : K → ℝ) : ∫⁻ N, cumulative (jumps σ s+N) t ∂PoissonProcess.law ν = cumulative (jumps σ s) t+cumulative ν t := by
    simp only [cumulative_add]
    rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
    exact congrArg _
        (SurvivalPosterior.mean_integral_eq ν (measurable_size.indicator (measurableSet_upto t)))
  simp only [h₁,cumulative_eq_sum]
  have m₁ (k : K) : Measurable fun s : K → ℝ => if σ k ≤ t then ENNReal.ofReal (s k) else 0 := by
    split_ifs
    · exact (measurable_pi_apply k).ennreal_ofReal
    · exact measurable_const
  rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one,lintegral_finsetSum _ fun k _ => m₁ k]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs
  · exact (measurePreserving_eval_infinitePi B k).lintegral_comp ENNReal.measurable_ofReal
  · exact lintegral_zero

/-- The mean of the cumulative hazard function. -/
theorem integral_processLaw_eq (σ : K → ℝ) (B : K → Measure ℝ) [∀ k, IsProbabilityMeasure (B k)]
    (hB : ∀ k, ∀ᵐ s ∂B k, s ∈ Icc (0 : ℝ) 1) (ν : Measure (ℝ × ℝ)) [SFinite ν] {t : ℝ}
      (hν : cumulative ν t ≠ ⊤) :
    ∫ N, (cumulative N t).toReal ∂processLaw σ B ν = (∑ k, if σ k ≤ t then ∫ s, s ∂B k else 0)+(cumulative ν t).toReal := by
  have h₁ (k : K) : ∫⁻ s, ENNReal.ofReal s ∂B k ≤ 1 := by
    refine (lintegral_mono_ae ((hB k).mono fun s hs => ENNReal.ofReal_le_one.mpr hs.2)).trans ?_
    rw [lintegral_const,measure_univ,mul_one]
  have h₂ : ∀ k ∈ Finset.univ, (if σ k ≤ t then ∫⁻ s, ENNReal.ofReal s ∂B k else 0) ≠ ⊤ := fun k _ => by
    split_ifs
    · exact ((h₁ k).trans_lt ENNReal.one_lt_top).ne
    · exact ENNReal.zero_ne_top
  have h₃ : ∫⁻ N, cumulative N t ∂processLaw σ B ν ≠ ⊤ := by
    rw [lintegral_cumulative]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.sum_ne_top.mpr h₂,hν⟩
  rw [integral_toReal (measurable_cumulative t).aemeasurable (ae_lt_top (measurable_cumulative t) h₃),lintegral_cumulative,ENNReal.toReal_add (ENNReal.sum_ne_top.mpr h₂) hν,ENNReal.toReal_sum h₂]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs
  · exact (integral_eq_lintegral_of_nonneg_ae ((hB k).mono fun s hs => hs.1) aestronglyMeasurable_id).symm
  · exact ENNReal.toReal_zero

end NonparametricBayes.HazardPaths
