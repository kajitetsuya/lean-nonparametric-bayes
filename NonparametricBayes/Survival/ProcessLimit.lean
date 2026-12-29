/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.Survival.JumpProcess
import NonparametricBayes.SpeciesSampling.WeakTools
import NonparametricBayes.SpeciesSampling.PosteriorBridge
import NonparametricBayes.Survival.HazardPaths

/-! # Weak limits of cumulative hazard processes
Used for GV (2017), Theorem 13.23, p. 417. The law of the cumulative hazard function has independent jumps at finitely many fixed times and a Poisson part. If the scaled mean of the Poisson part converges to zero, then the centered and scaled process has the same weak limit as the part with the fixed jumps. The weak limit is for the laws on the space of measures, without measurability of the process as a map to the space of bounded functions.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction
noncomputable section
namespace NonparametricBayes.ProcessLimit
open EmpiricalProcess.CubeRoot JumpProcess HazardPaths KnownJumps ProcessLaw HazardSums

/-- A weak limit under the image measures gives a weak limit for the composed maps. -/
theorem weakConv_comp {Ω Λ : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Λ n)] {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {ν : ∀ n, Measure (Λ n)} [∀ n, IsProbabilityMeasure (ν n)] {T : ∀ n, Ω n → Λ n} (hT : ∀ n, MeasurePreserving (T n) (μ n) (ν n))
    {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D] [BorelSpace D] {Y : ∀ n, Λ n → D} {L : Measure D} [IsProbabilityMeasure L] (h : WeakConv ν Y atTop L) : WeakConv μ (fun n ω => Y n (T n ω)) atTop L := by
  refine weakConv_of_forall_isClosed fun F hF => le_trans (limsup_le_limsup (Eventually.of_forall fun n => ?_)) (h.limsup_measure_le_of_isClosed hF)
  rw [← (hT n).map_eq]
  exact Measure.le_map_apply (μ := μ n) (f := T n) (hT n).measurable.aemeasurable {ω | Y n ω ∈ F}

variable {K : ℕ → Type} [∀ n, Fintype (K n)] (σ : ∀ n, K n → ℝ) (B : ∀ n, K n → Measure ℝ) [∀ n (k : K n), IsProbabilityMeasure (B n k)] (ν : ℕ → Measure (ℝ × ℝ)) [∀ n, SFinite (ν n)] (c : ℕ → ℝ) {a b : ℝ}

/-- The laws of the jumps with a numbering of the fixed times. -/
def laws (n : ℕ) (i : Fin (Fintype.card (K n))) : Measure ℝ := B n ((Fintype.equivFin (K n)).symm i)

instance (n : ℕ) (i : Fin (Fintype.card (K n))) : IsProbabilityMeasure (laws B n i) := by unfold laws; infer_instance

/-- The fixed times with a numbering. -/
def times (n : ℕ) (i : Fin (Fintype.card (K n))) : ℝ := σ n ((Fintype.equivFin (K n)).symm i)

theorem measurePreserving_infinitePi (n : ℕ) :
    MeasurePreserving
      (fun (s : K n → ℝ) (i : Fin (Fintype.card (K n))) => s ((Fintype.equivFin (K n)).symm i))
        (Measure.infinitePi (B n)) (Measure.pi (laws B n)) := by
  have hm : Measurable fun (s : K n → ℝ) (i : Fin (Fintype.card (K n))) => s ((Fintype.equivFin (K n)).symm i) := Measurable.of_eval fun _ => measurable_pi_apply _
  refine ⟨hm,(Measure.pi_eq fun t ht => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi ht)]
  have h₁ : (fun (s : K n → ℝ) (i : Fin (Fintype.card (K n))) => s ((Fintype.equivFin (K n)).symm i)) ⁻¹' (univ.pi t) = univ.pi fun k => t (Fintype.equivFin (K n) k) := by
    ext s
    simp only [mem_preimage,mem_univ_pi]
    exact ⟨fun h k => by simpa only [Equiv.symm_apply_apply] using h (Fintype.equivFin (K n) k),fun h i => by simpa only [Equiv.apply_symm_apply] using h ((Fintype.equivFin (K n)).symm i)⟩
  rw [h₁,Measure.infinitePi_eq_pi,Measure.pi_pi]
  exact (Equiv.prod_comp (Fintype.equivFin (K n)).symm fun k => B n k (t (Fintype.equivFin (K n) k))).symm.trans (Finset.prod_congr rfl fun i _ => by rw [Equiv.apply_symm_apply,laws])

/-- The centered and scaled cumulative hazard function on an interval. -/
def hazardProcess (a b : ℝ) (n : ℕ) (N : Measure (ℝ × ℝ)) : LInf (Icc a b) := toLInf fun t : Icc a b => c n*((cumulative N t).toReal-∫ N', (cumulative N' t).toReal ∂processLaw (σ n) (B n) (ν n))

/-- The process as a function of the values at the rational times. -/
def fromSkeleton (a b : ℝ) (n : ℕ) (w : ℚ → ℝ≥0∞) : LInf (Icc a b) := toLInf fun t : Icc a b => c n*((recover b w t).toReal-∫ N', (cumulative N' t).toReal ∂processLaw (σ n) (B n) (ν n))

omit [∀ n k, IsProbabilityMeasure (B n k)] in
theorem path_eq (n : ℕ) (s : K n → ℝ) (t : ℝ) : path (laws B) (times σ) c n (fun i => s ((Fintype.equivFin (K n)).symm i)) t = c n*((∑ k, if σ n k ≤ t then clip (s k) else 0)-∑ k, if σ n k ≤ t then ∫ z, clip z ∂B n k else 0) := by
  rw [← Finset.sum_sub_distrib,Finset.mul_sum,path]
  refine (Equiv.sum_comp (Fintype.equivFin (K n)).symm fun k => (if σ n k ≤ t then c n*clip (s k) else 0)-∫ z, (if σ n k ≤ t then c n*clip z else 0) ∂B n k).trans (Finset.sum_congr rfl fun k _ => ?_)
  split_ifs
  · rw [integral_const_mul,mul_sub]
  · rw [integral_zero,sub_zero,mul_zero]

/-- The Poisson part does not change the weak limit. -/
theorem weakConv_processLaw (hc : ∀ n, 0 ≤ c n) (hB : ∀ n k, ∀ᵐ s ∂B n k, s ∈ Icc (0 : ℝ) 1)
    (hν : ∀ n, cumulative (ν n) b ≠ ⊤)
      (h₀ : Tendsto (fun n => c n*(cumulative (ν n) b).toReal) atTop (𝓝 0))
    {L : Measure (LInf (Icc a b))} [IsProbabilityMeasure L] (h : WeakConv (fun n => Measure.pi (laws B n)) (process (laws B) (times σ) c a b) atTop L) :
    WeakConv (fun n => processLaw (σ n) (B n) (ν n)) (hazardProcess σ B ν c a b) atTop L := by
  have (n : ℕ) : IsProbabilityMeasure (processLaw (σ n) (B n) (ν n)) :=
      isProbabilityMeasure_processLaw _ _ _
  have hs := measurable_skeleton b
  have (n : ℕ) : IsProbabilityMeasure ((PoissonProcess.law (ν n)).map (skeleton b)) := (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
  let μ (n : ℕ) : Measure ((K n → ℝ) × (ℚ → ℝ≥0∞)) := (Measure.infinitePi (B n)).prod ((PoissonProcess.law (ν n)).map (skeleton b))
  have hμ (n : ℕ) : IsProbabilityMeasure (μ n) := inferInstanceAs (IsProbabilityMeasure ((Measure.infinitePi (B n)).prod ((PoissonProcess.law (ν n)).map (skeleton b))))
  let T (n : ℕ) (p : (K n → ℝ) × (ℚ → ℝ≥0∞)) : ℚ → ℝ≥0∞ := skeleton b (jumps (σ n) p.1)+p.2
  have hT (n : ℕ) : Measurable (T n) := ((hs.comp (measurable_jumps (σ n))).comp measurable_fst).add measurable_snd
  have e₁ (n : ℕ) : (μ n).map (T n) = (processLaw (σ n) (B n) (ν n)).map (skeleton b) := by
    have h₁ : μ n = ((Measure.infinitePi (B n)).prod (PoissonProcess.law (ν n))).map (Prod.map id (skeleton b)) := by
      rw [← Measure.map_prod_map _ _ measurable_id hs,Measure.map_id]
    rw [h₁,Measure.map_map (hT n) (measurable_id.prodMap hs),processLaw,Measure.map_map hs (measurable_process _)]
    congr 1
    funext p
    exact (skeleton_add b _ _).symm
  have w₁ : WeakConv μ (fun n p => process (laws B) (times σ) c a b n fun i => p.1 ((Fintype.equivFin (K n)).symm i)) atTop L :=
    weakConv_comp
      (T := fun n (p : (K n → ℝ) × (ℚ → ℝ≥0∞)) i => p.1 ((Fintype.equivFin (K n)).symm i))
        (fun n => (measurePreserving_infinitePi B n).comp measurePreserving_fst) h
  have w₂ : WeakConv μ (fun n p => fromSkeleton σ B ν c a b n (T n p)) atTop L := by
    refine w₁.of_distTendstoOuterProb fun ε hε => ?_
    obtain ⟨q,hq⟩ := exists_rat_gt b
    have m₁ : Measurable fun w : ℚ → ℝ≥0∞ => w q := measurable_pi_apply q
    have m₃ (n : ℕ) : Measurable fun p : (K n → ℝ) × (ℚ → ℝ≥0∞) => p.2 q := m₁.comp measurable_snd
    have h₁ (n : ℕ) : ∀ᵐ p ∂μ n, (∀ k, p.1 k ∈ Icc (0 : ℝ) 1) ∧ ∀ r, p.2 r ≤ p.2 q := by
      have h₂ : ∀ᵐ s ∂Measure.infinitePi (B n), ∀ k, s k ∈ Icc (0 : ℝ) 1 := ae_all_iff.mpr fun k => (measurePreserving_eval_infinitePi (B n) k).quasiMeasurePreserving.ae (hB n k)
      have h₃ : ∀ᵐ w ∂(PoissonProcess.law (ν n)).map (skeleton b), ∀ r, w r ≤ w q :=
        ae_all_iff.mpr fun r => (ae_map_iff hs.aemeasurable (measurableSet_le (measurable_pi_apply r) m₁)).mpr (ae_of_all _ fun N => cumulative_mono N (le_min ((min_le_right _ _).trans hq.le) (min_le_right _ _)))
      exact (Measure.quasiMeasurePreserving_fst.ae h₂).and (Measure.quasiMeasurePreserving_snd.ae h₃)
    have h₄ (n : ℕ) : ∫⁻ p, p.2 q ∂μ n = cumulative (ν n) b := by
      rw [(measurePreserving_snd (μ := Measure.infinitePi (B n)) (ν := (PoissonProcess.law (ν n)).map (skeleton b))).lintegral_comp m₁,lintegral_map m₁ hs]
      simp only [skeleton,min_eq_right hq.le]
      exact SurvivalPosterior.mean_integral_eq (ν n)
          (measurable_size.indicator (measurableSet_upto b))
    have h₅ : Tendsto (fun n => ENNReal.ofReal (c n*(cumulative (ν n) b).toReal/(ε/2))) atTop (𝓝 0) := by
      simpa only [zero_div,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (h₀.div_const (ε/2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₅ (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [h₀.eventually (gt_mem_nhds (half_pos hε))] with n hn
    have h₆ : μ n {p | ENNReal.ofReal (ε/2) ≤ ENNReal.ofReal (c n)*p.2 q} ≤ ENNReal.ofReal (c n*(cumulative (ν n) b).toReal/(ε/2)) := by
      have m₂ : Measurable fun p : (K n → ℝ) × (ℚ → ℝ≥0∞) => ENNReal.ofReal (c n)*p.2 q := (m₃ n).const_mul _
      refine (meas_ge_le_lintegral_div m₂.aemeasurable (ENNReal.ofReal_pos.mpr (half_pos hε)).ne' ENNReal.ofReal_ne_top).trans (le_of_eq ?_)
      rw [lintegral_const_mul (ENNReal.ofReal (c n)) (m₃ n),h₄,ENNReal.ofReal_div_of_pos (half_pos hε),ENNReal.ofReal_mul (hc n),ENNReal.ofReal_toReal (hν n)]
    refine le_trans (measure_mono_ae ?_) h₆
    filter_upwards [h₁ n,ae_lt_top (m₃ n) ((h₄ n).trans_ne (hν n))] with p hp hp' hd
    by_contra hlt
    rw [not_le,← ENNReal.ofReal_toReal hp'.ne,← ENNReal.ofReal_mul (hc n),ENNReal.ofReal_lt_ofReal_iff (half_pos hε)] at hlt
    refine absurd hd (not_lt.mpr ?_)
    rw [dist_comm]
    refine NonparametricBayes.PosteriorArray.toLInf_dist_le hε.le
        (bddAbove_range_norm_path _ _ _ hc n _) fun t => ?_
    have hJ : cumulative (jumps (σ n) p.1) t ≠ ⊤ := by
      rw [cumulative_eq_sum]
      refine ENNReal.sum_ne_top.mpr fun k _ => ?_
      split_ifs
      · exact ENNReal.ofReal_ne_top
      · exact ENNReal.zero_ne_top
    have hJ' : (cumulative (jumps (σ n) p.1) t).toReal = ∑ k, if σ n k ≤ t then clip (p.1 k) else 0 := by
      rw [cumulative_eq_sum,
          ENNReal.toReal_sum fun k _ => by split_ifs <;> simp only
                                             [ne_eq,ENNReal.ofReal_ne_top,ENNReal.zero_ne_top,
                                               not_false_eq_true]]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs
      · rw [ENNReal.toReal_ofReal (hp.1 k).1,clip_eq (hp.1 k)]
      · exact ENNReal.toReal_zero
    obtain ⟨r₁,r₂⟩ := recover_add_bounds t.2.2 (σ n) p.1 hp.2
    have r₃ : recover b (T n p) t ≠ ⊤ := (r₂.trans_lt (ENNReal.add_lt_top.mpr ⟨hJ.lt_top,hp'⟩)).ne
    have r₄ := ENNReal.toReal_mono r₃ r₁
    have r₅ := ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hJ.lt_top,hp'⟩).ne r₂
    rw [ENNReal.toReal_add hJ hp'.ne] at r₅
    have hν' : cumulative (ν n) t ≤ cumulative (ν n) b := cumulative_mono _ t.2.2
    have r₆ := ENNReal.toReal_mono (hν n) hν'
    have r₇ : ∫ N, (cumulative N t).toReal ∂processLaw (σ n) (B n) (ν n) = (∑ k, if σ n k ≤ t then ∫ z, clip z ∂B n k else 0)+(cumulative (ν n) t).toReal := by
      rw [integral_processLaw_eq (σ n) (B n) (hB n) (ν n) (hν'.trans_lt (hν n).lt_top).ne]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_congr_ae ((hB n k).mono fun s hs => (clip_eq hs).symm)]
    rw [path_eq,r₇,← hJ']
    have r₈ : 0 ≤ (cumulative (ν n) t).toReal := ENNReal.toReal_nonneg
    change abs (c n*((recover b (T n p) t).toReal-_)-_) ≤ ε
    generalize (recover b (T n p) t).toReal = u₁ at *
    generalize (cumulative (jumps (σ n) p.1) t).toReal = u₂ at *
    generalize (∑ k, if σ n k ≤ t then ∫ z, clip z ∂B n k else 0) = u₃ at *
    generalize (cumulative (ν n) t).toReal = u₄ at *
    generalize (cumulative (ν n) b).toReal = u₅ at *
    generalize (p.2 q).toReal = u₆ at *
    rw [show c n*(u₁-(u₃+u₄))-c n*(u₂-u₃) = c n*(u₁-u₂)-c n*u₄ by ring,abs_le]
    have v₁ := mul_nonneg (hc n) (sub_nonneg.mpr r₄)
    have v₂ := mul_le_mul_of_nonneg_left (show u₁-u₂ ≤ u₆ by linarith) (hc n)
    have v₃ := mul_nonneg (hc n) r₈
    have v₄ := mul_le_mul_of_nonneg_left r₆ (hc n)
    constructor <;> linarith
  have w₃ : WeakConv (fun n => (μ n).map (T n)) (fromSkeleton σ B ν c a b) atTop L := WeakTools.weakConv_map hT w₂
  simp only [e₁] at w₃
  have (n : ℕ) : IsProbabilityMeasure ((processLaw (σ n) (B n) (ν n)).map (skeleton b)) := (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
  have w₄ : WeakConv (fun n => processLaw (σ n) (B n) (ν n)) (fun n N => fromSkeleton σ B ν c a b n (skeleton b N)) atTop L := weakConv_comp (fun _ => ⟨hs,rfl⟩) w₃
  refine w₄.of_distTendstoOuterProb fun ε hε => ?_
  have h₇ (n : ℕ) : processLaw (σ n) (B n) (ν n) {N | ε < dist (fromSkeleton σ B ν c a b n (skeleton b N)) (hazardProcess σ B ν c a b n N)} = 0 := by
    have h₈ : ∫⁻ N, cumulative N b ∂processLaw (σ n) (B n) (ν n) ≠ ⊤ := by
      rw [lintegral_cumulative]
      refine ENNReal.add_ne_top.mpr ⟨ENNReal.sum_ne_top.mpr fun k _ => ?_,hν n⟩
      split_ifs
      · refine ((lintegral_mono_ae ((hB n k).mono fun s hs => ENNReal.ofReal_le_one.mpr hs.2)).trans_lt ?_).ne
        rw [lintegral_const,measure_univ,mul_one]
        exact ENNReal.one_lt_top
      · exact ENNReal.zero_ne_top
    refine measure_mono_null (fun N hN => ?_) (ae_iff.mp (ae_lt_top (measurable_cumulative b) h₈))
    intro hf
    have h₉ : fromSkeleton σ B ν c a b n (skeleton b N) = hazardProcess σ B ν c a b n N := by
      unfold fromSkeleton hazardProcess
      congr 1
      funext t
      rw [recover_eq_cumulative t.2.2 hf.ne]
    have h₁₀ : ε < dist (fromSkeleton σ B ν c a b n (skeleton b N)) (hazardProcess σ B ν c a b n N) := hN
    rw [h₉,dist_self] at h₁₀
    exact h₁₀.not_gt hε
  simp only [h₇]
  exact tendsto_const_nhds

end NonparametricBayes.ProcessLimit
end
