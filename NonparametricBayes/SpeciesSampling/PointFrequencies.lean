/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.SpeciesSampling.DirectingMeasure
public import NonparametricBayes.SpeciesSampling.RankedMasses

/-! # Uniform convergence of the frequencies of points
Independent observations with a common law repeat only the atoms of this law. The largest difference between the frequency of a point and its probability therefore converges to zero almost surely, over all points at once. The ranked frequencies converge to the ranked masses of the atoms. This gives the last assertion of Theorem 14.7 of Ghosal and van der Vaart (2017), p. 440.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.Exchangeable

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]

/-- Independent observations with a common law repeat only the atoms of this law. -/
theorem ae_measure_singleton_ne_zero (P : Measure S) [IsProbabilityMeasure P] :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => P), ∀ i j, i ≠ j → x i = x j → P {x i} ≠ 0 := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  by_cases hij : i = j
  · exact ae_of_all _ fun _ h => absurd hij h
  have hA : MeasurableSet {s : S | P {s} = 0} := by
    have h : Measurable fun s : S => P {s} := by
      have h₁ : MeasurableSet {z : S × S | z.1 = z.2} := measurableSet_diagonal
      have e : (fun s : S => P {s}) = fun s => P (Prod.mk s ⁻¹' {z : S × S | z.1 = z.2}) := funext fun s => congrArg P (Set.ext fun t => eq_comm)
      rw [e]
      exact measurable_measure_prodMk_left h₁
    exact h (measurableSet_singleton 0)
  have hm : Measurable fun x : ℕ → S => (x i,x j) := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hl : (Measure.infinitePi fun _ : ℕ => P).map (fun x => (x i,x j)) = P.prod P := by
    have h := (iIndepFun_infinitePi (P := fun _ : ℕ => P) (X := fun _ => id) fun _ => measurable_id).indepFun hij
    have h₁ := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable).mp h
    refine h₁.trans ?_
    rw [Measure.infinitePi_map_eval,Measure.infinitePi_map_eval]
  have hB : MeasurableSet {z : S × S | z.1 = z.2 ∧ P {z.1} = 0} := measurableSet_diagonal.inter (measurable_fst hA)
  have h₀ : (P.prod P) {z : S × S | z.1 = z.2 ∧ P {z.1} = 0} = 0 := by
    rw [Measure.prod_apply hB]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun s => ?_)
    by_cases hs : P {s} = 0
    · refine measure_mono_null (fun t ht => ?_) hs
      exact ht.1.symm
    · refine measure_mono_null (fun t ht => ?_) measure_empty
      exact hs ht.2
  have h : ∀ᵐ z ∂(Measure.infinitePi fun _ : ℕ => P).map (fun x => (x i,x j)), ¬(z.1 = z.2 ∧ P {z.1} = 0) := by
    rw [hl]
    exact measure_eq_zero_iff_ae_notMem.mp h₀
  filter_upwards [ae_of_ae_map hm.aemeasurable h] with x hx _ he h₁
  exact hx ⟨he,h₁⟩

omit [StandardBorelSpace S] in
theorem frequency_nonneg (N : ℕ) (x : ℕ → S) (s : S) : 0 ≤ (pointAverage N x : Measure S).real {s} := measureReal_nonneg

/-- A point that is not repeated has frequency at most `1/(N+1)`. -/
theorem measureReal_pointAverage_le {x : ℕ → S} {s : S} (h : ∀ i j, i ≠ j → x i = x j → x i ≠ s)
    (N : ℕ) :
    (pointAverage N x : Measure S).real {s} ≤ ((N+1 : ℕ) : ℝ)⁻¹ := by
  rw [measureReal_pointAverage_eq_empirical (measurableSet_singleton s)]
  refine (mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_)
  by_cases hs : ∃ i : Fin (N+1), x i = s
  · obtain ⟨i,hi⟩ := hs
    rw [Finset.sum_eq_single i]
    · exact indicator_le_self' (fun _ _ => zero_le_one) _
    · intro j _ hj
      refine indicator_of_notMem (fun hj' => ?_) _
      exact h j i (fun hh => hj (Fin.ext hh)) (Eq.trans (show x j = s from hj') hi.symm) hj'
    · exact fun hn => absurd (Finset.mem_univ i) hn
  · refine (Finset.sum_nonpos fun i _ => ?_).trans zero_le_one
    exact (indicator_of_notMem (s := ({s} : Set S)) (a := x i) (fun hi => hs ⟨i,hi⟩) fun _ => (1 : ℝ)).le

/-- The frequencies of all points converge to their probabilities uniformly, almost surely. -/
theorem ae_eventually_abs_measureReal_pointAverage_le (P : Measure S) [IsProbabilityMeasure P] :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => P), ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ s, abs ((pointAverage N x : Measure S).real {s}-P.real {s}) ≤ ε := by
  classical
  let A := {s : S | P {s} ≠ 0}
  have hA : A.Countable := by
    have h := Measure.countable_meas_pos_of_disjoint_iUnion (μ := P) (As := fun s : S => ({s} : Set S)) (fun s => measurableSet_singleton s)
      (fun s t h => disjoint_singleton.mpr h)
    exact h.mono fun s hs => pos_iff_ne_zero.mpr hs
  have hF (ε : ℝ) (hε : 0 < ε) : ∃ F : Finset S, P.real (A \ F) ≤ ε := by
    rcases A.eq_empty_or_nonempty with h | h
    · refine ⟨∅,?_⟩
      rw [h,empty_sdiff,measureReal_empty]
      exact hε.le
    obtain ⟨a,ha⟩ := hA.exists_eq_range h
    let B (k : ℕ) := A \ ((Finset.range k).image a : Finset S)
    have hB (k : ℕ) : MeasurableSet (B k) := hA.measurableSet.diff (Finset.measurableSet _)
    have h₁ : Antitone B := fun k l hkl => sdiff_subset_sdiff_right (Finset.coe_subset.mpr (Finset.image_subset_image (Finset.range_mono hkl)))
    have h₂ : ⋂ k, B k = ∅ := by
      refine eq_empty_of_forall_notMem fun s hs => ?_
      obtain ⟨i,rfl⟩ : s ∈ range a := ha ▸ (mem_iInter.mp hs 0).1
      exact (mem_iInter.mp hs (i+1)).2 (Finset.mem_coe.mpr (Finset.mem_image_of_mem a (Finset.self_mem_range_succ i)))
    have h₃ := tendsto_measure_iInter_atTop (μ := P) (fun k => (hB k).nullMeasurableSet) h₁ ⟨0,measure_ne_top _ _⟩
    rw [h₂,measure_empty] at h₃
    have h₄ := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h₃
    obtain ⟨k,hk⟩ := (h₄.eventually_lt_const (show (0 : ℝ≥0∞).toReal < ε from hε)).exists
    exact ⟨(Finset.range k).image a,le_of_lt hk⟩
  let q (n : ℕ) : ℝ := 1/((n : ℝ)+1)
  have hq (n : ℕ) : 0 < q n := Nat.one_div_pos_of_nat
  choose F hF' using fun n => hF (q n) (hq n)
  have h₁ :=
      ae_all_iff.mpr fun n => ae_tendsto_measureReal_pointAverage P
        (hA.measurableSet.diff (F n).measurableSet)
  have h₂ : ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => P), ∀ s ∈ A, Tendsto (fun N => (pointAverage N x : Measure S).real {s}) atTop (𝓝 (P.real {s})) :=
    (ae_ball_iff hA).mpr fun s _ => ae_tendsto_measureReal_pointAverage P
      (measurableSet_singleton s)
  filter_upwards [h₁,h₂,ae_measure_singleton_ne_zero P] with x h₁ h₂ h₃ ε hε
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (half_pos hε)
  have hn' : q n < ε/2 := hn
  have h₄ : ∀ᶠ N in atTop, ∀ s ∈ (F n).filter (· ∈ A), abs ((pointAverage N x : Measure S).real {s}-P.real {s}) ≤ ε := by
    refine (Finset.eventually_all _).mpr fun s hs => ?_
    filter_upwards [Metric.tendsto_nhds.mp (h₂ s (Finset.mem_filter.mp hs).2) ε hε] with N hN
    exact hN.le
  have h₅ : ∀ᶠ N in atTop, (pointAverage N x : Measure S).real (A \ F n) < ε :=
    (h₁ n).eventually_lt_const (by linarith [hF' n])
  have h₆ : ∀ᶠ N : ℕ in atTop, ((N+1 : ℕ) : ℝ)⁻¹ < ε := by
    have h := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    exact h.eventually_lt_const hε
  filter_upwards [h₄,h₅,h₆] with N h₄ h₅ h₆ s
  by_cases hs : s ∈ A
  · by_cases hsF : s ∈ F n
    · exact h₄ s (Finset.mem_filter.mpr ⟨hsF,hs⟩)
    · have hsub : ({s} : Set S) ⊆ A \ F n := singleton_subset_iff.mpr ⟨hs,hsF⟩
      have h₇ := (measureReal_mono (μ := (pointAverage N x : Measure S)) hsub).trans h₅.le
      have h₈ := (measureReal_mono (μ := P) hsub).trans (hF' n)
      exact abs_sub_le_iff.mpr ⟨by linarith [measureReal_nonneg (μ := P) (s := {s})],by linarith [frequency_nonneg N x s]⟩
  · have h₇ : P {s} = 0 := not_not.mp hs
    rw [measureReal_def P,h₇,ENNReal.toReal_zero,sub_zero,abs_of_nonneg (frequency_nonneg N x s)]
    exact (measureReal_pointAverage_le (fun i j hij he hi => h₃ i j hij he (hi ▸ h₇)) N).trans h₆.le

/-- The ranked frequencies converge to the ranked masses of the atoms, almost surely. -/
theorem ae_tendsto_ranked (P : Measure S) [IsProbabilityMeasure P] :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => P), ∀ j, Tendsto (fun N => RankedMasses.ranked (fun s => (pointAverage N x : Measure S).real {s}) j) atTop
      (𝓝 (RankedMasses.ranked (fun s => P.real {s}) j)) := by
  filter_upwards [ae_eventually_abs_measureReal_pointAverage_le P] with x hx j
  exact RankedMasses.ranked_tendsto (C := 1) (fun _ _ => measureReal_nonneg) (fun _ _ => measureReal_le_one) (fun _ => measureReal_nonneg) (fun _ => measureReal_le_one) hx j

end NonparametricBayes.Exchangeable
