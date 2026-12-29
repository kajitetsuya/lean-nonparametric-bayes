/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.SpeciesSampling.PointFrequencies

/-! # Averages over the different observations
Used for GV (2017), Theorem 14.38, p. 470. The limit of the number of different observations is the first step in the proof of Theorem 14.27, p. 462. For independent observations from one law, the sum of a bounded function over the different observations, divided by the sample size, converges almost surely to the integral over the part of the law without atoms. In particular, the number of different observations divided by the sample size converges to the mass of this part.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace NonparametricBayes.DistinctAverages

variable {S : Type*} [MeasurableSpace S]

/-- The points with positive mass. -/
def atoms (P : Measure S) : Set S := {s | P {s} ≠ 0}

/-- The part of a measure without atoms. -/
def diffusePart (P : Measure S) : Measure S := P.restrict (atoms P)ᶜ

/-- The part of a measure on its atoms. -/
def discretePart (P : Measure S) : Measure S := P.restrict (atoms P)

/-- The sum of a function over the different values among the first observations. -/
def distinctSum (f : S → ℝ) (x : ℕ → S) (n : ℕ) : ℝ := ∑ s ∈ (Finset.range n).image x, f s

variable [MeasurableSingletonClass S]

theorem countable_atoms (P : Measure S) [IsFiniteMeasure P] : (atoms P).Countable := by
  have h := Measure.countable_meas_pos_of_disjoint_iUnion (μ := P) (As := fun s : S => ({s} : Set S)) (fun s => measurableSet_singleton s)
    (fun s t h => disjoint_singleton.mpr h)
  exact h.mono fun s hs => pos_iff_ne_zero.mpr hs

theorem measurableSet_atoms (P : Measure S) [IsFiniteMeasure P] : MeasurableSet (atoms P) := (countable_atoms P).measurableSet

theorem discretePart_add_diffusePart_eq (P : Measure S) [IsFiniteMeasure P] :
    discretePart P+diffusePart P = P := Measure.restrict_add_restrict_compl (measurableSet_atoms P)

/-- The part without atoms gives mass zero to every point. -/
theorem diffusePart_singleton (P : Measure S) [IsFiniteMeasure P] (s : S) : diffusePart P {s} = 0 := by
  unfold diffusePart
  rw [Measure.restrict_apply (measurableSet_singleton s)]
  by_cases h : P {s} = 0
  · exact measure_mono_null inter_subset_left h
  · refine measure_mono_null (fun t ht => ?_) measure_empty
    exact ht.2 (by rw [mem_singleton_iff.mp ht.1]; exact h)

/-- Finitely many atoms have almost all the mass of the atoms. -/
theorem exists_measureReal_atoms_lt (P : Measure S) [IsFiniteMeasure P] {ε : ℝ} (hε : 0 < ε) : ∃ F :
    Finset S, P.real (atoms P \ F) < ε := by
  have hA := countable_atoms P
  rcases (atoms P).eq_empty_or_nonempty with h | h
  · refine ⟨∅,?_⟩
    rw [h,empty_sdiff,measureReal_empty]
    exact hε
  obtain ⟨a,ha⟩ := hA.exists_eq_range h
  let B (k : ℕ) := atoms P \ ((Finset.range k).image a : Finset S)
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
  exact ⟨(Finset.range k).image a,hk⟩

omit [MeasurableSingletonClass S] in
/-- The strong law for averages of the first observations. -/
theorem ae_tendsto_average (P : Measure S) [IsProbabilityMeasure P] {g : S → ℝ} (hg : Measurable g)
    (hi : Integrable g P) :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => P), Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, g (x i))/n) atTop (𝓝 (∫ s, g s ∂P)) := by
  have he (i : ℕ) : MeasurePreserving (fun x : ℕ → S => x i) (Measure.infinitePi fun _ : ℕ => P) P := measurePreserving_eval_infinitePi _ i
  have hind : iIndepFun (fun i (x : ℕ → S) => g (x i)) (Measure.infinitePi fun _ : ℕ => P) := iIndepFun_infinitePi (P := fun _ : ℕ => P) (X := fun _ => g) fun _ => hg
  have hid (i : ℕ) : IdentDistrib (fun x : ℕ → S => g (x i)) (fun x : ℕ → S => g (x 0)) (Measure.infinitePi fun _ : ℕ => P) (Measure.infinitePi fun _ : ℕ => P) := by
    have h : IdentDistrib (fun x : ℕ → S => x i) (fun x : ℕ → S => x 0) (Measure.infinitePi fun _ : ℕ => P) (Measure.infinitePi fun _ : ℕ => P) :=
      ⟨(he i).measurable.aemeasurable,(he 0).measurable.aemeasurable,(he i).map_eq.trans (he 0).map_eq.symm⟩
    exact h.comp hg
  have h := strong_law_ae_real (fun i (x : ℕ → S) => g (x i)) ((he 0).integrable_comp_of_integrable hi) (fun i j hij => hind.indepFun hij) hid
  have h₁ : ∫ x, g (x 0) ∂(Measure.infinitePi fun _ : ℕ => P) = ∫ s, g s ∂P := by
    have h₂ := integral_map (μ := Measure.infinitePi fun _ : ℕ => P) (he 0).measurable.aemeasurable (f := g) hg.aestronglyMeasurable
    rw [(he 0).map_eq] at h₂
    exact h₂.symm
  rw [h₁] at h
  exact h

omit [MeasurableSingletonClass S] in
/-- The sum over the different values and the sum over the observations that are not atoms differ by at most `B` times the size of a finite set plus the number of observations at atoms outside this set. -/
theorem abs_distinctSum_le_card {P : Measure S} {x : ℕ → S}
    (hx : ∀ i j, i ≠ j → x i = x j → P {x i} ≠ 0) {f : S → ℝ} {B : ℝ} (hB : ∀ s, abs (f s) ≤ B)
      (F : Finset S) (n : ℕ) :
    abs (distinctSum f x n-∑ i ∈ Finset.range n, (atoms P)ᶜ.indicator f (x i)) ≤ B*(F.card+∑ i ∈ Finset.range n, (atoms P \ F).indicator 1 (x i)) := by
  let I := (Finset.range n).image x
  have hB₀ (s : S) : 0 ≤ B := (abs_nonneg _).trans (hB s)
  have h₁ : ∑ i ∈ Finset.range n, (atoms P)ᶜ.indicator f (x i) = ∑ s ∈ I.filter (· ∉ atoms P), f s := by
    have h₂ : I.filter (· ∉ atoms P) = ((Finset.range n).filter fun i => x i ∉ atoms P).image x := Finset.filter_image
    rw [h₂,Finset.sum_image,Finset.sum_filter]
    · refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : x i ∈ atoms P <;> simp [h]
    · intro i hi j _ hij
      by_contra h
      exact (Finset.mem_filter.mp hi).2 (hx i j h hij)
  have h₂ : distinctSum f x n-∑ i ∈ Finset.range n, (atoms P)ᶜ.indicator f (x i) = ∑ s ∈ I.filter (· ∈ atoms P), f s := by
    rw [h₁,sub_eq_iff_eq_add]
    exact (Finset.sum_filter_add_sum_filter_not I (· ∈ atoms P) f).symm
  have h₃ : ((I.filter (· ∈ atoms P)).card : ℝ) ≤ F.card+∑ i ∈ Finset.range n, (atoms P \ F).indicator 1 (x i) := by
    have h₄ : I.filter (· ∈ atoms P) ⊆ F ∪ ((Finset.range n).filter fun i => x i ∈ atoms P \ F).image x := by
      intro s hs
      obtain ⟨h₅,h₆⟩ := Finset.mem_filter.mp hs
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h₅
      by_cases h : x i ∈ F
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem x (Finset.mem_filter.mpr ⟨hi,h₆,h⟩))
    have h₅ : ∑ i ∈ Finset.range n, (atoms P \ F).indicator (1 : S → ℝ) (x i) = ((Finset.range n).filter fun i => x i ∈ atoms P \ F).card := by
      rw [Finset.card_filter,Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : x i ∈ atoms P \ F <;> simp only [indicator,h,ite_true,ite_false,Pi.one_apply,Nat.cast_one,Nat.cast_zero]
    rw [h₅]
    exact_mod_cast (Finset.card_le_card h₄).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))
  rw [h₂]
  rcases (I.filter (· ∈ atoms P)).eq_empty_or_nonempty with h | ⟨s,_⟩
  · rw [h,Finset.sum_empty,abs_zero]
    have : 0 ≤ B := hB₀ (x 0)
    refine mul_nonneg this (add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ => indicator_nonneg (fun _ _ => zero_le_one) _))
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ B fun s _ => hB s).trans ?_)
    rw [nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left h₃ (hB₀ s)

/-- The averages over the different observations converge to the integral over the part without atoms. -/
theorem tendsto_distinctSum_limit [StandardBorelSpace S] (P : Measure S) [IsProbabilityMeasure P]
    {f : S → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ s, abs (f s) ≤ B) :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => P), Tendsto (fun n : ℕ => distinctSum f x n/n) atTop (𝓝 (∫ s, f s ∂diffusePart P)) := by
  have hA := measurableSet_atoms P
  let q (k : ℕ) : ℝ := 1/((k : ℝ)+1)
  have hq (k : ℕ) : 0 < q k := Nat.one_div_pos_of_nat
  choose F hF using fun k => exists_measureReal_atoms_lt P (hq k)
  have hi : Integrable ((atoms P)ᶜ.indicator f) P := by
    refine (Integrable.of_bound (C := B) hf.aestronglyMeasurable (ae_of_all _ hB)).indicator hA.compl
  have h₁ := ae_tendsto_average P (hf.indicator hA.compl) hi
  have hD (k : ℕ) : MeasurableSet (atoms P \ (F k : Set S)) := hA.diff (F k).measurableSet
  have h₂ :=
      ae_all_iff.mpr fun k => ae_tendsto_average P ((measurable_one (α := ℝ)).indicator (hD k))
        ((integrable_const (1 : ℝ)).indicator (hD k))
  filter_upwards [h₁,h₂,Exchangeable.ae_measure_singleton_ne_zero P] with x h₃ h₄ hx
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB (x 0))
  rw [integral_indicator hA.compl] at h₃
  have h₅ : Tendsto (fun n : ℕ => distinctSum f x n/n-(∑ i ∈ Finset.range n, (atoms P)ᶜ.indicator f (x i))/n) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop']
    intro ε hε
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt (show 0 < ε/(2*(B+1)) by positivity)
    have h₆ := h₄ k
    rw [integral_indicator_one (hD k)] at h₆
    have h₇ : Tendsto (fun n : ℕ => ((F k).card : ℝ)/n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
    have h₈ := (h₇.add h₆).eventually_lt_const (show 0+P.real (atoms P \ F k) < ε/(2*(B+1)) by rw [zero_add]; exact (hF k).trans hk)
    obtain ⟨N,hN⟩ := eventually_atTop.mp (h₈.and (eventually_gt_atTop 0))
    refine ⟨N,fun n hn => ?_⟩
    obtain ⟨h₉,h₀⟩ := hN n hn.le
    have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr h₀
    rw [Real.dist_eq,sub_zero,← sub_div,abs_div,abs_of_pos hn₀]
    refine (div_le_div_of_nonneg_right (abs_distinctSum_le_card hx hB (F k) n) hn₀.le).trans_lt ?_
    rw [mul_div_assoc,add_div]
    refine (mul_le_mul_of_nonneg_left h₉.le hB₀).trans_lt ?_
    rw [mul_div_assoc',div_lt_iff₀ (by positivity)]
    nlinarith
  have h₆ := h₅.add h₃
  simp only [sub_add_cancel,zero_add] at h₆
  exact h₆

end NonparametricBayes.DistinctAverages
