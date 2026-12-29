/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Consistency.OuterLimit
public import NonparametricBayes.Semiparametric.LaplaceTight
public import NonparametricBayes.Coverage.GaussianIntervals
public import NonparametricBayes.Coverage.ExactQuantile

/-! # Limits of exact credible radii
Giordano and Kekkonen, arXiv:1811.04058v4, Corollary 5, PDF p. 6 and supplement p. 28. These statements concern random laws on the line, and use neither linearity nor a specific model. The number in the limit is a radius, and the diameter is twice as large.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.CredibleInterval
open FractionalPosterior

variable {v : ℝ≥0} {a b p z : ℝ}

theorem measure_gaussianReal_eq_nominal (hv : 0 < v) (z : ℝ) :
    gaussianReal 0 v (Icc (-(z*√(v:ℝ))) (z*√(v:ℝ))) = nominal z := by
  have h := measure_gaussianReal_interval_eq_nominal 0 hv z
  rwa [interval,zero_sub,zero_add] at h

theorem symmetric_strict_lt (hv : 0 < v) (hab : a < b) (hb : 0 < b) :
    gaussianReal 0 v (Icc (-a) a) < gaussianReal 0 v (Icc (-b) b) := by
  have hc : max a 0 < b := max_lt hab hb
  have h₁ : 0 < gaussianReal 0 v (Ioc (max a 0) b) := by
    refine pos_iff_ne_zero.mpr fun h => ?_
    have := gaussianReal_absolutelyContinuous' 0 hv.ne' h
    rw [volume_Ioc] at this
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hc)).ne' this
  have hd : Disjoint (Icc (-a) a) (Ioc (max a 0) b) :=
    disjoint_left.mpr fun x hx hy => absurd hx.2 (not_le.mpr ((le_max_left _ _).trans_lt hy.1))
  have hs : Icc (-a) a ∪ Ioc (max a 0) b ⊆ Icc (-b) b := by
    refine union_subset (Icc_subset_Icc (by linarith) hab.le) fun x hx => ⟨?_,hx.2⟩
    have := (le_max_right a 0).trans_lt hx.1
    linarith
  refine (ENNReal.lt_add_right (measure_ne_top _ _) h₁.ne').trans_le ?_
  rw [← measure_union hd measurableSet_Ioc]
  exact measure_mono hs

variable {I : Type*} {l : Filter I} {P : I → ProbabilityMeasure ℝ} {r : I → ℝ}

/-- A radius with exact content converges to the quantile of the absolute value of the limit. -/
theorem tendsto_radius (hv : 0 < v) (h : Tendsto P l (𝓝 (centered v))) (hz : 0 < z)
    (hp : nominal z = ENNReal.ofReal p)
    (hr : ∀ᶠ i in l, (P i : Measure ℝ) (Icc (-r i) (r i)) = ENNReal.ofReal p) :
    Tendsto r l (𝓝 (z*√(v:ℝ))) := by
  have hs : 0 < z*√(v:ℝ) := mul_pos hz (sqrt_pos.mpr hv)
  have hm (a : ℝ) : Tendsto (fun i => (P i : Measure ℝ) (Icc (-a) a)) l
      (𝓝 (gaussianReal 0 v (Icc (-a) a))) := by
    refine ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h ?_
    refine gaussianReal_absolutelyContinuous 0 hv.ne' ?_
    refine measure_mono_null (t := ({-a,a} : Set ℝ)) ?_ ((Set.toFinite _).measure_zero volume)
    rcases le_or_gt (-a) a with h₁|h₁
    · rw [frontier_Icc h₁]
    · simp [Icc_eq_empty (not_le.mpr h₁)]
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun a ha => ?_⟩
  · have h₁ := symmetric_strict_lt hv ha hs
    rw [measure_gaussianReal_eq_nominal hv,hp] at h₁
    filter_upwards [hr,(hm a).eventually (gt_mem_nhds h₁)] with i h₂ h₃
    by_contra hn
    rw [← h₂] at h₃
    exact absurd (measure_mono (Icc_subset_Icc (neg_le_neg (not_lt.mp hn)) (not_lt.mp hn))) (not_le.mpr h₃)
  · have h₁ := symmetric_strict_lt hv ha (hs.trans ha)
    rw [measure_gaussianReal_eq_nominal hv,hp] at h₁
    filter_upwards [hr,(hm a).eventually (lt_mem_nhds h₁)] with i h₂ h₃
    by_contra hn
    rw [← h₂] at h₃
    exact absurd (measure_mono (Icc_subset_Icc (neg_le_neg (not_lt.mp hn)) (not_lt.mp hn))) (not_le.mpr h₃)

/-- The probability of a half line event is stable under errors that vanish in probability. -/
theorem tendsto_event {Y : Type*} [MeasurableSpace Y] {P : Measure Y} [IsFiniteMeasure P]
    {X : Y → ℝ}
    (hX : Measurable X) (h₀ : P {y | X y = 0} = 0) {D : (Σ _ : I, Y) → ℝ}
    (hD : Tendsto D (outerLimit l fun _ => P) (𝓝 0)) :
    Tendsto (fun i => P {y | 0 ≤ X y+D ⟨i,y⟩}) l (𝓝 (P {y | 0 ≤ X y})) := by
  have hb (d : ℝ) (hd : 0 < d) : Tendsto (fun i => P {y | D ⟨i,y⟩ ∉ Ioo (-d) d}) l (𝓝 0) :=
    tendsto_outerLimit_iff.mp hD (Ioo (-d) d) (Ioo_mem_nhds (neg_lt_zero.mpr hd) hd)
  let u : ℕ → ℝ := fun n => 1/((n:ℝ)+1)
  have hu (n : ℕ) : 0 < u n := Nat.one_div_pos_of_nat
  have hu' : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ha : Antitone u := fun m n h => Nat.one_div_le_one_div h
  have h₁ : Tendsto (fun n => P {y | -u n ≤ X y}) atTop (𝓝 (P {y | 0 ≤ X y})) := by
    have he : {y | 0 ≤ X y} = ⋂ n, {y | -u n ≤ X y} := by
      ext y
      simp only [mem_iInter,mem_ofPred_eq]
      refine ⟨fun h n => by linarith [hu n],fun h => ?_⟩
      have := le_of_tendsto' hu'.neg h
      rwa [neg_zero] at this
    rw [he]
    exact tendsto_measure_iInter_atTop
      (fun n => (measurableSet_le measurable_const hX).nullMeasurableSet)
      (fun m n h y hy => (neg_le_neg (ha h)).trans hy) ⟨0,measure_ne_top _ _⟩
  have h₂ : Tendsto (fun n => P {y | u n ≤ X y}) atTop (𝓝 (P {y | 0 ≤ X y})) := by
    have he : P {y | 0 ≤ X y} = P (⋃ n, {y | u n ≤ X y}) := by
      have h₃ : (⋃ n, {y | u n ≤ X y}) = {y | 0 < X y} := by
        ext y
        simp only [mem_iUnion,mem_ofPred_eq]
        refine ⟨fun ⟨n,h⟩ => (hu n).trans_le h,fun h => ?_⟩
        exact ((hu'.eventually (gt_mem_nhds h)).exists).imp fun n hn => hn.le
      rw [h₃]
      refine le_antisymm ?_ (measure_mono fun y hy =>
        show 0 ≤ X y from le_of_lt (show 0 < X y from hy))
      refine (measure_mono (t := {y | 0 < X y} ∪ {y | X y = 0}) fun y hy => ?_).trans
        ((measure_union_le _ _).trans (by rw [h₀,add_zero]))
      exact (lt_or_eq_of_le (show 0 ≤ X y from hy)).imp id Eq.symm
    rw [he]
    exact tendsto_measure_iUnion_atTop fun m n h y hy => (ha h).trans hy
  refine tendsto_order.mpr ⟨fun c hc => ?_,fun c hc => ?_⟩
  · obtain ⟨n,hn⟩ := (h₂.eventually (lt_mem_nhds hc)).exists
    have h₃ := ENNReal.Tendsto.sub (tendsto_const_nhds (x := P {y | u n ≤ X y})) (hb _ (hu n))
      (Or.inl (measure_ne_top _ _))
    rw [tsub_zero] at h₃
    filter_upwards [h₃.eventually (lt_mem_nhds hn)] with i hi
    refine hi.trans_le (tsub_le_iff_right.mpr ((measure_mono fun y hy => ?_).trans (measure_union_le _ _)))
    by_cases h₄ : D ⟨i,y⟩ ∈ Ioo (-u n) (u n)
    · exact Or.inl (show 0 ≤ X y+D ⟨i,y⟩ by linarith [h₄.1,show u n ≤ X y from hy])
    · exact Or.inr h₄
  · obtain ⟨n,hn⟩ := (h₁.eventually (gt_mem_nhds hc)).exists
    have h₃ := (tendsto_const_nhds (x := P {y | -u n ≤ X y})).add (hb _ (hu n))
    rw [add_zero] at h₃
    filter_upwards [h₃.eventually (gt_mem_nhds hn)] with i hi
    refine ((measure_mono fun y hy => ?_).trans (measure_union_le _ _)).trans_lt hi
    by_cases h₄ : D ⟨i,y⟩ ∈ Ioo (-u n) (u n)
    · exact Or.inl (show -u n ≤ X y by linarith [h₄.2,show 0 ≤ X y+D ⟨i,y⟩ from hy])
    · exact Or.inr h₄

/-- An atomless law on the line has a symmetric interval of every intermediate content. -/
theorem exists_exact_radius {Q : Measure ℝ} [IsProbabilityMeasure Q] (h₀ : ∀ x, Q {x} = 0) (c : ℝ)
    (hp : p ∈ Ioo (0:ℝ) 1) : ∃ r : ℝ, 0 < r ∧ Q (Icc (c-r) (c+r)) = ENNReal.ofReal p := by
  let g := fun x : ℝ => |x-c|
  have hg : Measurable g := by fun_prop
  have : IsProbabilityMeasure (Q.map g) := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr
    inferInstance
  have hz (a : ℝ) : Q.map g {a} = 0 := by
    rw [Measure.map_apply hg (measurableSet_singleton a)]
    refine measure_mono_null (t := {c+a} ∪ {c-a}) (fun x hx => ?_) (measure_union_null (h₀ _) (h₀ _))
    rcases abs_cases (x-c) with ⟨h,_⟩|⟨h,_⟩
    · exact Or.inl (show x = c+a by linarith [show |x-c| = a from hx])
    · exact Or.inr (show x = c-a by linarith [show |x-c| = a from hx])
  let r := inverseCDF (Q.map g) p
  have he : Q (Icc (c-r) (c+r)) = ENNReal.ofReal p := by
    have h := ofReal_cdf (Q.map g) r
    rw [cdf_inverseCDF_eq hp (hz _),Measure.map_apply hg measurableSet_Iic] at h
    rw [h]
    congr 1
    ext x
    change _ ↔ |x-c| ≤ r
    rw [abs_le,mem_Icc]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  refine ⟨r,lt_of_not_ge fun hr => ?_,he⟩
  have h₁ : Q (Icc (c-r) (c+r)) = 0 :=
    measure_mono_null (fun x hx => show x = c by linarith [hx.1,hx.2]) (h₀ c)
  rw [h₁] at he
  exact (ENNReal.ofReal_pos.mpr hp.1).ne he

end NonparametricBayes.CredibleInterval
