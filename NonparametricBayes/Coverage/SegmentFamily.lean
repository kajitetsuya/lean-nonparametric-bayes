/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SegmentRows

/-! # The assumptions along a sequence of segment experiments
Rousseau and Szabó, arXiv:1609.05067v4, (7), (9), and A0–A4, PDF pp. 7–9. The truth class is the common left end of the segments. The good labels are eventually free of exceptional parameters, which gives A4 with constants that depend only on the band of good labels.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical Topology
namespace NonparametricBayes.SieveCoverage

attribute [local instance] isProbabilityMeasure_openUniform

variable {Y : Type} [MeasurableSpace Y]

/-- The dominated experiment on tagged segments, with exceptional set `E` and loss gap `b`. -/
def segmentExperiment (μ : Measure Y) (p : Y → Point → ℝ≥0∞) (hp : Measurable (Function.uncurry p))
    (hm : ∀ z, ∫⁻ y, p y z ∂μ = 1) (E : Set Point) (n b : ℝ) : Experiment.{0,0} where
  Param := Point
  Data := Y
  μ := μ
  p := p
  density := hp
  mass := hm
  ρ i := tagged (i-1) openUniform
  S := taggedSieve E
  d := separation E n b
  c _ := center n

/-- The reference ball of label `i` in A4, around the left end of its segment. -/
def referenceBall (n : ℝ) (i : ℕ) : Set Point :=
  {z | z.1 = i-1 ∧ z.2 ∈ Icc 0 1 ∧ |stretch n (i-1)*z.2| ≤ √(i/n)}

theorem measurableSet_referenceBall (n : ℝ) (i : ℕ) : MeasurableSet (referenceBall n i) :=
  (measurable_fst (measurableSet_singleton _)).inter ((measurable_snd measurableSet_Icc).inter
    ((continuous_abs.measurable.comp (measurable_snd.const_mul _)) measurableSet_Iic))

theorem measure_tagged_referenceBall_eq (n : ℝ) (i : ℕ) :
    tagged (i-1) openUniform (referenceBall n i) =
    openUniform {x | |stretch n (i-1)*x| ≤ √(i/n)} := by
  rw [tagged_apply _ (measurableSet_referenceBall n i)]
  refine measure_congr ?_
  filter_upwards [show ∀ᵐ x ∂openUniform, x ∈ Ioo (0:ℝ) 1 from
    ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
  exact ⟨fun h => h.2.2,fun h => ⟨rfl,⟨hx.1.le,hx.2.le⟩,h⟩⟩

theorem measure_tagged_referenceBall_ne_zero {n : ℝ} (hn : 1 ≤ n) {i : ℕ} (hi : 0 < i) :
    tagged (i-1) openUniform (referenceBall n i) ≠ 0 := by
  have hp := zero_lt_one.trans_le hn
  have hs := zero_lt_one.trans_le (stretch_ge hn (i-1))
  have hr : 0 < √((i:ℝ)/n) := sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr hi) hp)
  have ht : 0 < min 1 (√((i:ℝ)/n)/stretch n (i-1)) := lt_min zero_lt_one (div_pos hr hs)
  rw [measure_tagged_referenceBall_eq,← abs_start_eq _ _ hs]
  refine ((ENNReal.ofReal_pos.mpr ht).trans_le ?_).ne'
  rw [← measure_openUniform_Iic_eq (min_le_left _ _)]
  refine measure_mono fun x hx => ?_
  have := (le_div_iff₀' hs).mp ((mem_Iic.mp hx).trans (min_le_right _ _))
  exact this

section Row
variable {μ : Measure Y} {p : Y → Point → ℝ≥0∞} {hp : Measurable (Function.uncurry p)}
    {hm : ∀ z, ∫⁻ y, p y z ∂μ = 1} {E : Set Point} {b M : ℝ} {n : ℕ} {I : Finset ℕ}

/-- The row of the segment experiment at the common left end. The oracle label is one. -/
def segmentRow (μ : Measure Y) (p : Y → Point → ℝ≥0∞) (hp : Measurable (Function.uncurry p))
    (hm : ∀ z, ∫⁻ y, p y z ∂μ = 1) (E : Set Point) (n : ℕ) (b : ℝ) (I : Finset ℕ) :
    SieveRow.{0,0} :=
  (segmentExperiment μ p hp hm E n b).row n origin I (fun k => segmentBias E n b (k-1)) 1

theorem e_eq_oracleScale (h : ∀ j, ((j,0) : Point) ∉ E) :
    (segmentRow μ p hp hm E n b I).e = oracleScale n := by
  change √(segmentBias E n b (1-1)+(1:ℕ)*(log n/n)) = √(log n/n)
  rw [segmentBias_eq_zero h,Nat.cast_one,one_mul,zero_add]

theorem good_bound (h : ∀ j, ((j,0) : Point) ∉ E) (hn : 1 < (n:ℝ)) {i : ℕ}
    (hi : i ∈ goodLabels I (fun k => segmentBias E n b (k-1)) (log n/n) M 1) :
    i ∈ I ∧ 0 < i ∧ (i:ℝ) ≤ M^2 := by
  obtain ⟨h₁,h₂,h₃⟩ := Finset.mem_filter.mp hi
  refine ⟨h₁,h₂,le_of_mul_le_mul_right ?_ (div_pos (log_pos hn) (zero_lt_one.trans hn))⟩
  simpa [segmentBias_eq_zero h] using h₃

/-- A4 for the good labels, relative to the left ends of the segments. -/
theorem Segment.near
    (h : Segment E n (μ.withDensity fun y => p y origin) (truthRatio p origin) I)
    (hM : M^2 ≤ n) (hE : ∀ j : ℕ, (↑(j+1):ℝ) ≤ M^2 → ∀ x, ((j,x) : Point) ∉ E) (C : ℝ) :
    (segmentRow μ p hp hm E n b I).Near 1 0 (1+M^2)⁻¹ 2 1 C M
      (fun _ => truthRatio p origin) (referenceBall n) := by
  have hn := h.size_gt
  have good (i) (hi : i ∈ goodLabels I (fun k => segmentBias E n b (k-1)) (log n/n) M 1) :
      i ∈ I ∧ 0 < i ∧ (i:ℝ) ≤ M^2 := good_bound h.zero hn hi
  refine
    { relative_measurable := fun _ _ => h.weight_measurable
      relative := fun _ _ => Eventually.of_forall fun y =>
        ⟨1,⟨zero_lt_one,ENNReal.one_lt_top⟩,fun z => (one_mul _).symm⟩
      reference_measurable := measurableSet_referenceBall n
      reference_ne := fun i hi => measure_tagged_referenceBall_ne_zero hn.le (good i hi).2.1
      reference_budget := ?_
      ratio := ?_ }
  · rintro i hi ⟨j,x⟩ ⟨rfl,hx,hr⟩
    obtain ⟨h₁,h₂,h₃⟩ := good i hi
    have hj : i-1+1 = i := by omega
    have hs : x ∈ ordinarySieve E (i-1) := ⟨hx,hE _ (by rwa [hj]) x⟩
    refine logWeightBudget_constant (h.quiet.mono fun y hy => hy i h₁ x hs) ?_ _
    have ht := reference_log_le (zero_lt_one.trans hn) (Nat.cast_nonneg i) hr
    rwa [ordinary_log_eq,← one_mul (i:ℝ)] at ht
  · rintro i hi ⟨j,x⟩ hz _ δ hd
    obtain ⟨h₁,h₂,h₃⟩ := good i hi
    have hj : i-1+1 = i := by omega
    obtain ⟨t,ht,he,_⟩ := exists_mem_ordinarySieve hz h₂
    rw [he]
    change tagged (i-1) openUniform (inside (separation E n b) (i-1,t) (δ*√(i/n))
      (taggedSieve E i)) ≤ _ * tagged (i-1) openUniform (referenceBall n i)
    have hq : MeasurableSet (inside (separation E n b) (i-1,t) (δ*√(i/n)) (taggedSieve E i)) :=
      (separation_measurable h.exceptional_measurable n b _ measurableSet_Iic).inter
        (measurableSet_taggedSieve h.exceptional_measurable i)
    rw [measure_tagged_referenceBall_eq,tagged_apply _ hq]
    refine (measure_mono ?_).trans
        (absolute_ratio_le (zero_lt_one.trans_le (stretch_ge hn.le (i-1)))
      (by simpa [hj] using sqrt_le_stretch hn.le (i-1) (by rw [hj];exact h₃.trans hM)) h₃ hd
        (stretch n (i-1)*t))
    rintro y ⟨hy,hs⟩
    change separation E n b (i-1,y) (i-1,t) ≤ _ at hy
    rwa [separation,project_eq_stretch_mul hs.2,project_eq_stretch_mul ht] at hy

end Row

section Sequence
variable {μ : Measure Y} {p : ℕ → Y → Point → ℝ≥0∞} {hp : ∀ n, Measurable (Function.uncurry (p n))}
    {hm : ∀ n z, ∫⁻ y, p n y z ∂μ = 1} {E : ℕ → Set Point} {b : ℝ} {I : ℕ → Finset ℕ}

/-- The rows of the segment experiments along sample sizes. -/
def segmentRows (μ : Measure Y) (p : ℕ → Y → Point → ℝ≥0∞)
    (hp : ∀ n, Measurable (Function.uncurry (p n))) (hm : ∀ n z, ∫⁻ y, p n y z ∂μ = 1)
    (E : ℕ → Set Point) (b : ℝ) (I : ℕ → Finset ℕ) (n : ℕ) : SieveRow.{0,0} :=
  segmentRow μ (p n) (hp n) (hm n) (E n) n b (I n)

theorem eventually_segment_scale_eq
    (h : ∀ᶠ n : ℕ in atTop, Segment (E n) n (μ.withDensity fun y => p n y origin)
      (truthRatio (p n) origin) (I n)) :
    ∀ᶠ n in atTop, (segmentRows μ p hp hm E b I n).scale = log n := by
  filter_upwards [h] with n hn
  change (n:ℝ)*(segmentRow μ (p n) (hp n) (hm n) (E n) n b (I n)).e^2 = _
  rw [e_eq_oracleScale hn.zero,sq_oracleScale_eq_log hn.size_gt]

/-- The `Family` form of A0–A3 at the printed leakage exponent `c₂+c₃+c₄+2 = 5`, for a search of
degree `H`. -/
theorem segment_family {H : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, Segment (E n) n (μ.withDensity fun y => p n y origin)
      (truthRatio (p n) origin) (I n))
    (hI : ∀ᶠ n : ℕ in atTop, ((I n).card:ℝ) ≤ (n:ℝ)^H) :
    Family atTop (segmentRows μ p hp hm E b I) (1/4) 1 1 0 (1/2) 1 1 9 5 H where
  test_pos := by norm_num
  neighbor_pos := by norm_num
  penalty_pos := by norm_num
  exponent_pos := by norm_num
  large := h.mono fun _ h => h.log_ge
  scale := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).congr'
    ((eventually_segment_scale_eq h).mono fun _ h => h.symm)
  base := h.mono fun _ h => h.baseRow_taggedSieve b
  model := h.mono fun n h => by
    have : IsProbabilityMeasure (μ.withDensity fun y => p n y origin) :=
      (segmentExperiment μ (p n) (hp n) (hm n) (E n) n b).isProbabilityMeasure_law origin
    rw [show (segmentRows μ p hp hm E b I n).e = _ from e_eq_oracleScale h.zero]
    exact h.modelRow_one_div b
  labels := by
    filter_upwards [h,hI,eventually_segment_scale_eq (hp := hp) (hm := hm) (b := b) h] with n h₁ h₂
      h₃
    rw [h₃]
    refine h₂.trans_eq ?_
    rw [rpow_def_of_pos (zero_lt_one.trans h₁.size_gt),mul_comm]
  center ε _ := by
    refine ⟨1,zero_le_one,h.mono fun n h => ?_⟩
    rw [show (segmentRows μ p hp hm E b I n).e = _ from e_eq_oracleScale h.zero]
    have ht : separation (E n) n b origin (center n) ≤ 1*oracleScale n := by
      rw [separation_eq_offset h.first,one_mul]
      exact offset_le h.size_gt h.log_ge
    refine (measure_mono_null (t := ∅) (fun y hy => ?_) measure_empty).trans_le zero_le
    exact absurd ht (not_le.mpr hy)

/-- The polished tail (7) and its initial condition (9), for all choices of their constants. -/
theorem segment_polished
    (h : ∀ᶠ n : ℕ in atTop, Segment (E n) n (μ.withDensity fun y => p n y origin)
      (truthRatio (p n) origin) (I n))
    {τ : ℝ} {R k₀ J : ℕ} (hR : 1 < R) (hτ : τ ∈ Ioo (0:ℝ) 1) (hk : 0 < k₀) (hJ : k₀ ≤ J) :
    Polished atTop (segmentRows μ p hp hm E b I) τ R k₀ J where
  dilation := hR
  decay := hτ
  first_pos := hk
  first_le := hJ
  tail := h.mono fun _ h => (zero_crossing h.zero h.size_gt.le b R k₀ τ).2
  initial := h.mono fun _ h _ _ _ => ⟨k₀,⟨le_rfl,hJ⟩,
    ((segmentBias_eq_zero h.zero _ b _).trans (segmentBias_eq_zero h.zero _ b _).symm).le⟩

/-- A4 for every neighborhood, band, and error level. -/
theorem segment_regular
    (h : ∀ᶠ n : ℕ in atTop, Segment (E n) n (μ.withDensity fun y => p n y origin)
      (truthRatio (p n) origin) (I n))
    (hE : ∀ M : ℝ, ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, (↑(j+1):ℝ) ≤ M^2 → ∀ x, ((j,x) : Point) ∉ E n) :
    Regular atTop (segmentRows μ p hp hm E b I) := by
  intro C M ε _ _
  refine ⟨1,0,(1+M^2)⁻¹,2,1,0,le_rfl,by positivity,zero_lt_two,zero_lt_one,?_⟩
  filter_upwards [h,hE M,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (M^2))] with n h₁ h₂ h₃
  refine ⟨_,_,h₁.near h₃ h₂ C,?_⟩
  refine (measure_mono_null (t := {y | ¬∀ i ∈ I n, ∀ x ∈ ordinarySieve (E n) (i-1),
    truthRatio (p n) origin y (i-1,x) = signal n (i-1) x}) ?_ h₁.quiet).trans_le zero_le
  rintro y ⟨i,hi,z,hz,_,hs⟩ hy
  obtain ⟨hi₁,hi₂,_⟩ := good_bound h₁.zero h₁.size_gt hi
  obtain ⟨x,hx,rfl,_⟩ := exists_mem_ordinarySieve hz hi₂
  have ht : ENNReal.ofReal (exp (0*(i:ℝ))) < truthRatio (p n) origin y (i-1,x) := hs
  rw [zero_mul,exp_zero,ENNReal.ofReal_one,hy i hi₁ x hx] at ht
  exact ht.not_ge (ordinary_le (Nat.cast_nonneg n) _ _)

end Sequence

end NonparametricBayes.SieveCoverage
