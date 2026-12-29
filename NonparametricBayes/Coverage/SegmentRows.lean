/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SieveUniform
public import NonparametricBayes.Coverage.SelectionFailure
public import NonparametricBayes.Coverage.SegmentRatio
public import NonparametricBayes.Coverage.SegmentLaws

/-! # The assumptions A0–A4 on a segment experiment
Rousseau and Szabó, arXiv:1609.05067v4, (7), (9), and A0–A4, PDF pp. 7–9. Every model is a unit segment, the truth is its left end, and an exceptional set carries the parameters that the sieves omit. The leakage and the small mass have the printed exponent with all three constants equal to one.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical Topology
namespace NonparametricBayes.SieveCoverage

attribute [local instance] isProbabilityMeasure_openUniform

/-- The sieve of label `i`, inside the tagged segment `i-1`. -/
def taggedSieve (E : Set Point) (i : ℕ) : Set Point :=
  {z | z.1 = i-1 ∧ z.2 ∈ ordinarySieve E z.1}

/-- A segment experiment in which every likelihood ratio is constant on truth data within the
sieves. -/
structure Segment {Y : Type*} [MeasurableSpace Y] (E : Set Point) (n : ℝ) (P : Measure Y)
    (w : Y → Point → ℝ≥0∞) (I : Finset ℕ) : Prop where
  size_gt : 1 < n
  size_large : 8*log 9 ≤ log n
  exceptional_measurable : MeasurableSet E
  first : ∀ x, ((0,x) : Point) ∉ E
  zero : ∀ j, ((j,0) : Point) ∉ E
  weight_measurable : Measurable (Function.uncurry w)
  weight_mean : ∀ z, (∫⁻ y, w y z ∂P) ≤ 1
  quiet : ∀ᵐ y ∂P, ∀ i ∈ I, ∀ x ∈ ordinarySieve E (i-1), w y (i-1,x) = signal n (i-1) x
  labels : ∀ i ∈ I, 0 < i ∧ (i:ℝ) ≤ n^8
  one_mem : 1 ∈ I
  leakage : ∀ i ∈ I, openUniform (ordinarySieve E (i-1))ᶜ ≤ ENNReal.ofReal (exp (-(5*log n)))

section Row
variable {Y : Type*} [MeasurableSpace Y] {E : Set Point} {n b : ℝ} {P : Measure Y}
    {w : Y → Point → ℝ≥0∞} {I : Finset ℕ} {i j : ℕ}

theorem tagged_apply (j : ℕ) {A : Set Point} (h : MeasurableSet A) :
    tagged j openUniform A = openUniform {x | (j,x) ∈ A} :=
  Measure.map_apply measurable_prodMk_left h

theorem measurableSet_taggedSieve (h : MeasurableSet E) (i : ℕ) : MeasurableSet (taggedSieve E i) :=
  (measurable_fst (measurableSet_singleton _)).inter
    ((measurable_snd measurableSet_Icc).inter h.compl)

theorem exists_mem_ordinarySieve {z : Point} (hz : z ∈ taggedSieve E i) (h : 0 < i) :
    ∃ x ∈ ordinarySieve E (i-1), z = (i-1,x) ∧ i-1+1 = i := by
  obtain ⟨j,x⟩ := z
  obtain ⟨rfl,hx⟩ : j = i-1 ∧ x ∈ ordinarySieve E j := hz
  exact ⟨x,hx,rfl,by omega⟩

theorem separation_symm (E : Set Point) (n b : ℝ) (y z : Point) :
    separation E n b y z = separation E n b z y := abs_sub_comm _ _

theorem Segment.log_ge (h : Segment E n P w I) : 1 ≤ log n := by
  have : 1/2 ≤ log 9 := by
    have h₁ := log_le_sub_one_of_pos (show (0:ℝ) < 9⁻¹ by norm_num)
    rw [log_inv] at h₁
    linarith
  linarith [h.size_large]

theorem Segment.baseRow_taggedSieve (h : Segment E n P w I) (b : ℝ) :
    BaseRow P (fun _ => w) (taggedSieve E) (separation E n b) where
  weight_measurable _ := h.weight_measurable
  weight_mean _ := h.weight_mean
  sieve_measurable := measurableSet_taggedSieve h.exceptional_measurable
  distance_measurable := separation_measurable h.exceptional_measurable n b
  triangle := separation_triangle E n b
  symm := separation_symm E n b

theorem logWeightBudget_constant {f : Y → ℝ≥0∞} {t u : ℝ}
    (hf : ∀ᵐ y ∂P, f y = ENNReal.ofReal (exp (-t)))
    (ht : t ≤ u) (v : ℝ≥0∞) : LogWeightBudget P f u v :=
  ⟨fun _ => t,t,measurable_const,ht,hf,by simp⟩

/-- Nine bins cover a shell by balls of a quarter of its radius. -/
theorem exists_quarter_bins {X : Type*} {r : ℝ} (hr : 0 < r) (g : X → ℝ) (A : Set X)
    (h : ∀ x ∈ A, g x ∈ Icc r (2*r)) :
    ∃ F : Finset X, F.card ≤ 9 ∧ StrictNet A (fun x y => |g x-g y|) (r/4) F := by
  let B := (Finset.range 9).filter fun j => ∃ x ∈ A, bin r (g x) = j
  have he (i : ↥B) : ∃ x ∈ A, bin r (g x) = i.val := (Finset.mem_filter.mp i.property).2
  choose f hf hb using he
  refine ⟨Finset.univ.image f,?_,?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ,Fintype.card_coe]
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range 9)
  intro x hx
  let i : ↥B := ⟨bin r (g x),Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (bin_spec hr (h x hx)).1,x,hx,rfl⟩⟩
  refine ⟨f i,Finset.mem_image_of_mem f (Finset.mem_univ _),?_⟩
  obtain ⟨_,h₁,h₂⟩ := bin_spec hr (h x hx)
  obtain ⟨_,h₃,h₄⟩ := bin_spec hr (h _ (hf i))
  rw [show bin r (g (f i)) = bin r (g x) from hb i] at h₃ h₄
  rw [le_div_iff₀ hr] at h₁ h₃
  rw [div_lt_iff₀ hr] at h₂ h₄
  rw [abs_lt]
  constructor <;> linarith

theorem sq_oracleScale_eq_log_div (hn : 1 < n) : (oracleScale n)^2 = log n/n :=
  sq_sqrt (div_nonneg (log_nonneg hn.le) (zero_le_one.trans hn.le))

theorem sq_oracleScale_eq_log (hn : 1 < n) : n*(oracleScale n)^2 = log n := by
  rw [sq_oracleScale_eq_log_div hn]
  field_simp

theorem le_first_volume (h : Segment E n P w I) :
    ENNReal.ofReal (exp (-log n)) ≤
      tagged 0 openUniform {z : Point | z.1 = 0 ∧ z.2 ∈ Icc 0 (offset n)} := by
  have hm : MeasurableSet {z : Point | z.1 = 0 ∧ z.2 ∈ Icc 0 (offset n)} :=
    (measurable_fst (measurableSet_singleton _)).inter (measurable_snd measurableSet_Icc)
  rw [tagged_apply 0 hm]
  refine (first_mass_le h.size_gt).trans_eq (measure_congr ?_)
  filter_upwards [show ∀ᵐ x ∂openUniform, x ∈ Ioo (0:ℝ) 1 from
    ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
  exact ⟨fun hy => ⟨rfl,hx.1.le,hy⟩,fun hy => hy.2.2⟩

/-- The rows of `ModelRow` for A1, A2, and A3 and the oracle rate, with unit constants and the
printed leakage exponent five. The test is against the part of the model law dominated by the truth,
and the small mass is at `γ = 2`. SegmentPrinted has the printed forms of both. -/
theorem Segment.modelRow_one_div [IsProbabilityMeasure P] (h : Segment E n P w I) (b : ℝ) :
    ModelRow (1/4) 1 1 0 (1/2) 1 1 9 5 n (log n/n) (oracleScale n) 1 P
      (fun i => tagged (i-1) openUniform) (fun _ => w) (taggedSieve E) I
      (fun k => segmentBias E n b (k-1)) (separation E n b) origin := by
  have hp := zero_lt_one.trans h.size_gt
  have hl := h.log_ge
  have hv : 0 < log n/n := div_pos (zero_lt_one.trans_le hl) hp
  have hb (k : ℕ) : segmentBias E n b (k-1) = 0 := segmentBias_eq_zero h.zero n b _
  have ho : origin ∉ E := h.first 0
  have hs := sq_oracleScale_eq_log h.size_gt
  refine
    { size_pos := hp
      penalty_pos := hv
      rate_pos := sqrt_pos.mpr hv
      rate := by rw [sq_oracleScale_eq_log_div h.size_gt,hb,Nat.cast_one,one_mul,zero_add]
      cross := (zero_crossing h.zero h.size_gt.le b 1 1 0).1
      labels_pos := fun i hi => (h.labels i hi).1
      oracle_mem := h.one_mem
      distance_nonneg := fun _ => abs_nonneg _
      bias_nonneg := fun i => (hb i).ge
      bias := fun i z _ => (hb i).trans_le (sq_nonneg _)
      oracle := ?_
      leakage := ?_
      local_test := ?_
      entropy := ?_
      small := ?_ }
  · refine ⟨{z : Point | z.1 = 0 ∧ z.2 ∈ Icc 0 (offset n)},
      (measurable_fst (measurableSet_singleton _)).inter (measurable_snd measurableSet_Icc),?_,?_⟩
    · rw [hs,one_mul]
      exact le_first_volume h
    rintro ⟨j,x⟩ ⟨rfl,hx⟩
    have hx' : x ∈ ordinarySieve E 0 := by
      refine ⟨⟨hx.1,hx.2.trans (inv_le_one_of_one_le₀ (one_le_sqrt.mpr h.size_gt.le))⟩,h.first x⟩
    refine logWeightBudget_constant (t := n*(1*x)^2) (h.quiet.mono fun y hy => ?_) ?_ _
    · simpa [signal,ordinary,stretch] using hy 1 h.one_mem x hx'
    have ht := first_log_le hp hl hx
    rw [ordinary_log_eq] at ht
    rw [hs]
    linarith
  · intro i hi
    rw [hs,tagged_apply _ (measurableSet_taggedSieve h.exceptional_measurable i).compl]
    refine (measure_mono (show (fun x => (i-1,x)) ⁻¹' (taggedSieve E i)ᶜ ⊆ (ordinarySieve E (i-1))ᶜ from
      fun x hx hy => hx ⟨rfl,hy⟩)).trans (h.leakage i hi)
  · intro i hi y hy
    obtain ⟨x,hx,rfl,_⟩ := exists_mem_ordinarySieve hy (h.labels i hi).1
    refine ⟨fun _ => 0,measurable_const,fun _ => zero_le_one,by simp,?_⟩
    rintro z ⟨hz,hd⟩
    obtain ⟨t,ht,rfl,_⟩ := exists_mem_ordinarySieve hz (h.labels i hi).1
    rw [separation_symm E n b _ origin] at hd ⊢
    simp only [tsub_zero,lintegral_const,one_mul,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    rw [lintegral_congr_ae (h.quiet.mono fun y hy => hy i hi t ht),lintegral_const,measure_univ,
      mul_one]
    refine (signal_le (b := b) ho h.size_gt.le hx ht (by linarith)).trans_eq ?_
    congr 3
    ring
  · intro i hi u hu _
    have hu₀ : 0 < u := (sqrt_pos.mpr hv).trans_le (by simpa [oracleScale] using hu)
    obtain ⟨F,hF,hN⟩ := exists_quarter_bins hu₀ (project E n b)
      {z | z ∈ taggedSieve E i ∧ u < separation E n b z origin ∧ separation E n b z origin ≤ 2*u} (by
        rintro z ⟨hz,h₁,h₂⟩
        obtain ⟨x,hx,rfl,_⟩ := exists_mem_ordinarySieve hz (h.labels i hi).1
        have hq := mul_nonneg (zero_le_one.trans (stretch_ge h.size_gt.le (i-1))) hx.1.1
        rw [separation_symm,separation_eq ho hx,abs_of_nonneg hq] at h₁ h₂
        rw [project_eq_stretch_mul hx]
        exact ⟨h₁.le,h₂⟩)
    refine ⟨F,fun x hx => ?_,?_⟩
    · obtain ⟨y,hy,hd⟩ := hN x hx
      exact ⟨y,hy,hd.trans_eq (by ring)⟩
    have hc := entropy_cost_le hp h.size_large (by simpa using hu)
    calc (F.card:ℝ) ≤ 9 := by exact_mod_cast hF
      _ = exp (log 9) := (exp_log (by norm_num)).symm
      _ ≤ _ := exp_le_exp.mpr (by linarith)
  · intro i hi hk
    obtain ⟨h₁,h₂⟩ := h.labels i hi
    have hj : i-1+1 = i := by omega
    have hm : MeasurableSet {z | z ∈ taggedSieve E i ∧
        separation E n b z origin ≤ 1*√(i*(log n/n))} :=
      (measurableSet_taggedSieve h.exceptional_measurable i).inter
        (separation_measurable h.exceptional_measurable n b origin measurableSet_Iic)
    rw [hs,tagged_apply _ hm]
    have ht := sieve_le (j := i-1) (γ := 2) ho h.size_gt.le (by rwa [hj]) zero_le_two
      (by rw [hj];linarith [show (9:ℝ)*(1:ℕ) = 9 by norm_num]) b
    refine (measure_mono ?_).trans (ht.trans_eq (by norm_num))
    rintro x ⟨hx,hd⟩
    refine ⟨hx.2,?_⟩
    rw [separation_symm,hj]
    simpa [mul_div_assoc] using hd

end Row

end NonparametricBayes.SieveCoverage
