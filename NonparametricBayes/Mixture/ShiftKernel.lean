/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic

/-! # Location families with a bounded support
Ascolani, Lijoi, Rebaudo, and Zanella, arXiv:2205.12924v1, (6), B1, and B2. The kernel is a density on a compact interval [a,b], and it is bounded away from zero there. The locations τ j of the groups are completely separated: the supports of the groups are disjoint, with a gap of at least η. A kernel with any other location θ may have mass on the supports of the groups. On the support of the group j this mass is at most max (1-m|θ-τ j|) 0. If the kernel touches two groups, then it has mass on a gap, so that the masses on all groups have a sum of at most 1-mη.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace NonparametricBayes.ShiftKernel

/-- A density on [a,b] that is bounded, bounded away from zero, and Lipschitz continuous on the interval. -/
structure Kernel (g : ℝ → ℝ) (a b m M H : ℝ) : Prop where
  lt : a < b
  measurable : Measurable g
  zero : ∀ x, x ∉ Icc a b → g x = 0
  pos : 0 < m
  lower : ∀ x ∈ Icc a b, m ≤ g x
  upper : ∀ x ∈ Icc a b, g x ≤ M
  lipschitz_nonneg : 0 ≤ H
  lipschitz : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |g x-g y| ≤ H*|x-y|
  total : ∫⁻ x, ENNReal.ofReal (g x) = 1

/-- The law of an observation from the cluster with the location θ. -/
def law (g : ℝ → ℝ) (θ : ℝ) : Measure ℝ := volume.withDensity fun x => ENNReal.ofReal (g (x-θ))

variable {g : ℝ → ℝ} {a b m M H : ℝ}

theorem Kernel.nonneg (h : Kernel g a b m M H) (x : ℝ) : 0 ≤ g x := by
  by_cases hx : x ∈ Icc a b
  · exact h.pos.le.trans (h.lower x hx)
  · exact (h.zero x hx).ge

theorem Kernel.le_upper (h : Kernel g a b m M H) (x : ℝ) : g x ≤ M := by
  by_cases hx : x ∈ Icc a b
  · exact h.upper x hx
  · rw [h.zero x hx]
    exact (h.nonneg a).trans (h.upper a ⟨le_rfl,h.lt.le⟩)

theorem Kernel.measurable_density (h : Kernel g a b m M H) (θ : ℝ) : Measurable fun x => ENNReal.ofReal (g (x-θ)) := (h.measurable.comp (measurable_id.sub_const θ)).ennreal_ofReal

theorem Kernel.isProbabilityMeasure_law (h : Kernel g a b m M H) (θ : ℝ) :
    IsProbabilityMeasure (law g θ) := by
  refine ⟨?_⟩
  rw [law,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact (lintegral_sub_right_eq_self (fun x => ENNReal.ofReal (g x)) θ).trans h.total

/-- The mass of a set and the mass of a disjoint part of the support. -/
theorem Kernel.mass_le (h : Kernel g a b m M H) {θ : ℝ} {A E : Set ℝ} (hE : MeasurableSet E) (hs : E ⊆ Icc (θ+a) (θ+b)) (hd : Disjoint A E) : (law g θ).real A+m*volume.real E ≤ 1 := by
  have := h.isProbabilityMeasure_law θ
  have hv : volume E ≠ ∞ := ((measure_mono hs).trans_lt measure_Icc_lt_top).ne
  have h₁ : ENNReal.ofReal m*volume E ≤ law g θ E := by
    rw [law,withDensity_apply _ hE,← setLIntegral_const]
    refine setLIntegral_mono (h.measurable_density θ) fun x hx => ENNReal.ofReal_le_ofReal (h.lower _ ?_)
    obtain ⟨h₂,h₃⟩ := hs hx
    exact ⟨by linarith,by linarith⟩
  have h₂ : m*volume.real E ≤ (law g θ).real E := by
    have := ENNReal.toReal_mono (measure_ne_top _ _) h₁
    rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal h.pos.le] at this
  calc (law g θ).real A+m*volume.real E ≤ (law g θ).real A+(law g θ).real E := by gcongr
    _ = (law g θ).real (A ∪ E) := (measureReal_union hd hE).symm
    _ ≤ 1 := measureReal_le_one

/-- The support of the group with the location τ. -/
def support (a b τ : ℝ) : Set ℝ := Icc (τ+a) (τ+b)

theorem measurableSet_support (a b τ : ℝ) : MeasurableSet (support a b τ) := measurableSet_Icc

/-- The mass of the kernel with the location θ on the support of the group with the location τ. -/
def overlap (g : ℝ → ℝ) (a b τ θ : ℝ) : ℝ := (law g θ).real (support a b τ)

theorem overlap_nonneg (τ θ : ℝ) : 0 ≤ overlap g a b τ θ := measureReal_nonneg

theorem Kernel.measurable_overlap (h : Kernel g a b m M H) (τ : ℝ) : Measurable (overlap g a b τ) := by
  have e (θ : ℝ) : overlap g a b τ θ = (∫⁻ x in support a b τ, ENNReal.ofReal (g (x-θ))).toReal := by
    rw [overlap,measureReal_def,law,withDensity_apply _ (measurableSet_support a b τ)]
  have m₁ : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (g (p.2-p.1)) := (h.measurable.comp (measurable_snd.sub measurable_fst)).ennreal_ofReal
  have m₂ : Measurable fun θ => ∫⁻ x in support a b τ, ENNReal.ofReal (g (x-θ)) := m₁.lintegral_prod_right'
  exact (funext e) ▸ m₂.ennreal_toReal

/-- A kernel that does not meet the support of a group. -/
theorem Kernel.overlap_zero (h : Kernel g a b m M H) {τ θ : ℝ} (hd : b-a < |θ-τ|) : overlap g a b τ θ = 0 := by
  rw [overlap,measureReal_def,law,withDensity_apply _ (measurableSet_support a b τ)]
  have : ∫⁻ x in support a b τ, ENNReal.ofReal (g (x-θ)) = ∫⁻ x in support a b τ, 0 := by
    refine setLIntegral_congr_fun (measurableSet_support a b τ) fun x hx => ?_
    have h₁ : x-θ ∉ Icc a b := fun h₂ => by
      obtain ⟨h₃,h₄⟩ := h₂
      obtain ⟨h₅,h₆⟩ := hx
      refine hd.not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)
    rw [h.zero _ h₁,ENNReal.ofReal_zero]
  rw [this,lintegral_zero,ENNReal.toReal_zero]

theorem Kernel.overlap_le (h : Kernel g a b m M H) (τ θ : ℝ) : overlap g a b τ θ ≤ max (1-m*|θ-τ|) 0 := by
  rcases lt_or_ge (b-a) |θ-τ| with h₁ | h₁
  · rw [h.overlap_zero h₁]
    exact le_max_right _ _
  · refine le_trans ?_ (le_max_left _ _)
    rcases le_total τ θ with h₂ | h₂
    · have e : |θ-τ| = θ-τ := abs_of_nonneg (sub_nonneg.mpr h₂)
      rw [e] at h₁ ⊢
      have := h.mass_le (θ := θ) (A := support a b τ) (E := Ioc (τ+b) (θ+b)) measurableSet_Ioc (fun x hx => ⟨by linarith [hx.1],hx.2⟩) (Set.disjoint_left.mpr fun x hx hx' => hx'.1.not_ge hx.2)
      rw [Real.volume_real_Ioc_of_le (by linarith)] at this
      change (law g θ).real (support a b τ) ≤ _
      linarith
    · have e : |θ-τ| = τ-θ := by rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h₂)]
      rw [e] at h₁ ⊢
      have := h.mass_le (θ := θ) (A := support a b τ) (E := Ico (θ+a) (τ+a)) measurableSet_Ico (fun x hx => ⟨hx.1,by linarith [hx.2]⟩) (Set.disjoint_left.mpr fun x hx hx' => hx'.2.not_ge hx.1)
      rw [Real.volume_real_Ico_of_le (by linarith)] at this
      change (law g θ).real (support a b τ) ≤ _
      linarith

/-- The moments of the overlap for a base measure with a bounded density. -/
theorem Kernel.lintegral_ofReal_overlap_le_two (h : Kernel g a b m M H) {Q : Measure ℝ} {U : ℝ}
    (hU : 0 ≤ U) (hQ : Q ≤ ENNReal.ofReal U • volume) (τ : ℝ) (k : ℕ) :
    ∫⁻ θ, ENNReal.ofReal (overlap g a b τ θ^(k+1)) ∂Q ≤ ENNReal.ofReal (2*U/m*((k : ℝ)+2)⁻¹) := by
  have hm := h.pos
  let f : ℝ → ℝ := fun u => max (1-m*|u|) 0^(k+1)
  have hf : Continuous f := by fun_prop
  have e₀ : ∀ u, u ∉ Icc (-m⁻¹) m⁻¹ → f u = 0 := fun u hu => by
    have : m⁻¹ < |u| := by
      by_contra h'
      exact hu (abs_le.mp (not_lt.mp h'))
    have : 1 < m*|u| := by
      have := mul_lt_mul_of_pos_left this hm
      rwa [mul_inv_cancel₀ hm.ne'] at this
    change max (1-m*|u|) 0^(k+1) = 0
    rw [max_eq_right (by linarith),zero_pow (Nat.succ_ne_zero k)]
  have half : ∫ u in (0 : ℝ)..m⁻¹, (1-m*u)^(k+1) = m⁻¹*((k : ℝ)+2)⁻¹ := by
    have := intervalIntegral.integral_comp_sub_mul (fun x : ℝ => x^(k+1)) hm.ne' 1 (a := 0) (b := m⁻¹)
    rw [this,mul_zero,sub_zero,mul_inv_cancel₀ hm.ne',sub_self,integral_pow]
    simp only [smul_eq_mul]
    push_cast
    rw [one_pow,zero_pow (by lia)]
    ring
  have hi : (0 : ℝ) ≤ m⁻¹ := (inv_pos.mpr hm).le
  have r₁ : ∫ u in (0 : ℝ)..m⁻¹, f u = m⁻¹*((k : ℝ)+2)⁻¹ := by
    rw [← half]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hi] at hu
    have : m*u ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hu.2 hm.le
      rwa [mul_inv_cancel₀ hm.ne'] at this
    change max (1-m*|u|) 0^(k+1) = _
    rw [abs_of_nonneg hu.1,max_eq_left (by linarith)]
  have r₂ : ∫ u in (-m⁻¹)..0, f u = m⁻¹*((k : ℝ)+2)⁻¹ := by
    rw [← r₁]
    have := intervalIntegral.integral_comp_neg (a := 0) (b := m⁻¹) f
    rw [neg_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [f,abs_neg]
  have r₃ : ∫⁻ u, ENNReal.ofReal (f u) = ENNReal.ofReal (2*(m⁻¹*((k : ℝ)+2)⁻¹)) := by
    have e : ∫⁻ u, ENNReal.ofReal (f u) = ∫⁻ u in Icc (-m⁻¹) m⁻¹, ENNReal.ofReal (f u) := by
      rw [← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun u => ?_
      by_cases hu : u ∈ Icc (-m⁻¹) m⁻¹
      · rw [indicator_of_mem hu]
      · rw [indicator_of_notMem hu,e₀ u hu,ENNReal.ofReal_zero]
    rw [e,← ofReal_integral_eq_lintegral_ofReal (hf.continuousOn.integrableOn_compact isCompact_Icc) (Filter.Eventually.of_forall fun u => pow_nonneg (le_max_right _ _) _),integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith),← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ 0) (hf.intervalIntegrable 0 _),r₁,r₂]
    congr 1
    ring
  calc ∫⁻ θ, ENNReal.ofReal (overlap g a b τ θ^(k+1)) ∂Q ≤ ∫⁻ θ, ENNReal.ofReal (f (θ-τ)) ∂Q := lintegral_mono fun θ => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (overlap_nonneg _ _) (h.overlap_le τ θ) _)
    _ ≤ ∫⁻ θ, ENNReal.ofReal (f (θ-τ)) ∂(ENNReal.ofReal U • volume) := lintegral_mono' hQ le_rfl
    _ = ENNReal.ofReal U*∫⁻ u, ENNReal.ofReal (f u) := by rw [lintegral_smul_measure,smul_eq_mul,lintegral_sub_right_eq_self (fun u => ENNReal.ofReal (f u)) τ]
    _ = _ := by
        rw [r₃,← ENNReal.ofReal_mul hU]
        congr 1
        ring

section separated
variable {κ : Type*} [Fintype κ] {τ : κ → ℝ} {η : ℝ}

/-- The locations are completely separated, with gaps of at least η between the supports. -/
def Separated (a b η : ℝ) (τ : κ → ℝ) : Prop := ∀ i j, i ≠ j → b-a+η ≤ |τ i-τ j|

omit [Fintype κ] in
theorem Separated.pairwise_onFun_disjoint (h : Separated a b η τ) (hη : 0 < η) :
    Pairwise (Function.onFun Disjoint fun j => support a b (τ j)) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun x hx hx' => ?_
  have h₁ := h i j hij
  have h₂ : |τ i-τ j| ≤ b-a := abs_le.mpr ⟨by linarith [hx.1,hx'.2,hx.2,hx'.1],by linarith [hx.1,hx'.2]⟩
  linarith

/-- A kernel meets at most one group, or the sum of its masses on the groups is bounded away from one. -/
theorem Kernel.dichotomy [Nonempty κ] (h : Kernel g a b m M H) (hη : 0 < η) (hs : Separated a b η τ) (θ : ℝ) :
    (∃ j, ∀ i, i ≠ j → overlap g a b (τ i) θ = 0) ∨ ∑ j, overlap g a b (τ j) θ ≤ max (1-m*η) 0 := by
  classical
  by_cases h₀ : ∃ i j, τ i < τ j ∧ overlap g a b (τ i) θ ≠ 0 ∧ overlap g a b (τ j) θ ≠ 0
  · right
    refine le_trans ?_ (le_max_left _ _)
    obtain ⟨i,j,hij,hi,hj⟩ := h₀
    have k₁ : |θ-τ i| ≤ b-a := not_lt.mp fun h' => hi (h.overlap_zero h')
    have k₂ : |θ-τ j| ≤ b-a := not_lt.mp fun h' => hj (h.overlap_zero h')
    have k₃ := hs i j fun e => hij.ne (congrArg τ e)
    rw [abs_sub_comm,abs_of_pos (sub_pos.mpr hij)] at k₃
    have k₄ := (abs_le.mp k₁).2
    have k₅ := (abs_le.mp k₂).1
    have hd : Disjoint (⋃ l, support a b (τ l)) (Ioo (τ i+b) (τ i+b+η)) := by
      refine Set.disjoint_left.mpr fun x hx hx' => ?_
      obtain ⟨l,h₁,h₂⟩ := mem_iUnion.mp hx
      by_cases hl : l = i
      · subst hl
        exact hx'.1.not_ge h₂
      · have h₃ := hs l i hl
        rcases le_total (τ i) (τ l) with h₄ | h₄
        · rw [abs_of_nonneg (sub_nonneg.mpr h₄)] at h₃
          linarith [hx'.2]
        · linarith [hx'.1]
    have := h.isProbabilityMeasure_law θ
    have k₆ := h.mass_le (θ := θ) measurableSet_Ioo (fun x hx => ⟨by linarith [hx.1],by linarith [hx.2]⟩) hd
    rw [measureReal_iUnion_fintype (hs.pairwise_onFun_disjoint hη) (fun _ => measurableSet_Icc)
        (fun _ => measure_ne_top _ _),Real.volume_real_Ioo_of_le (by linarith)] at k₆
    change ∑ j, (law g θ).real (support a b (τ j)) ≤ _
    linarith
  · left
    by_cases h₁ : ∃ j, overlap g a b (τ j) θ ≠ 0
    · obtain ⟨j,hj⟩ := h₁
      refine ⟨j,fun i hij => ?_⟩
      by_contra hi
      have : τ i ≠ τ j := fun e => by
        have := hs i j hij
        rw [e,sub_self,abs_zero] at this
        linarith [h.lt]
      rcases this.lt_or_gt with h₂ | h₂
      · exact h₀ ⟨i,j,h₂,hi,hj⟩
      · exact h₀ ⟨j,i,h₂,hj,hi⟩
    · exact ⟨Classical.arbitrary κ,fun i _ => not_not.mp fun hi => h₁ ⟨i,hi⟩⟩

end separated

/-- The likelihood ratio of the location θ and the true location τ. -/
def shiftRatio (g : ℝ → ℝ) (τ x θ : ℝ) : ℝ≥0∞ := ENNReal.ofReal (g (x-θ))/ENNReal.ofReal (g (x-τ))

theorem Kernel.measurable_ratio (h : Kernel g a b m M H) (τ : ℝ) : Measurable (Function.uncurry (shiftRatio g τ)) := by
  have m₁ : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (g (p.1-p.2)) := (h.measurable.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
  have m₂ : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (g (p.1-τ)) := (h.measurable.comp (measurable_fst.sub_const τ)).ennreal_ofReal
  exact m₁.div m₂

/-- The mean of the likelihood ratio is the overlap. -/
theorem Kernel.lintegral_ratio (h : Kernel g a b m M H) (τ θ : ℝ) : ∫⁻ x, shiftRatio g τ x θ ∂law g τ = ENNReal.ofReal (overlap g a b τ θ) := by
  have := h.isProbabilityMeasure_law θ
  have mr : Measurable fun x => shiftRatio g τ x θ := (h.measurable_density θ).div (h.measurable_density τ)
  rw [overlap,ofReal_measureReal,law,lintegral_withDensity_eq_lintegral_mul _ (h.measurable_density τ) mr,law,withDensity_apply _ (measurableSet_support a b τ),← lintegral_indicator (measurableSet_support a b τ)]
  refine lintegral_congr fun x => ?_
  rw [Pi.mul_apply]
  by_cases hx : x ∈ support a b τ
  · have h₁ : 0 < g (x-τ) := h.pos.trans_le (h.lower _ ⟨by linarith [hx.1],by linarith [hx.2]⟩)
    rw [indicator_of_mem hx]
    exact ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr h₁).ne' ENNReal.ofReal_ne_top
  · have h₁ : g (x-τ) = 0 := h.zero _ fun h₂ => hx ⟨by linarith [h₂.1],by linarith [h₂.2]⟩
    rw [indicator_of_notMem hx,h₁,ENNReal.ofReal_zero,zero_mul]

end NonparametricBayes.ShiftKernel
end
