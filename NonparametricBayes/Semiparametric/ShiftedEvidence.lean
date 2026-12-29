/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Consistency.OuterLimit
public import NonparametricBayes.Fractional.LogWeightEvidence
public import NonparametricBayes.Semiparametric.MatchedUpdate

/-! # Evidence ratios of two nearby priors
Giordano and Kekkonen, arXiv:1811.04058v4, Theorem 2, PDF p. 5 and supplement pp. 32–33. The two priors bound each other up to a factor near one and an error of small mass. The error must be negligible relative to a lower bound for the evidence. The observations, the parameters, and the likelihood ratios can change with the index.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.InverseProblem

/-- Each measure is at most `exp b` times the other plus its own mass on a set of mass `t`. -/
def Comparable {E : Type*} [MeasurableSpace E] (ρ ν : Measure E) (b : ℝ) (t : ℝ≥0∞) : Prop :=
  ∃ A₁ A₂ : Set E, MeasurableSet A₁ ∧ MeasurableSet A₂ ∧ ν A₁ ≤ t ∧ ρ A₂ ≤ t ∧
    ν ≤ ENNReal.ofReal (exp b) • ρ+ν.restrict A₁ ∧ ρ ≤ ENNReal.ofReal (exp b) • ν+ρ.restrict A₂

variable {Y E : Type*} [MeasurableSpace Y] [MeasurableSpace E] {P : Measure Y} {ρ ν : Measure E}
    [IsFiniteMeasure ρ] [IsFiniteMeasure ν] {w : Y → E → ℝ≥0∞} {b : ℝ} {t c κ : ℝ≥0∞}

/-- The average evidence of a set is at most its prior mass. -/
theorem evidence_mean_le [SFinite P] (hw : Measurable (Function.uncurry w))
    (h₁ : ∀ θ, ∫⁻ y, w y θ ∂P ≤ 1) (A : Set E) :
    ∫⁻ y, ∫⁻ θ in A, w y θ ∂ρ ∂P ≤ ρ A := by
  rw [lintegral_lintegral_swap hw.aemeasurable]
  exact (lintegral_mono h₁).trans (by simp)

/-- One row: outside the three exceptional events the two evidences differ by a small factor. -/
theorem evidence_row_le [SFinite P] (hw : Measurable (Function.uncurry w))
    (h₁ : ∀ θ, ∫⁻ y, w y θ ∂P ≤ 1) (h : Comparable ρ ν b t) (hκ : κ ≠ 0) (hκ' : κ ≠ ∞)
    (hc : c ≠ 0) (hc' : c ≠ ∞) :
    P {y | ¬((∫⁻ θ, w y θ ∂ν) / ∫⁻ θ, w y θ ∂ρ ≤ ENNReal.ofReal (exp b)+κ ∧
      1 ≤ ENNReal.ofReal (exp b)*((∫⁻ θ, w y θ ∂ν) / ∫⁻ θ, w y θ ∂ρ)+κ)} ≤
        P {y | ∫⁻ θ, w y θ ∂ρ ≤ c}+(t/(κ*c)+t/(κ*c)) := by
  obtain ⟨A₁,A₂,hA₁,hA₂,ht₁,ht₂,hc₁,hc₂⟩ := h
  have hz : Measurable fun y => ∫⁻ θ, w y θ ∂ρ := hw.lintegral_prod_right
  have hf : ∀ᵐ y ∂P, ∫⁻ θ, w y θ ∂ρ < ∞ := by
    refine ae_lt_top hz (ne_top_of_le_ne_top (measure_ne_top ρ univ) ?_)
    simpa using evidence_mean_le (ρ := ρ) hw h₁ univ
  have hk : κ*c ≠ 0 := mul_ne_zero hκ hc
  have hk' : κ*c ≠ ∞ := ENNReal.mul_ne_top hκ' hc'
  have hm (m : Measure E) [IsFiniteMeasure m] {A : Set E} (hA : m A ≤ t) :
      P {y | κ*c ≤ ∫⁻ θ in A, w y θ ∂m} ≤ t/(κ*c) :=
    (meas_ge_le_lintegral_div (hw.lintegral_prod_right (ν := m.restrict A)).aemeasurable hk hk').trans
      (ENNReal.div_le_div_right ((evidence_mean_le hw h₁ A).trans hA) _)
  refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans
    (add_le_add_right ((measure_union_le _ _).trans (add_le_add (hm ν ht₁) (hm ρ ht₂))) _))
  filter_upwards [hf] with y hy hn
  by_contra hh
  simp only [mem_union,mem_ofPred_eq,not_or,not_le] at hh
  obtain ⟨h₂,h₃,h₄⟩ := hh
  apply hn
  set Z := ∫⁻ θ, w y θ ∂ρ
  set Z' := ∫⁻ θ, w y θ ∂ν
  have hZ : Z ≠ 0 := (bot_le.trans_lt h₂).ne'
  have hsmall : κ*c ≤ κ*Z := mul_le_mul_right h₂.le κ
  have e₁ : Z' ≤ (ENNReal.ofReal (exp b)+κ)*Z := by
    refine (lintegral_mono' hc₁ le_rfl).trans ?_
    rw [lintegral_add_measure,lintegral_smul_measure,add_mul,smul_eq_mul]
    exact add_le_add le_rfl (h₃.le.trans hsmall)
  have e₂ : Z ≤ ENNReal.ofReal (exp b)*Z'+κ*Z := by
    refine (lintegral_mono' hc₂ le_rfl).trans ?_
    rw [lintegral_add_measure,lintegral_smul_measure,smul_eq_mul]
    exact add_le_add le_rfl (h₄.le.trans hsmall)
  refine ⟨ENNReal.div_le_of_le_mul e₁,?_⟩
  calc (1:ℝ≥0∞) = Z/Z := (ENNReal.div_self hZ hy.ne).symm
    _ ≤ (ENNReal.ofReal (exp b)*Z'+κ*Z)/Z := ENNReal.div_le_div_right e₂ Z
    _ = _ := by rw [ENNReal.add_div,mul_div_assoc,ENNReal.mul_div_cancel_right hZ hy.ne]

/-- The evidence ratio tends to one in probability. The reference level `c` can depend on `b`. -/
theorem tendsto_evidence_ratio {ι : Type*} {l : Filter ι} {Y E : ι → Type*}
    [∀ i, MeasurableSpace (Y i)]
    [∀ i, MeasurableSpace (E i)] {P : ∀ i, Measure (Y i)} [∀ i, SFinite (P i)]
    {ρ ν : ∀ i, Measure (E i)} [∀ i, IsFiniteMeasure (ρ i)] [∀ i, IsFiniteMeasure (ν i)]
    {w : ∀ i, Y i → E i → ℝ≥0∞} (hw : ∀ i, Measurable (Function.uncurry (w i)))
    (h₁ : ∀ i θ, ∫⁻ y, w i y θ ∂P i ≤ 1)
    (h : ∀ b : ℝ, 0 < b → ∃ c t : ι → ℝ≥0∞, (∀ᶠ i in l, c i ≠ 0 ∧ c i ≠ ∞) ∧
      (∀ᶠ i in l, Comparable (ρ i) (ν i) b (t i)) ∧
      Tendsto (fun i => P i {y | ∫⁻ θ, w i y θ ∂ρ i ≤ c i}) l (𝓝 0) ∧
      Tendsto (fun i => t i/c i) l (𝓝 0)) :
    Tendsto (fun q : Σ i, Y i => (∫⁻ θ, w q.1 q.2 θ ∂ν q.1)/∫⁻ θ, w q.1 q.2 θ ∂ρ q.1)
      (outerLimit l P) (𝓝 1) := by
  have key (b : ℝ) (hb : 0 < b) : ∀ᶠ q : Σ i, Y i in outerLimit l P,
      (∫⁻ θ, w q.1 q.2 θ ∂ν q.1)/(∫⁻ θ, w q.1 q.2 θ ∂ρ q.1) ≤ ENNReal.ofReal (exp b)+ENNReal.ofReal b ∧
      1 ≤ ENNReal.ofReal (exp b)*((∫⁻ θ, w q.1 q.2 θ ∂ν q.1)/∫⁻ θ, w q.1 q.2 θ ∂ρ q.1)+
        ENNReal.ofReal b := by
    obtain ⟨c,t,h₂,h₃,h₄,h₅⟩ := h b hb
    have hk : ENNReal.ofReal b ≠ 0 := (ENNReal.ofReal_pos.mpr hb).ne'
    have h₆ : Tendsto (fun i => t i/(ENNReal.ofReal b*c i)) l (𝓝 0) := by
      have h := ENNReal.Tendsto.const_mul (a := (ENNReal.ofReal b)⁻¹) h₅
        (Or.inr (ENNReal.inv_ne_top.mpr hk))
      rw [mul_zero] at h
      refine h.congr fun i => ?_
      rw [div_eq_mul_inv,div_eq_mul_inv,ENNReal.mul_inv (Or.inl hk) (Or.inl ENNReal.ofReal_ne_top)]
      ring
    have h₇ := h₄.add (h₆.add h₆)
    simp only [add_zero] at h₇
    change Tendsto _ _ _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₇
      (.of_forall fun _ => bot_le) ?_
    filter_upwards [h₂,h₃] with i hc hi
    exact evidence_row_le (hw i) (h₁ i) hi hk ENNReal.ofReal_ne_top hc.1 hc.2
  refine tendsto_order.mpr ⟨fun u hu => ?_,fun u hu => ?_⟩
  · have hu' : u ≠ ∞ := (hu.trans ENNReal.one_lt_top).ne
    have hl : Tendsto (fun b : ℝ => ENNReal.ofReal (exp b)*u+ENNReal.ofReal b) (𝓝[>] 0) (𝓝 u) := by
      have h₂ : Tendsto (fun b : ℝ => ENNReal.ofReal (exp b)) (𝓝[>] 0) (𝓝 1) := by
        have := (ENNReal.continuous_ofReal.comp continuous_exp).tendsto 0
        simp only [Function.comp,exp_zero,ENNReal.ofReal_one] at this
        exact this.mono_left nhdsWithin_le_nhds
      have h₃ : Tendsto (fun b : ℝ => ENNReal.ofReal b) (𝓝[>] 0) (𝓝 0) := by
        have := ENNReal.continuous_ofReal.tendsto 0
        rw [ENNReal.ofReal_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      simpa using (ENNReal.Tendsto.mul_const h₂ (Or.inr hu')).add h₃
    obtain ⟨b,h₂,hb⟩ := ((hl.eventually (gt_mem_nhds hu)).and self_mem_nhdsWithin).exists
    filter_upwards [key b hb] with q hq
    by_contra hn
    exact absurd (hq.2.trans (add_le_add_left (mul_le_mul_right (not_lt.mp hn) _) _)) (not_le.mpr h₂)
  · have hl : Tendsto (fun b : ℝ => ENNReal.ofReal (exp b)+ENNReal.ofReal b) (𝓝[>] 0) (𝓝 1) := by
      have h₂ : Continuous fun b : ℝ => ENNReal.ofReal (exp b)+ENNReal.ofReal b :=
        (ENNReal.continuous_ofReal.comp continuous_exp).add ENNReal.continuous_ofReal
      have h₃ := h₂.tendsto 0
      rw [exp_zero,ENNReal.ofReal_one,ENNReal.ofReal_zero,add_zero] at h₃
      exact h₃.mono_left nhdsWithin_le_nhds
    obtain ⟨b,h₂,hb⟩ := ((hl.eventually (gt_mem_nhds hu)).and self_mem_nhdsWithin).exists
    exact (key b hb).mono fun q hq => hq.1.trans_lt h₂

theorem eventually_outerLimit {I : Type*} {X : I → Type*} [∀ i, MeasurableSpace (X i)] {l : Filter I}
    {P : ∀ i, Measure (X i)} {p : (Σ i, X i) → Prop} (h : ∀ᶠ i in l, ∀ᵐ x ∂P i, p ⟨i,x⟩) :
    ∀ᶠ q in outerLimit l P, p q := by
  change Tendsto _ _ _
  exact tendsto_const_nhds.congr' (h.mono fun i hi => (ae_iff.mp hi).symm)

open FractionalPosterior

/-- An identity that holds for every parameter and almost every observation gives matched weights. -/
theorem almost_matched [SFinite P] {g : Y → E → ℝ≥0∞} {f : Y → E → ℝ} {r t a : ℝ}
    (hw : Measurable (Function.uncurry w)) (hg : Measurable (Function.uncurry g))
    (hf : Measurable (Function.uncurry f)) (ha : a = r)
    (h : ∀ x, ∀ᵐ y ∂P, w y x*expo t (f y x) = ENNReal.ofReal (exp r)*g y x) :
    ∀ᵐ y ∂P, matched ρ univ (w y) (g y) (f y) t a 0 := by
  have hm : MeasurableSet {q : Y × E | w q.1 q.2*expo t (f q.1 q.2) =
      ENNReal.ofReal (exp r)*g q.1 q.2} :=
    measurableSet_eq_fun (hw.mul ((expo_measurable t).comp hf)) (hg.const_mul _)
  have h₁ := (Measure.ae_ae_comm (μ := P) (ν := ρ) (p := fun y x => w y x*expo t (f y x) =
    ENNReal.ofReal (exp r)*g y x) hm).mpr (ae_of_all ρ h)
  filter_upwards [h₁] with y hy
  rw [matched,Measure.restrict_univ]
  refine hy.mono fun x hx => ⟨0,by simp,?_⟩
  rw [add_zero,ha]
  exact hx

/-- The conditional limit theorem for matched weights, in outer probability. -/
theorem tendsto_matched {ι : Type*} {l : Filter ι} {Y E : ι → Type*} [∀ i, MeasurableSpace (Y i)]
    [∀ i, MeasurableSpace (E i)] {P : ∀ i, Measure (Y i)} {ρ : ∀ i, Measure (E i)}
    [∀ i, IsProbabilityMeasure (ρ i)] {w : ∀ i, Y i → E i → ℝ≥0∞} {g : ℝ → ∀ i, Y i → E i → ℝ≥0∞}
    {f : ∀ i, Y i → E i → ℝ} {v : ℝ≥0} (hw : ∀ i y, Measurable (w i y)) (hf : ∀ i y, Measurable (f i y))
    (hn : ∀ᶠ i in l, ∀ᵐ y ∂P i, (∫⁻ x, w i y x ∂ρ i) ∈ Ioo (0:ℝ≥0∞) ∞)
    (hm : ∀ t, ∀ᶠ i in l, ∀ᵐ y ∂P i, matched (ρ i) univ (w i y) (g t i y) (f i y) t ((v:ℝ)*t^2/2) 0)
    (hr : ∀ t, Tendsto (fun q : Σ i, Y i => ratioMass (ρ q.1) univ (g t q.1 q.2) (w q.1 q.2))
      (outerLimit l P) (𝓝 1))
    (F : ∀ q : Σ i, Y i, Measure (E q.1)) [∀ q, IsProbabilityMeasure (F q)] :
    Tendsto (fun q : Σ i, Y i => law (weightedUpdate (ρ q.1) (w q.1 q.2) (F q)) (hf q.1 q.2))
      (outerLimit l P) (𝓝 (centered v)) := by
  refine tendsto_matched_update (X := fun q : Σ i, Y i => E q.1) (ρ := fun q => ρ q.1) (F := F)
    (w := fun q => w q.1 q.2) (f := fun q => f q.1 q.2) (S := fun _ => univ) (d := fun _ _ => 0)
    (g := fun t q => g t q.1 q.2) (fun q => hw q.1 q.2) (fun q => hf q.1 q.2)
    (fun _ => MeasurableSet.univ) (eventually_outerLimit hn)
    (tendsto_const_nhds.congr fun q => measure_univ.symm) (fun _ => tendsto_const_nhds)
    (fun t => ?_) hr
  have h : ∀ᶠ q : Σ i, Y i in outerLimit l P, matched (ρ q.1) univ (w q.1 q.2) (g t q.1 q.2)
      (f q.1 q.2) t ((v:ℝ)*t^2/2) 0 := eventually_outerLimit (hm t)
  exact h

/-- The conditional transforms for matched weights converge at every argument. -/
theorem tendsto_matched_transform {ι : Type*} {l : Filter ι} {Y E : ι → Type*}
    [∀ i, MeasurableSpace (Y i)]
    [∀ i, MeasurableSpace (E i)] {P : ∀ i, Measure (Y i)} {ρ : ∀ i, Measure (E i)}
    {w : ∀ i, Y i → E i → ℝ≥0∞} {g : ∀ i, Y i → E i → ℝ≥0∞}
    {f : ∀ i, Y i → E i → ℝ} {t c : ℝ} (hw : ∀ i y, Measurable (w i y)) (hf : ∀ i y, Measurable (f i y))
    (hn : ∀ᶠ i in l, ∀ᵐ y ∂P i, (∫⁻ x, w i y x ∂ρ i) ∈ Ioo (0:ℝ≥0∞) ∞)
    (hm : ∀ᶠ i in l, ∀ᵐ y ∂P i, matched (ρ i) univ (w i y) (g i y) (f i y) t c 0)
    (hr : Tendsto (fun q : Σ i, Y i => ratioMass (ρ q.1) univ (g q.1 q.2) (w q.1 q.2))
      (outerLimit l P) (𝓝 1))
    (F : ∀ q : Σ i, Y i, Measure (E q.1)) :
    Tendsto (fun q : Σ i, Y i => ∫⁻ x, expo t (f q.1 q.2 x) ∂weightedUpdate (ρ q.1) (w q.1 q.2) (F q))
      (outerLimit l P) (𝓝 (ENNReal.ofReal (exp c))) := by
  have h₀ := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (exp c)) hr
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_one] at h₀
  refine h₀.congr' (eventually_outerLimit (p := fun q : Σ i, Y i =>
    ENNReal.ofReal (exp c)*ratioMass (ρ q.1) univ (g q.1 q.2) (w q.1 q.2) =
      ∫⁻ x, expo t (f q.1 q.2 x) ∂weightedUpdate (ρ q.1) (w q.1 q.2) (F q)) ?_)
  filter_upwards [hn,hm] with i h₁ h₂
  filter_upwards [h₁,h₂] with y hy hz
  have h := moment_bounds (F := F ⟨i,y⟩) (hw i y) (hf i y) MeasurableSet.univ hy hz
  rw [sub_zero,add_zero,FractionalPosterior.moment,Measure.restrict_univ] at h
  exact le_antisymm h.1 h.2

end NonparametricBayes.InverseProblem
