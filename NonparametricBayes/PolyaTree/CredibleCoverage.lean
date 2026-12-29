/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.QuantileMap

/-! # Coverage of credible sets from uniform distances
Castillo and Mismer, arXiv:1911.12106v2, (30), p. 13 of the PDF. A posterior quantile covers at the nominal level when the posterior and the sampling distribution functions of one statistic are both uniformly close to one continuous distribution function. The bounds are not asymptotic.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes

/-- The probability below a continuous quantile level is close to the level. -/
theorem level_le {G H : Measure ℝ} [IsProbabilityMeasure G] [IsProbabilityMeasure H]
    (hG : Continuous (cdf G)) {e : ℝ}
    (hH : ∀ r, |cdf H r-cdf G r| ≤ e) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    |H.real {r | cdf G r ≤ p}-p| ≤ e ∧ |H.real {r | cdf G r < p}-p| ≤ e := by
  have he : 0 ≤ e := (abs_nonneg _).trans (hH 0)
  have hm : Measurable (cdf G) := hG.measurable
  have h₁ {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) : ∃ r, cdf G r = q := by
    obtain ⟨a,ha⟩ := ((tendsto_cdf_atBot G).eventually (gt_mem_nhds hq.1)).exists
    obtain ⟨b,hb⟩ := ((tendsto_cdf_atTop G).eventually (lt_mem_nhds hq.2)).exists
    exact mem_range_of_exists_le_of_exists_ge hG ⟨a,ha.le⟩ ⟨b,hb.le⟩
  have lo : p-e ≤ H.real {r | cdf G r < p} := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    by_cases hd : 0 < p-δ
    · obtain ⟨r,hr⟩ := h₁ (q := p-δ) ⟨hd,by linarith [hp.2]⟩
      have h₂ := abs_le.mp (hH r)
      have h₃ : cdf H r ≤ H.real {r | cdf G r < p} := by
        rw [cdf_eq_real]
        refine measureReal_mono fun x hx => ?_
        exact (monotone_cdf G hx).trans_lt (by rw [hr]; linarith)
      linarith
    · linarith [measureReal_nonneg (μ := H) (s := {r | cdf G r < p})]
  have hi : H.real {r | cdf G r ≤ p} ≤ p+e := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    by_cases hd : p+δ < 1
    · obtain ⟨r,hr⟩ := h₁ (q := p+δ) ⟨by linarith [hp.1],hd⟩
      have h₂ := abs_le.mp (hH r)
      have h₃ : H.real {r | cdf G r ≤ p} ≤ cdf H r := by
        rw [cdf_eq_real]
        refine measureReal_mono fun x hx => ?_
        by_contra hx'
        have h₄ := monotone_cdf G (not_le.mp hx').le
        have h₅ : cdf G x ≤ p := hx
        linarith
      linarith
    · linarith [measureReal_le_one (μ := H) (s := {r | cdf G r ≤ p})]
  have hs : H.real {r | cdf G r < p} ≤ H.real {r | cdf G r ≤ p} := measureReal_mono fun x hx =>
    (show cdf G x < p from hx).le
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- A quantile of a law close to `G` has almost the nominal level under `G`. -/
theorem abs_cdf_inverseCDF_le {G Q : Measure ℝ} [IsProbabilityMeasure G] (hG : Continuous (cdf G))
    {e : ℝ}
    (hQ : ∀ r, |cdf Q r-cdf G r| ≤ e) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) : |cdf G (inverseCDF Q p)-p| ≤ e := by
  have h₁ := (inverseCDF_le_iff_le_cdf Q hp _).mp le_rfl
  have h₂ : cdf G (inverseCDF Q p) ≤ p+e := by
    refine le_of_tendsto (hG.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (inverseCDF Q p)))) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have h₃ : cdf Q r < p :=
        not_le.mp fun h => (not_le.mpr hr) ((inverseCDF_le_iff_le_cdf Q hp r).mpr h)
    linarith [abs_le.mp (hQ r)]
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (hQ (inverseCDF Q p))]

/-- The mass of a law up to its quantile at level `p` is close to `p` when its distribution function is close to a continuous one. This gives the content of a credible ball. -/
theorem abs_cdf_inverseCDF_le_two_mul {G Q : Measure ℝ} [IsProbabilityMeasure G]
    (hG : Continuous (cdf G)) {e : ℝ}
    (hQ : ∀ r, |cdf Q r-cdf G r| ≤ e) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) : |cdf Q (inverseCDF Q p)-p| ≤ 2*e := by
  have h₁ := abs_le.mp (abs_cdf_inverseCDF_le hG hQ hp)
  have h₂ := abs_le.mp (hQ (inverseCDF Q p))
  rw [abs_le]
  constructor <;> linarith

/-- Coverage at a random quantile. The posterior laws need to be close to `G` only outside a set of small outer probability. The coverage event need not be measurable, and its probability is then an outer probability. -/
theorem quantile_coverage {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {G : Measure ℝ}
    [IsProbabilityMeasure G] (hG : Continuous (cdf G)) {T : Ω → ℝ} (hT : Measurable T) {Q : Ω → Measure ℝ} {e d : ℝ}
    (hd : P.real {ω | ¬∀ r, |cdf (Q ω) r-cdf G r| ≤ e} ≤ d) (hH : ∀ r, |P.real {ω | T ω ≤ r}-cdf G r| ≤ e)
    {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) : |P.real {ω | T ω ≤ inverseCDF (Q ω) p}-p| ≤ 2*e+d := by
  let H := P.map T
  have hH₀ : IsProbabilityMeasure H := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  have hH₁ (r : ℝ) : |cdf H r-cdf G r| ≤ e := by
    rw [cdf_eq_real,map_measureReal_apply hT measurableSet_Iic]
    exact hH r
  have hm : Measurable (cdf G) := hG.measurable
  have he : 0 ≤ e := (abs_nonneg _).trans (hH 0)
  have hd₀ : 0 ≤ d := measureReal_nonneg.trans hd
  let B := {ω | ¬∀ r, |cdf (Q ω) r-cdf G r| ≤ e}
  let A := {ω | T ω ≤ inverseCDF (Q ω) p}
  have h₁ : P.real A ≤ p+(2*e+d) := by
    by_cases hq : p+e < 1
    · have h₂ : A ⊆ T ⁻¹' {r | cdf G r ≤ p+e} ∪ B := by
        intro ω hω
        by_cases hb : ω ∈ B
        · exact Or.inr hb
        · have h₃ := abs_le.mp (abs_cdf_inverseCDF_le hG (not_not.mp hb) hp)
          exact Or.inl ((monotone_cdf G hω).trans (by linarith))
      have h₃ := (measureReal_mono h₂).trans (measureReal_union_le (μ := P) _ _)
      rw [← map_measureReal_apply hT (measurableSet_le hm measurable_const)] at h₃
      linarith [abs_le.mp (level_le hG hH₁ (p := p+e) ⟨by linarith [hp.1],hq⟩).1]
    · linarith [measureReal_le_one (μ := P) (s := A)]
  have h₂ : p ≤ P.real A+(2*e+d) := by
    by_cases hq : 0 < p-e
    · have h₂ : T ⁻¹' {r | cdf G r < p-e} ⊆ A ∪ B := by
        intro ω hω
        by_cases hb : ω ∈ B
        · exact Or.inr hb
        · have h₃ := abs_le.mp (abs_cdf_inverseCDF_le hG (not_not.mp hb) hp)
          refine Or.inl ?_
          change T ω ≤ inverseCDF (Q ω) p
          by_contra h'
          have h := not_le.mp h'
          have h₄ := monotone_cdf G h.le
          have h₅ : cdf G (T ω) < p-e := hω
          linarith
      have h₃ := (measureReal_mono h₂).trans (measureReal_union_le (μ := P) _ _)
      rw [← map_measureReal_apply hT (measurableSet_lt hm measurable_const)] at h₃
      linarith [abs_le.mp (level_le hG hH₁ (p := p-e) ⟨hq,by linarith [hp.2]⟩).2]
    · linarith [measureReal_nonneg (μ := P) (s := A)]
  rw [abs_le]
  constructor <;> linarith

end NonparametricBayes
