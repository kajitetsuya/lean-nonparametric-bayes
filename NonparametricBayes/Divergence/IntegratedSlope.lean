/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Divergence.EndpointKernel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas

/-! # Integrating right derivatives of convex families
GV (2017), Lemma B.5, pp. 520–521. Fatou's lemma and the tangent
bound determine the limit even when the derivative is not integrable.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace NonparametricBayes

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {F : X → ℝ → ℝ} {d : X → ℝ}

theorem tendsto_lintegral_ofReal_chordGap
    (hm : ∀ t, Measurable fun x => F x t)
    (hc : ∀ x, ConvexOn ℝ univ (F x)) (hd : ∀ x, HasDerivAt (F x) (d x) 0) :
    Tendsto (fun t => ∫⁻ x, ENNReal.ofReal (chordGap (F x) t) ∂μ) (𝓝[>] 0)
      (𝓝 (∫⁻ x, ENNReal.ofReal (F x 1 - F x 0 - d x) ∂μ)) := by
  let G := fun t x => ENNReal.ofReal (chordGap (F x) t)
  have hg (t : ℝ) : Measurable (G t) := by
    simp only [G,chordGap,slope_def_field]
    exact ((hm 1 |>.sub (hm 0)).sub (((hm t).sub (hm 0)).div_const _)).ennreal_ofReal
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · refine le_trans (le_of_eq (lintegral_congr ?_)) (lintegral_liminf_le hg)
    intro x
    exact (ENNReal.tendsto_ofReal (chordGap_tendsto (hd x))).liminf_eq.symm
  · refine limsup_le_of_le (h := ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact lintegral_mono fun x =>
      ENNReal.ofReal_le_ofReal (chordGap_le (hc x) (hd x) ht)

theorem chordGap_integral
    (hi : ∀ t ∈ Icc (0:ℝ) 1, Integrable (fun x => F x t) μ)
    (hc : ∀ x, ConvexOn ℝ univ (F x)) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    ((∫⁻ x, ENNReal.ofReal (chordGap (F x) t) ∂μ) : EReal) =
      ↑(chordGap (fun s => ∫ x, F x s ∂μ) t) := by
  have h0 := hi 0 (left_mem_Icc.mpr zero_le_one)
  have h1 := hi 1 (right_mem_Icc.mpr zero_le_one)
  have ht' := hi t ⟨ht.1.le,ht.2⟩
  have hg : Integrable (fun x => chordGap (F x) t) μ := by
    simp only [chordGap,slope_def_field]
    exact (h1.sub h0).sub ((ht'.sub h0).div_const _)
  have hn : ∀ᵐ x ∂μ, 0 ≤ chordGap (F x) t :=
    Eventually.of_forall fun x => chordGap_nonneg (hc x) ht
  rw [← ofReal_integral_eq_lintegral_ofReal hg hn,EReal.coe_ennreal_ofReal,
    max_eq_left (integral_nonneg_of_ae hn)]
  simp only [chordGap,slope_def_field]
  have ha : Integrable (fun x => F x 1 - F x 0) μ := h1.sub h0
  have hb : Integrable (fun x => (F x t - F x 0)/(t-0)) μ := (ht'.sub h0).div_const _
  rw [integral_sub ha hb,integral_sub h1 h0,
    integral_div, integral_sub ht' h0]

/-- Subtract a nonnegative integral from a finite chord. This amounts to
integrating the derivative with the value negative infinity allowed. -/
theorem tendsto_slope_integral
    (hm : ∀ t, Measurable fun x => F x t)
    (hi : ∀ t ∈ Icc (0:ℝ) 1, Integrable (fun x => F x t) μ)
    (hc : ∀ x, ConvexOn ℝ univ (F x)) (hd : ∀ x, HasDerivAt (F x) (d x) 0) :
    Tendsto (fun t => (↑(slope (fun s => ∫ x, F x s ∂μ) 0 t) : EReal))
      (𝓝[>] 0) (𝓝 ((↑((∫ x, F x 1 ∂μ) - ∫ x, F x 0 ∂μ) : EReal) -
        ↑(∫⁻ x, ENNReal.ofReal (F x 1 - F x 0 - d x) ∂μ))) := by
  let c := (∫ x, F x 1 ∂μ) - ∫ x, F x 0 ∂μ
  let a := ∫⁻ x, ENNReal.ofReal (F x 1 - F x 0 - d x) ∂μ
  have h := EReal.tendsto_coe_ennreal.mpr (tendsto_lintegral_ofReal_chordGap (μ := μ) hm hc hd)
  have he := EReal.continuousAt_add (p := ((c:EReal),-(a:EReal)))
    (Or.inl (EReal.coe_ne_top _)) (Or.inl (EReal.coe_ne_bot _))
  have hh := he.tendsto.comp (tendsto_const_nhds.prodMk_nhds h.neg)
  refine hh.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  simp only [Function.comp_apply,chordGap_integral hi hc ht]
  rw [← sub_eq_add_neg,← EReal.coe_sub]
  simp [chordGap,c]

end NonparametricBayes
