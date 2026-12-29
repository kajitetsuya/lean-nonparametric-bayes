/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Divergence.IntegratedSlope
public import NonparametricBayes.Divergence.TransformShape

/-! # Extended endpoint derivatives
GV (2017), Lemma B.5, pp. 520–521. The logarithm is restricted to the
overlap. The endpoint values are the continuous extensions from the interior.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace NonparametricBayes

variable {X : Type*} [MeasurableSpace X] {P Q R : Measure X}

/-- Signed relative entropy of the first density restricted to the
positive set of the second. There is no total-mass correction here. -/
def overlapEntropy (P Q R : Measure X) : EReal :=
  let g := fun x => endpointKernel (Q.rnDeriv R x).toReal (P.rnDeriv R x).toReal
  if Integrable g R then ↑(∫ x, -g x ∂R) else ⊤

theorem measurable_endpointKernel (P Q R : Measure X) :
    Measurable fun x => endpointKernel (P.rnDeriv R x).toReal (Q.rnDeriv R x).toReal := by
  unfold endpointKernel
  exact Measurable.ite ((measurableSet_lt measurable_const
    (Measure.measurable_rnDeriv P R).ennreal_toReal).inter
    (measurableSet_lt measurable_const (Measure.measurable_rnDeriv Q R).ennreal_toReal))
      (by fun_prop) measurable_const

theorem extended_integral_sub {μ : Measure X} {c d : X → ℝ} (hi : Integrable c μ)
    (hm : Measurable d) (hle : ∀ x, d x ≤ c x) :
    (↑(∫ x, c x ∂μ) : EReal) - ↑(∫⁻ x, ENNReal.ofReal (c x - d x) ∂μ) =
      -(if Integrable d μ then ↑(∫ x, -d x ∂μ) else ⊤ : EReal) := by
  have hn : ∀ᵐ x ∂μ, 0 ≤ c x - d x := Eventually.of_forall fun x => sub_nonneg.mpr (hle x)
  by_cases hd : Integrable d μ
  · rw [ite_eq_left hd, ← ofReal_integral_eq_lintegral_ofReal (f := fun x => c x - d x) (hi.sub hd) hn,
      EReal.coe_ennreal_ofReal,max_eq_left (integral_nonneg_of_ae hn),
      ← EReal.coe_sub,integral_sub hi hd,sub_sub_cancel,integral_neg,EReal.coe_neg,neg_neg]
  have htop : ∫⁻ x, ENNReal.ofReal (c x - d x) ∂μ = ∞ := by
    by_contra hu
    have h := (lintegral_ofReal_ne_top_iff_integrable (f := fun x => c x - d x)
      (hi.aestronglyMeasurable.sub hm.aestronglyMeasurable) hn).mp hu
    exact hd (by simpa only [Pi.sub_def,sub_sub_cancel] using hi.sub h)
  simp [htop,hd]

variable [IsFiniteMeasure P] [IsFiniteMeasure Q] [SigmaFinite R]

theorem tendsto_transform_right_slope (hp : P ≪ R) (hq : Q ≪ R) :
    Tendsto (fun t => (↑(slope (hellingerTransform P Q) 0 t) : EReal))
      (𝓝[>] 0) (𝓝 (-overlapEntropy Q P R)) := by
  let F := fun x => geometricKernel (P.rnDeriv R x).toReal (Q.rnDeriv R x).toReal
  let d := fun x => endpointKernel (P.rnDeriv R x).toReal (Q.rnDeriv R x).toReal
  have hi (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : Integrable (fun x => F x s) R :=
    integrable_transformDensity P Q R hs
  have hd (x : X) : HasDerivAt (F x) (d x) 0 := hasDerivAt_geometricKernel _ _
  have hc (x : X) : ConvexOn ℝ univ (F x) := convexOn_geometricKernel _ _
  have ht := tendsto_slope_integral (fun s => measurable_transformDensity P Q R s) hi hc hd
  have he : hellingerTransform P Q = fun s => ∫ x, F x s ∂R :=
    funext (hellingerTransform_eq_integral_transformDensity hp hq)
  rw [he]
  have h0 := hi 0 (left_mem_Icc.mpr zero_le_one)
  have h1 := hi 1 (right_mem_Icc.mpr zero_le_one)
  have hu (x : X) : d x ≤ F x 1 - F x 0 := by
    simpa [slope_def_field] using (hc x).le_slope_of_hasDerivAt (mem_univ _)
      (mem_univ _) zero_lt_one (hd x)
  have hh := extended_integral_sub (h1.sub h0) (measurable_endpointKernel P Q R) hu
  simp only [Pi.sub_apply,integral_sub h1 h0] at hh
  exact hh ▸ ht

theorem tendsto_transform_left_slope (hp : P ≪ R) (hq : Q ≪ R) :
    Tendsto (fun t => (↑(slope (hellingerTransform P Q) 1 t) : EReal))
      (𝓝[<] 1) (𝓝 (overlapEntropy P Q R)) := by
  have hs : Tendsto (fun t : ℝ => 1-t) (𝓝[<] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    have ht : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
    refine ⟨by simpa using (tendsto_const_nhds (x := (1:ℝ))).sub ht, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht'
    exact sub_pos.mpr ht'
  have h := ((tendsto_transform_right_slope hq hp).comp hs).neg
  rw [neg_neg] at h
  refine h.congr' (Eventually.of_forall fun t => ?_)
  simp only [Function.comp_apply,slope_def_field,transform_symm P Q,
    sub_self,sub_zero,← EReal.coe_neg]
  rw [← div_neg,neg_sub]

end NonparametricBayes
