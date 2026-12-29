/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.ComponentIntegral

/-! # KL support of mixtures
GV (2017), Theorem 7.2, p. 167. The prior on the index
need not factor. The approximants need not have compact support.
No integrable upper envelope on the components is used.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger
variable {X Θ T : Type*} [MeasurableSpace X] [MeasurableSpace T] [MeasurableSpace Θ]
    [TopologicalSpace T] [FirstCountableTopology T] [OpensMeasurableSpace T]
    [TopologicalSpace Θ] [OpensMeasurableSpace Θ] [HasOuterApproxClosed Θ]
    {μ P : Measure X} [SigmaFinite μ] [IsProbabilityMeasure P]
    {Q : T → Measure X} [∀ t, IsProbabilityMeasure (Q t)]
    {M : T → ProbabilityMeasure Θ} {w : T → X → Θ → ℝ}

omit [MeasurableSpace T] [OpensMeasurableSpace T] in
theorem eventually_kl_lt (hw : ∀ t, Measurable (Function.uncurry (w t)))
    (hn : ∀ t x θ, 0 ≤ w t x θ)
    (hq : ∀ t, Q t = μ.withDensity (componentIntegral M w t))
    {t : T} (hM : ContinuousAt M t)
    {ε : ℝ} (he : kl P (Q t) < ENNReal.ofReal ε)
    (hl : ∀ᵐ x ∂P, ∀ᵐ θ ∂(M t : Measure Θ),
      ContinuousAt (fun z : T × Θ => w z.1 x z.2) (t,θ))
    {D : Set Θ} (hD : IsOpen D) (hF : ENNReal.ofReal (1/2) < (M t : Measure Θ) D)
    {b : X → ℝ} (hb : ∀ᵐ x ∂P, 0 < b x)
    (hi : Integrable (fun x => Real.log (componentIntegral M w t x).toReal - Real.log (b x)) P)
    (hfloor : ∀ᶠ y in 𝓝 t, ∀ᵐ x ∂P, ∀ θ ∈ D, b x ≤ w y x θ) :
    ∀ᶠ y in 𝓝 t, kl P (Q y) < ENNReal.ofReal ε := by
  have hm (y) : Measurable (componentIntegral M w y) :=
    ((hw y).ennreal_ofReal).lintegral_prod_right
  have ha : P ≪ μ :=
      (absolutelyContinuous_finiteKL
        (show FiniteKL P (Q t) from he.trans ENNReal.ofReal_lt_top)).trans
    (by rw [hq];exact withDensity_absolutelyContinuous _ _)
  have hh := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hM.tendsto hD
  refine kl_lt_near (hm t) hm (hq t) hq he (hi.abs.add (integrable_const (Real.log 2))) ?_ ?_
  · filter_upwards [hfloor,eventually_lt_of_lt_liminf (hF.trans_le hh)] with y hy hdy
    filter_upwards [hy,hb,ae_density_under_lt (hm y) (hq y) ha] with x hx hb' ht
    exact extraLogLoss_floor hb' ht (ofReal_two_le_componentIntegral hD.measurableSet hdy.le hb' hx)
  intro y hy
  filter_upwards [hl] with x hx
  exact componentIntegral_le_liminf_componentIntegral hM
      (fun s => (hw s).comp measurable_prodMk_left)
    (fun s => hn s x) hx hy

theorem mixture_kl_support {π : Measure T} (hw : ∀ t, Measurable (Function.uncurry (w t)))
    (hn : ∀ t x θ, 0 ≤ w t x θ)
    (hq : ∀ t, Q t = μ.withDensity (componentIntegral M w t))
    (h : ∀ ε > 0, ∃ t ∈ π.support, ContinuousAt M t ∧ kl P (Q t) < ENNReal.ofReal ε ∧
      (∀ᵐ x ∂P, ∀ᵐ θ ∂(M t : Measure Θ),
        ContinuousAt (fun z : T × Θ => w z.1 x z.2) (t,θ)) ∧
      ∃ (D : Set Θ) (b : X → ℝ), IsOpen D ∧ ENNReal.ofReal (1/2) < (M t : Measure Θ) D ∧
        (∀ᵐ x ∂P, 0 < b x) ∧
        Integrable (fun x => Real.log (componentIntegral M w t x).toReal - Real.log (b x)) P ∧
        ∀ᶠ y in 𝓝 t, ∀ᵐ x ∂P, ∀ θ ∈ D, b x ≤ w y x θ) :
    HasKLSupport P Q π := by
  intro ε hε
  obtain ⟨t,ht,hM,he,hl,D,b,hD,hF,hb,hi,hfloor⟩ := h ε hε
  have hh := eventually_kl_lt hw hn hq hM he hl hD hF hb hi hfloor
  obtain ⟨U,hu,ho,ht'⟩ := mem_nhds_iff.mp hh
  exact ⟨U,ho.measurableSet,(Measure.mem_support_iff_forall t).mp ht U (ho.mem_nhds ht'),hu⟩

end NonparametricBayes
