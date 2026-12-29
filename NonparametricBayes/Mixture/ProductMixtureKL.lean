/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.MixtureKL
public import Mathlib.Topology.MetricSpace.Equicontinuity

/-! # A product prior on a mixing law and a hyperparameter
GV (2017), Theorem 7.2, p. 167, (A1)–(A4).
Equicontinuity in the component and ordinary continuity in the
hyperparameter imply the local lower bound. A full-mass open
set suffices in place of a neighborhood of the support.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger
variable {Θ Φ : Type*} [TopologicalSpace Θ] [TopologicalSpace Φ]

theorem component_continuousAt {f : Φ → Θ → ℝ} {θ : Θ} {φ : Φ} {N : Set Φ}
    (hN : N ∈ 𝓝 φ) (hc : EquicontinuousAt (fun a : N => f a.val) θ)
    (hh : ContinuousAt (fun a => f a θ) φ) :
    ContinuousAt (fun z : Φ × Θ => f z.1 z.2) (φ,θ) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have h1 := Metric.equicontinuousAt_iff_right.mp hc _ (half_pos he)
  have h2 := Metric.tendsto_nhds.mp hh.tendsto _ (half_pos he)
  have ha : Tendsto Prod.fst (𝓝 (φ,θ)) (𝓝 φ) := continuousAt_fst
  have hb : Tendsto Prod.snd (𝓝 (φ,θ)) (𝓝 θ) := continuousAt_snd
  filter_upwards [ha.eventually hN,hb.eventually h1,ha.eventually h2] with z hz hu hv
  have ht : dist (f z.1 θ) (f z.1 z.2) < ε/2 := hu ⟨_,hz⟩
  change dist (f z.1 θ) (f φ θ) < ε/2 at hv
  change dist (f z.1 z.2) (f φ θ) < ε
  rw [dist_comm] at ht
  exact (dist_triangle _ (f z.1 θ) _).trans_lt (by linarith)

variable [MeasurableSpace Θ] [MeasurableSpace Φ] [OpensMeasurableSpace Θ]
    [OpensMeasurableSpace Φ] [HasOuterApproxClosed Θ]
    [FirstCountableTopology Φ] [FirstCountableTopology (ProbabilityMeasure Θ)]
    [OpensMeasurableSpace (ProbabilityMeasure Θ)]
    {X : Type*} [MeasurableSpace X]
    {μ P : Measure X} [SigmaFinite μ] [IsProbabilityMeasure P]

theorem product_mixture_kl_support
    {π : Measure (ProbabilityMeasure Θ)} {η : Measure Φ} [SFinite η]
    {Q : ProbabilityMeasure Θ × Φ → Measure X} [∀ t, IsProbabilityMeasure (Q t)]
    {ψ : Φ → X → Θ → ℝ} (hw : ∀ φ, Measurable (Function.uncurry (ψ φ)))
    (hn : ∀ φ x θ, 0 ≤ ψ φ x θ)
    (hq : ∀ t, Q t = μ.withDensity
      (fun x => ∫⁻ θ, ENNReal.ofReal (ψ t.2 x θ) ∂(t.1 : Measure Θ)))
    (h : ∀ ε > 0, ∃ F ∈ π.support, ∃ φ ∈ η.support,
      kl P (Q (F,φ)) < ENNReal.ofReal ε ∧
      ∃ (D : Set Θ) (N : Set Φ) (b : X → ℝ), IsOpen D ∧
        (∀ᵐ θ ∂(F : Measure Θ), θ ∈ D) ∧ N ∈ 𝓝 φ ∧
        (∀ᵐ x ∂P, ∀ θ ∈ D,
          EquicontinuousAt (fun a : N => ψ a.val x) θ ∧ ContinuousAt (fun a => ψ a x θ) φ) ∧
        (∀ᵐ x ∂P, 0 < b x) ∧
        Integrable (fun x =>
          Real.log (∫⁻ θ, ENNReal.ofReal (ψ φ x θ) ∂(F : Measure Θ)).toReal - Real.log (b x)) P ∧
        ∀ a ∈ N, ∀ᵐ x ∂P, ∀ θ ∈ D, b x ≤ ψ a x θ) :
    HasKLSupport P Q (π.prod η) := by
  intro ε he
  obtain ⟨F,hF,φ,hφ,hkl,D,N,b,hD,hd,hN,hc,hb,hi,hl⟩ := h ε he
  have ht : (F,φ) ∈ (π.prod η).support := by
    rw [support_product]
    exact ⟨hF,hφ⟩
  suffices hu : ∀ᶠ t in 𝓝 (F,φ), kl P (Q t) < ENNReal.ofReal ε by
    obtain ⟨U,hU,V,hV,hs⟩ := mem_nhds_prod_iff.mp hu
    obtain ⟨A,hA,ha,ha'⟩ := mem_nhds_iff.mp hU
    obtain ⟨B,hB,hb',hb''⟩ := mem_nhds_iff.mp hV
    have hn' : A ×ˢ B ∈ 𝓝 (F,φ) := (ha.prod hb').mem_nhds ⟨ha',hb''⟩
    exact ⟨A ×ˢ B,ha.measurableSet.prod hb'.measurableSet,
      (Measure.mem_support_iff_forall _).mp ht _ hn',fun _ hθ => hs ⟨hA hθ.1,hB hθ.2⟩⟩
  refine eventually_kl_lt (M := Prod.fst) (w := fun t => ψ t.2) (t := (F,φ))
    (fun _ => hw _) (fun _ => hn _) hq continuousAt_fst hkl ?_ hD ?_ hb hi ?_
  · filter_upwards [hc] with x hx
    filter_upwards [hd] with θ hθ
    have hu := component_continuousAt (f := fun a => ψ a x) hN (hx θ hθ).1 (hx θ hθ).2
    have hv : ContinuousAt (fun z : (ProbabilityMeasure Θ × Φ) × Θ => (z.1.2,z.2)) ((F,φ),θ) := by fun_prop
    exact hu.tendsto.comp hv.tendsto
  · change ENNReal.ofReal (1/2) < (F : Measure Θ) D
    rw [(prob_compl_eq_zero_iff hD.measurableSet).mp (ae_iff.mp hd),← ENNReal.ofReal_one,
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    norm_num
  · have ht' : Tendsto Prod.snd (𝓝 (F,φ)) (𝓝 φ) := continuousAt_snd
    filter_upwards [ht'.eventually hN] with z hz using hl z.2 hz

end NonparametricBayes
