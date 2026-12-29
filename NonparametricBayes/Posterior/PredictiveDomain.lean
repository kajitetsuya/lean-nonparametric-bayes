/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Posterior.Bayes

/-! # Full measurable domains for posterior formulas
GV (2017), equation (1.1), p. 7 and Lemma 1.2, p. 8.
Recover full measurable sets from a.e. statements without assuming
measurability of the domination predicate itself.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes

variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]

theorem ae_iff_measurable_domain {μ : Measure X} {p : X → Prop} :
    (∀ᵐ x ∂μ, p x) ↔ ∃ S : Set X, MeasurableSet S ∧ μ Sᶜ = 0 ∧ ∀ x ∈ S, p x := by
  constructor
  · intro h
    obtain ⟨s,hs,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
    exact ⟨sᶜ,hm.compl,by rwa [compl_compl],fun _ hx => of_not_not fun he => hx (hs he)⟩
  · rintro ⟨S,_,hz,hs⟩
    apply ae_iff.mpr
    apply measure_mono_null _ hz
    intro x hx hS
    exact hx (hs x hS)

variable {π : Measure Θ} [IsFiniteMeasure π] {K : Kernel Θ X} [IsFiniteKernel K]
    {ν : Measure X} [SFinite ν] {w : X → Θ → ℝ≥0∞}

/-- The normalizer is finite and strictly positive simultaneously outside
one predictive-null set, even if the reference measure is infinite. -/
theorem ae_predictive_evidence_good_mem_Ioo (hw : Measurable (Function.uncurry w))
    (hd : ∀ᵐ θ ∂π, K θ = ν.withDensity (fun x => w x θ)) :
    ∀ᵐ x ∂(K ∘ₘ π), (∫⁻ θ, w x θ ∂π) ∈ Ioo 0 ∞ := by
  have he := predictive_eq_withDensity hw hd
  have hz : Measurable (fun x => ∫⁻ θ, w x θ ∂π) := hw.lintegral_prod_right
  have hfin := measure_ne_top (K ∘ₘ π) univ
  rw [he, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hfin
  rw [he, ae_withDensity_iff hz]
  filter_upwards [ae_lt_top hz hfin] with x hx using fun hn => ⟨pos_iff_ne_zero.mpr hn,hx⟩

/-- A single full set works for every measurable parameter event, for
any given reverse disintegration in the usual uniqueness regime. -/
theorem IsPosterior.exists_bayes_domain [MeasurableSpace.CountableOrCountablyGenerated X Θ]
    {R : Kernel X Θ} [IsMarkovKernel R] (hR : IsPosterior π K R)
    (hw : Measurable (Function.uncurry w))
    (hd : ∀ᵐ θ ∂π, K θ = ν.withDensity (fun x => w x θ)) :
    ∃ S : Set X, MeasurableSet S ∧ (K ∘ₘ π) Sᶜ = 0 ∧ ∀ x ∈ S,
      (∫⁻ θ, w x θ ∂π) ∈ Ioo 0 ∞ ∧ ∀ A, MeasurableSet A →
        R x A = (∫⁻ θ in A, w x θ ∂π) / (∫⁻ θ, w x θ ∂π) := by
  apply ae_iff_measurable_domain.mp
  have he := hR.ae_eq (isPosterior_updateKernel hw hd R) Measure.AbsolutelyContinuous.rfl
  filter_upwards [ae_predictive_evidence_good_mem_Ioo hw hd,he] with x hx heq
  refine ⟨hx,fun A hA => ?_⟩
  rw [show R x = updateKernel π w hw R x from heq]
  exact weightedUpdate_apply hx hA

/-- The existence of a common σ-finite likelihood dominator on a full
prior domain is equivalent to the reverse domination property on a full
predictive domain. The canonical output dominators are finite. -/
theorem IsPosterior.exists_dominator_iff
    [MeasurableSpace.CountableOrCountablyGenerated X Θ]
    [MeasurableSpace.CountableOrCountablyGenerated Θ X]
    {R : Kernel X Θ} [IsFiniteKernel R] (hR : IsPosterior π K R) :
    (∃ (m : Measure X) (S : Set Θ), SigmaFinite m ∧ MeasurableSet S ∧ π Sᶜ = 0 ∧
        ∀ θ ∈ S, K θ ≪ m) ↔
      ∃ (m : Measure Θ) (T : Set X), SigmaFinite m ∧ MeasurableSet T ∧
        (K ∘ₘ π) Tᶜ = 0 ∧ ∀ x ∈ T, R x ≪ m := by
  constructor
  · rintro ⟨m,S,hm,hS,hz,h⟩
    have ha : ∀ᵐ θ ∂π, K θ ≪ m := ae_iff_measurable_domain.mpr ⟨S,hS,hz,h⟩
    obtain ⟨T,ht,he,hb⟩ := ae_iff_measurable_domain.mp (hR.ae_absolutelyContinuous_prior ha)
    exact ⟨π,T,inferInstance,ht,he,hb⟩
  · rintro ⟨m,T,hm,hT,hz,h⟩
    have ha : ∀ᵐ x ∂(K ∘ₘ π), R x ≪ m := ae_iff_measurable_domain.mpr ⟨T,hT,hz,h⟩
    obtain ⟨S,hs,he,hb⟩ := ae_iff_measurable_domain.mp (hR.ae_absolutelyContinuous_bind ha)
    exact ⟨K ∘ₘ π,S,inferInstance,hs,he,hb⟩

end NonparametricBayes
