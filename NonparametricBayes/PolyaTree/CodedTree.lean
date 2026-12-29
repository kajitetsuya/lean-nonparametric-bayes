/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.GeneratingMap
public import NonparametricBayes.PolyaTree.TreeLogMoment

/-! # KL support under a generating tree partition
GV (2017), §3.5, pp. 37–41 and Theorem 7.1, pp. 165–166.
For a supplied random measure, the path coding need only recover
the path law almost surely, with no statement on null branches.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
namespace NonparametricBayes
open Hellinger

variable {X : Type*} [mX : MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]

theorem measurable_law_logMoment [MeasurableSpace.CountableOrCountablyGenerated (ProbabilityMeasure X) X]
    (P : Measure X) [IsProbabilityMeasure P] (k : ℝ) :
    Measurable (fun q : ProbabilityMeasure X => logMoment P (q : Measure X) k) := by
  classical
  let H := Kernel.const (ProbabilityMeasure X) P
  let K := sampleOnce X
  let g := fun q x => ENNReal.ofReal (|Real.log (H.rnDeriv K q x).toReal|^k)
  have hm : Measurable (Function.uncurry g) :=
    ((continuous_abs.measurable.comp (H.measurable_rnDeriv K).ennreal_toReal.log).pow_const k).ennreal_ofReal
  have he : (fun q : ProbabilityMeasure X => logMoment P (q : Measure X) k) =
      fun q => if H q ≪ K q then ∫⁻ x, g q x ∂P else ∞ := by
    funext q
    by_cases h : P ≪ (q : Measure X)
    · rw [logMoment,ite_eq_left h,ite_eq_left (show H q ≪ K q from h)]
      refine lintegral_congr_ae ?_
      filter_upwards [h.ae_le (show H.rnDeriv K q =ᵐ[(q : Measure X)] P.rnDeriv q from
        Kernel.rnDeriv_eq_rnDeriv_measure (κ := H) (η := K) (a := q))] with x hx
      simp only [g,hx,llr_def]
    rw [logMoment,ite_eq_right h,ite_eq_right (show ¬ H q ≪ K q from h)]
  rw [he]
  exact Measurable.ite (H.measurableSet_absolutelyContinuous K) hm.lintegral_prod_right measurable_const

theorem ae_law_logMoment_ne_top {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [MeasurableSpace.CountableOrCountablyGenerated (ProbabilityMeasure X) X]
    {Q : Ω → ProbabilityMeasure X} (hm : Measurable Q) {k : ℝ}
    (h : ∀ᵐ u ∂ν, logMoment P (Q u : Measure X) k ≠ ∞) :
    ∀ᵐ q : ProbabilityMeasure X ∂ν.map Q, logMoment P (q : Measure X) k ≠ ∞ :=
  (ae_map_iff hm.aemeasurable
    ((measurable_law_logMoment P k) (measurableSet_singleton ∞).compl)).mpr h

variable {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : Measure X} [IsProbabilityMeasure μ] {r : ℕ → ℝ≥0}

theorem ae_symmetricTree_law_logMoment_ne_top (hr : ∀ i, 0 < r i)
    (hs : Summable (fun i => (r i:ℝ)⁻¹))
    {T : Measure (ℕ → A)} [IsProbabilityMeasure T]
    (hp : logMoment T (uniformPaths A) 2 ≠ ∞) :
    ∀ᵐ q : ProbabilityMeasure (ℕ → A) ∂(symmetricTreePrior A r).map (treeLawMap A),
      logMoment T (q : Measure (ℕ → A)) 2 ≠ ∞ :=
  ae_law_logMoment_ne_top measurable_treeLawMap (ae_symmetricTree_logMoment_ne_top hr hs hp)

omit [IsProbabilityMeasure μ] in
theorem ae_absolutelyContinuous_coded_tree (hr : ∀ i, 0 < r i) (hs : Summable (fun i => (r i:ℝ)⁻¹))
    {code : X → ℕ → A} (hc : Measurable code) (hg : mX = MeasurableSpace.pi.comap code)
    (he : μ.map code = uniformPaths A)
    {ν : Measure (ProbabilityMeasure X)}
    (hν : ν.map (fun q => ProbabilityMeasure.map q code) =
      (symmetricTreePrior A r).map (treeLawMap A)) :
    ∀ᵐ q : ProbabilityMeasure X ∂ν, (q : Measure X) ≪ μ := by
  have hm : Measurable (fun q : ProbabilityMeasure X => q.map code) := by
    refine Measurable.subtype_mk (Measure.measurable_of_measurable_coe (fun q : ProbabilityMeasure X => (q : Measure X).map code) ?_)
    intro s h
    simp_rw [Measure.map_apply hc h]
    exact (sampleOnce X).measurable_coe (hc h)
  have hset : MeasurableSet {q : ProbabilityMeasure (ℕ → A) | (q : Measure (ℕ → A)) ≪ uniformPaths A} :=
    (sampleOnce _).measurableSet_absolutelyContinuous (Kernel.const _ (uniformPaths A))
  have ht : ∀ᵐ q : ProbabilityMeasure (ℕ → A) ∂(symmetricTreePrior A r).map (treeLawMap A), (q : Measure (ℕ → A)) ≪ uniformPaths A :=
    (ae_map_iff measurable_treeLawMap.aemeasurable hset).mpr
      (ae_absolutelyContinuous_symmetricTree A hr hs)
  rw [← hν] at ht
  filter_upwards [ae_of_ae_map hm.aemeasurable ht] with q hq
  apply absolutelyContinuous_of_generating_map hc hg
  rw [he]
  exact hq

theorem polyaTree_klSupport (hr : ∀ i, 0 < r i) (hs : Summable (fun i => (r i:ℝ)⁻¹))
    {code : X → ℕ → A} (hc : Measurable code) (hg : mX = MeasurableSpace.pi.comap code)
    (he : μ.map code = uniformPaths A)
    {ν : Measure (ProbabilityMeasure X)}
    (hν : ν.map (fun q => ProbabilityMeasure.map q code) =
      (symmetricTreePrior A r).map (treeLawMap A)) :
    (FiniteKL P μ → HasKLSupport P (fun q : ProbabilityMeasure X => (q : Measure X)) ν) ∧
    (logMoment P μ 2 ≠ ∞ → ∀ᵐ q : ProbabilityMeasure X ∂ν, logMoment P (q : Measure X) 2 ≠ ∞) := by
  let f := fun q : ProbabilityMeasure X => ProbabilityMeasure.map q code
  have hm : Measurable f := by
    refine Measurable.subtype_mk (Measure.measurable_of_measurable_coe (fun q : ProbabilityMeasure X => (q : Measure X).map code) ?_)
    intro s h
    simp_rw [Measure.map_apply hc h]
    exact (sampleOnce X).measurable_coe (hc h)
  have ht : IsProbabilityMeasure (P.map code) := ⟨by
    rw [Measure.map_apply hc .univ,preimage_univ,measure_univ]⟩
  constructor
  · intro hp
    have hk : FiniteKL (P.map code) (uniformPaths A) := by
      rw [FiniteKL,← he,kl_generating_map hc hg]
      exact hp
    intro ε hε
    obtain ⟨W,hw,hw',hW⟩ := symmetricTree_law_support hr hs hk ε hε
    rw [← hν,Measure.map_apply hm hw] at hw'
    refine ⟨f ⁻¹' W,hm hw,hw',fun q hq => ?_⟩
    rw [← kl_generating_map (P := P) (Q := (q : Measure X)) hc hg]
    exact hW (f q) hq
  intro hp
  have hk : logMoment (P.map code) (uniformPaths A) 2 ≠ ∞ := by
    rw [← he,logMoment_generating_map hc hg]
    exact hp
  have hv := ae_symmetricTree_law_logMoment_ne_top hr hs hk
  rw [← hν] at hv
  filter_upwards [ae_of_ae_map hm.aemeasurable hv] with q hq
  rw [← logMoment_generating_map (P := P) (Q := (q : Measure X)) hc hg]
  exact hq

end NonparametricBayes
