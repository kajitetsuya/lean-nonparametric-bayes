/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.StrongTransfer
public import NonparametricBayes.DirichletLimit.SimulatedKernel
public import NonparametricBayes.Contraction.Coupling

/-! # The joint law of observations, simulations, and the limiting process
GV (2017), Theorem 12.5, pp. 366–367, The corrected statement uses one posterior draw per sample size. Each law given the observed row is certified by an equality of joint measures.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

abbrev dataLaw (P : Measure ℝ) [IsProbabilityMeasure P] :=
  Measure.infinitePi (fun _ : ℕ => P)

variable {Ω : Type} [MeasurableSpace Ω]

def CommonStrong (α : Measure ℝ) [IsFiniteMeasure α] (P : Measure ℝ) [IsProbabilityMeasure P]
    (Q : Measure Ω) [IsProbabilityMeasure Q] (K : UnitTime × ℝ≥0 → Ω → ℝ) (F : Generator Ω) :=
  let μ := (dataLaw P).prod Q
  MeasurePreserving Prod.fst μ (dataLaw P) ∧
  IndepFun Prod.fst Prod.snd μ ∧
  IndepFun Prod.fst (fun z => fun s => K s z.2) μ ∧
  ContinuousKiefer μ (fun s z => K s z.2) ∧
  (∀ n : ℕ, 0 < n →
    IsMarkovKernel (generated Q (F n)) ∧
    (∀ x : Fin n → ℝ, ∃ R : Measure Draw, ∃ _ : IsProbabilityMeasure R,
      IsDirichletProcess (α + ∑ j, Measure.dirac (x j)) R ∧ generated Q (F n) x = R) ∧
    μ.map (fun z => (observed z.1 n,F n (observed z.1 n) z.2)) =
      sampleLaw P n ⊗ₘ generated Q (F n)) ∧
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᵐ z ∂μ, StrongAt α P K F A z.1 z.2

theorem Approximates.commonStrong_iid {α : Measure ℝ} [IsFiniteMeasure α] {P : Measure ℝ}
    [IsProbabilityMeasure P] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {K : UnitTime × ℝ≥0 → Ω → ℝ} {F : Generator Ω}
    (h : Approximates α Q K F) {C : ℝ} (hc : 0 ≤ C)
    (he : ∀ᵐ x ∂dataLaw P, ∀ᶠ n : ℕ in atTop, ∀ t : ℝ,
      |(empiricalCdf (observed x n) t:ℝ)-(populationCdf P t:ℝ)| ≤ C*frequency n) :
    CommonStrong α P Q K F := by
  have hk : Measurable (fun ω => fun s => K s ω) := Measurable.of_eval h.1.1
  refine ⟨measurePreserving_fst,indepFun_prod measurable_id measurable_id,
    indepFun_prod measurable_id hk,h.1.pull measurePreserving_snd,?_,
    strongConstant (α.real univ) C,strongConstant_nonneg
      measureReal_nonneg,ae_strongAt_strongConstant h hc he⟩
  intro n hn
  have hm := (h.2 n hn).1
  exact ⟨isMarkovKernel_generated hm,exists_generated_dp h hn,
      map_prod_eq_compProd_generated hm (measurePreserving_prefix P n)⟩

end NonparametricBayes.KieferCoupling
