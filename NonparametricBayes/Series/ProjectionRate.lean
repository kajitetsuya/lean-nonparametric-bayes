/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.LocalProjection
public import NonparametricBayes.Series.SeriesRate

/-! # Contraction through local approximation
GV (2017), Theorem 9.1, pp. 234–236 and Lemmas E.5–E.6,
pp. 551–553. The log envelope before centering is kept distinct
from the common envelope for all statistical comparisons.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

theorem BoundedTilt.mono {X : Type*} [MeasurableSpace X] {μ P : Measure X}
    {f : X → ℝ} {L M : ℝ} (h : BoundedTilt μ P f L) (hl : L ≤ M) :
    BoundedTilt μ P f M := by
  obtain ⟨hf,hb,c,hc,he⟩ := h
  exact ⟨hf,hb.mono fun _ hx => hx.trans hl,c,hc.trans hl,he⟩

theorem contracts_local_series {I : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)]
    [∀ n, MeasurableSpace (centeredSpace (I n))] [∀ n, BorelSpace (centeredSpace (I n))]
    {X : Type*} [MeasurableSpace X] {P μ : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    [∀ n, MeasurableSpace.CountableOrCountablyGenerated (centeredSpace (I n)) (Fin n → X)]
    {prior : ∀ n, Measure (centeredSpace (I n))} [∀ n, IsProbabilityMeasure (prior n)]
    {K : ∀ n, Kernel (centeredSpace (I n)) (Fin n → X)} [∀ n, IsMarkovKernel (K n)]
    {R : ∀ n, Kernel (Fin n → X) (centeredSpace (I n))} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior (prior n) (K n) (R n))
    (B : ∀ n, I n → X → ℝ) (hB : ∀ n, UnityBasis μ (B n))
    {α M L C D A c T V : ℝ} (ha : 0 < α) (hl : 0 ≤ L) (hc : 0 ≤ C) (hd : 0 < D)
    (hA : 0 ≤ A) (hc' : 0 < c) (ht : 0 ≤ T) (hv : 0 ≤ V) (hsmall : V*L ≤ M/2)
    {f : X → ℝ} (hp : BoundedTilt μ P f L)
    (h : ∀ᶠ n in atTop,
      FlatSeriesPrior (prior n) M C ∧
      (∀ u ∈ seriesBox (I n) M,
        K n u = sampleLaw (exponentialLaw μ (centeredSeries (B n) u)) n) ∧
      (Fintype.card (I n) : ℝ) ∈ Icc (c*(n:ℝ)^(1/(2*α+1):ℝ)) (T*(n:ℝ)^(1/(2*α+1):ℝ)) ∧
      (∀ i, (∫ x, |B n i x| ∂μ) ≤ D/Fintype.card (I n)) ∧
      ∃ (G : I n → X → ℝ) (H : ℝ), 0 ≤ H ∧ H*V ≤ D*Fintype.card (I n) ∧
        DualBasis μ (B n) G ∧ LocalizedFamily μ G H V ∧
        LocalFit μ (B n) G f (A*(Fintype.card (I n) : ℝ)^(-α))) :
    Contracts atTop (fun n => sampleLaw P n) R
      (fun n u => ENNReal.ofReal √(hellingerSq P (exponentialLaw μ
        (centeredSeries (B n) u))).toReal)
      (fun n => ENNReal.ofReal (sobolevRate α n)) := by
  refine contracts_centered_series hR B hB ha (le_max_right L (M/2)) hc hd.le
    (show 0 ≤ (1+V)*A by positivity) hc' ht (hp.mono (le_max_left _ _)) ?_
  filter_upwards [h] with n hn
  obtain ⟨hprior,hK,he,hm,G,H,hh,hv',hb,hg,hf⟩ := hn
  refine ⟨hprior,hK,hb.stableBasis_stable (hB n) hg hh hd hv' hm,he,dualCoefficient μ G f,?_,?_⟩
  · intro i
    exact (hg.abs_dualCoefficient_le i hl (hg.integrable_mul hp.1 hp.2.1 i)
      (hp.2.1.mono fun _ hx _ => hx)).trans hsmall
  rw [mul_assoc]
  exact hf.ae_abs_sub_basisSeries_le hb (hB n) hg hp.1 hp.2.1 (by positivity)

end NonparametricBayes
