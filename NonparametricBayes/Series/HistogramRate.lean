/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.CellBasis
public import NonparametricBayes.Series.ProjectionRate

/-! # Hellinger rate for growing log histograms
GV (2017), Theorem 9.1, pp. 233–234, order one. General
measurable partitions require only cell mass bounds and
decay of oscillation within the cells.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

theorem contracts_log_histograms {I : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)]
    [∀ n, MeasurableSpace (centeredSpace (I n))] [∀ n, BorelSpace (centeredSpace (I n))]
    {X : Type*} [MeasurableSpace X] {P μ : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    [∀ n, MeasurableSpace.CountableOrCountablyGenerated (centeredSpace (I n)) (Fin n → X)]
    {prior : ∀ n, Measure (centeredSpace (I n))} [∀ n, IsProbabilityMeasure (prior n)]
    {K : ∀ n, Kernel (centeredSpace (I n)) (Fin n → X)} [∀ n, IsMarkovKernel (K n)]
    {R : ∀ n, Kernel (Fin n → X) (centeredSpace (I n))} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior (prior n) (K n) (R n))
    (S : ∀ n, I n → Set X)
    {α M L C D A c T : ℝ} (ha : 0 < α) (hl : 0 ≤ L) (hc : 0 ≤ C) (hd : 0 < D)
    (hA : 0 ≤ A) (hc' : 0 < c) (ht : 0 ≤ T) (hsmall : L ≤ M/2)
    {f : X → ℝ} (hp : BoundedTilt μ P f L)
    (hS : ∀ n, BalancedCells μ (S n) D)
    (h : ∀ᶠ n in atTop,
      FlatSeriesPrior (prior n) M C ∧
      (∀ u ∈ seriesBox (I n) M,
        K n u = sampleLaw (exponentialLaw μ (centeredSeries (cellBasis (S n)) u)) n) ∧
      (Fintype.card (I n) : ℝ) ∈ Icc (c*(n:ℝ)^(1/(2*α+1):ℝ)) (T*(n:ℝ)^(1/(2*α+1):ℝ)) ∧
      ∀ i, ∀ x ∈ S n i, ∀ y ∈ S n i,
        |f y-f x| ≤ A*(Fintype.card (I n) : ℝ)^(-α)) :
    Contracts atTop (fun n => sampleLaw P n) R
      (fun n u => ENNReal.ofReal √(hellingerSq P (exponentialLaw μ
        (centeredSeries (cellBasis (S n)) u))).toReal)
      (fun n => ENNReal.ofReal (sobolevRate α n)) := by
  refine contracts_local_series hR (fun n => cellBasis (S n)) (fun n => (hS n).unityBasis_cellBasis)
    ha hl hc hd hA hc' ht zero_le_one (by simpa using hsmall) hp ?_
  filter_upwards [h] with n hn
  obtain ⟨hπ,hK,hj,hf⟩ := hn
  refine ⟨hπ,hK,hj,?_,cellDual μ (S n),D*Fintype.card (I n),by positivity,
    by rw [mul_one],(hS n).dualBasis_cellBasis,(hS n).localizedFamily_cellDual,(hS
      n).localFit_cellBasis (by positivity) hf⟩
  intro i
  rw [(hS n).integral]
  exact ((hS n).2.2 i).2.2

end NonparametricBayes
