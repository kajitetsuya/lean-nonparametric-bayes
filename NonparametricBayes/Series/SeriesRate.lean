/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.SeriesBudget
public import NonparametricBayes.Series.CenteredApproximation
public import NonparametricBayes.Series.StableContraction

/-! # Hellinger rates for bounded series on growing spaces
GV (2017), Theorem 9.1, pp. 234–236. For a stable partition of
unity, the remaining quantitative input is approximation at
order J^(-α) by raw coefficients in the half box.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

theorem StableBasis.mono {I X : Type*} [Fintype I] [MeasurableSpace X]
    {μ : Measure X} {B : I → X → ℝ} {D D' : ℝ}
    (h : StableBasis μ B D) (hd : D ≤ D') : StableBasis μ B D' := by
  intro u
  exact ⟨(h u).1.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hd (by positivity))),
    (h u).2.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hd) le_rfl)⟩

theorem contracts_centered_series {I : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)]
    [∀ n, MeasurableSpace (centeredSpace (I n))] [∀ n, BorelSpace (centeredSpace (I n))]
    {X : Type*} [MeasurableSpace X] {P μ : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    [∀ n, MeasurableSpace.CountableOrCountablyGenerated (centeredSpace (I n)) (Fin n → X)]
    {prior : ∀ n, Measure (centeredSpace (I n))} [∀ n, IsProbabilityMeasure (prior n)]
    {K : ∀ n, Kernel (centeredSpace (I n)) (Fin n → X)} [∀ n, IsMarkovKernel (K n)]
    {R : ∀ n, Kernel (Fin n → X) (centeredSpace (I n))} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior (prior n) (K n) (R n))
    (B : ∀ n, I n → X → ℝ) (hB : ∀ n, UnityBasis μ (B n))
    {α M L C D A c T : ℝ} (ha : 0 < α) (hl : M/2 ≤ L) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hA : 0 ≤ A) (hc' : 0 < c) (ht : 0 ≤ T)
    {f : X → ℝ} (hp : BoundedTilt μ P f L)
    (h : ∀ᶠ n in atTop,
      FlatSeriesPrior (prior n) M C ∧
      (∀ u ∈ seriesBox (I n) M,
        K n u = sampleLaw (exponentialLaw μ (centeredSeries (B n) u)) n) ∧
      StableBasis μ (B n) D ∧
      (Fintype.card (I n) : ℝ) ∈ Icc (c*(n:ℝ)^(1/(2*α+1):ℝ)) (T*(n:ℝ)^(1/(2*α+1):ℝ)) ∧
      ∃ u : I n → ℝ, (∀ i, |u i| ≤ M/2) ∧
        ∀ᵐ x ∂μ, |f x-basisSeries (B n) u x| ≤ A*(Fintype.card (I n) : ℝ)^(-α)) :
    Contracts atTop (fun n => sampleLaw P n) R
      (fun n u => ENNReal.ofReal √(hellingerSq P (exponentialLaw μ
        (centeredSeries (B n) u))).toReal)
      (fun n => ENNReal.ofReal (sobolevRate α n)) := by
  let D' := D+(A*c^(-α))^2
  have hn : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  refine contracts_stable_series (M := L+M/2) (B := (1+C)*T) (D := D') (b := 1)
    (P := fun _ => P) (μ := fun _ => μ) (r := sobolevRate α)
    hR (fun n => centeredSeries (B n)) (fun n => (hB n).measurable)
    (fun n => (hB n).exists_ae_abs_centeredSeries_le) (fun n => seriesBox (I n) M)
    (fun n => (closed_seriesBox _ _).measurableSet)
    (by unfold D';positivity) (by positivity) zero_lt_one ?_
    (hn.mono fun _ hn' => (series_balance ha hn').2.1) (fun _ => hp.absolutelyContinuous) ?_
  · filter_upwards [hn] with n hn'
    unfold sobolevRate
    positivity
  filter_upwards [h,hn] with n h₀ hn'
  obtain ⟨hprior,hK,hs,he,u,hu,hu'⟩ := h₀
  have hj : (Fintype.card (I n) : ℝ) ≤ T*((n:ℝ)*sobolevRate α n^2) := by
    rw [(series_balance ha hn').1]
    exact he.2
  obtain ⟨hnull,hg⟩ := hprior.budget hc hj
  have hh := hs.mono (show D ≤ D' from le_add_of_nonneg_right (sq_nonneg _))
  refine ⟨hnull,hK,?_,⟨_,by positivity,hh.stableLogFamily_centeredSeries (hB n) _⟩,?_,hg⟩
  · intro v hv
    exact ((hB n).ae_abs_centeredSeries_le hv).mono fun _ hx => hx.trans (by linarith)
  obtain ⟨z,g,hz,hp',hz'⟩ := (hB n).exists_mem_seriesBox hp hu hu'
  refine ⟨z,g,hz,hp',hz'.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have he' := mul_le_mul_of_nonneg_left (series_bias_le ha hc' hn' he.1) hA
  rw [← mul_assoc] at he'
  refine (pow_le_pow_left₀ (by positivity) he' 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hd) (sq_nonneg _)

end NonparametricBayes
