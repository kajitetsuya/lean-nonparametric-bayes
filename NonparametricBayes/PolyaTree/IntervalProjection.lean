/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.PublishedProfiles

/-! # Multiscale Bernstein–von Mises with projected empirical centering
Castillo (2017), Theorem 3, second conclusion, p. 2081. This
specialization covers both published prior and cutoff pairs on
the closed interval, with the true density bounded below.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped NNReal unitInterval
namespace NonparametricBayes

theorem codedProjected_castillo_interval {α δ c H : ℝ} (hδ : 0 < δ) (hle : δ ≤ α)
    {f : I → ℝ} (hf : IsUnitDensity volume f) (hc : 0 < c) (hl : ∀ x, c ≤ f x)
    (hh : 0 ≤ H) (ho : ∀ x y, |f y-f x| ≤ H*dist x y^α)
    {a : ℕ → ℝ≥0} {L : ℕ → ℕ} (ha : MatchedSchedule δ a L)
    {prior : Measure (ProbabilityMeasure I)} [IsProbabilityMeasure prior]
    (hp : prior.map (lawCode dyadicCode) = binaryLawPrior a)
    {R : ∀ n : ℕ, Kernel (Fin n → I) (ProbabilityMeasure I)} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior prior (sampleIID I n) (R n))
    {w : ℕ → ℝ} (hw : ∀ j, 0 < w j)
    (hg : Tendsto (fun j : ℕ => w j / √(j:ℝ)) atTop atTop) :
    CodedProjected (profileLaw volume f) dyadicCode R L (fun l => w l.length) := by
  obtain ⟨s,B,hs,hB,hL,hk⟩ := ha.exists_spec hδ
  exact codedProjected_interval (hδ.trans_le hle) hf hc hl hh ho hs (dyadic_decay_mem_Ioo hδ)
    (rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg hle)) hB hL hk hp hR hw hg

end NonparametricBayes
