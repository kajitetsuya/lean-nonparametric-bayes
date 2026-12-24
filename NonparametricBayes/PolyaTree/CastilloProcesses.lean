/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.IntervalBridgeLaw
public import NonparametricBayes.PolyaTree.IntervalProjection
public import NonparametricBayes.PolyaTree.LiteralProfiles
public import NonparametricBayes.PolyaTree.IntervalEmpiricalCdf

/-! # Pólya tree process limits for both published schedules
Castillo (2017), Theorems 2 and 3, pp. 2079–2081. The
posterior-mean conclusions have no smoothness ordering.
The two empirical centerings have distinct thresholds.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped NNReal unitInterval
namespace NonparametricBayes

theorem castillo_cdf_bernstein_von_mises {α δ c H : ℝ} (ha : 0 < α) (hδ : 0 < δ)
    {f : I → ℝ} (hf : IsUnitDensity volume f) (hc : 0 < c) (hl : ∀ x, c ≤ f x)
    (hh : 0 ≤ H) (ho : ∀ x y, |f y-f x| ≤ H*dist x y^α)
    {a : ℕ → ℝ≥0} {L : ℕ → ℕ} (hs : PublishedSchedule δ a L)
    {prior : Measure IntervalLaw} [IsProbabilityMeasure prior]
    (hp : prior.map toPaths = binaryLawPrior a)
    {R : ∀ n : ℕ, Kernel (Fin n → I) IntervalLaw} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior prior (sampleIID I n) (R n))
    {w : ℕ → ℝ} (hw : ∀ j, 0 < w j)
    (hg : Tendsto (fun j : ℕ => w j / √(j:ℝ)) atTop atTop) :
    IntervalBridgeLaw (profileLaw volume f) ∧
    CdfMeanLimit (profileLaw volume f) R ∧
    (δ < α+1/2 → CdfEmpiricalLimit (profileLaw volume f) R) ∧
    CodedMultiscale (profileLaw volume f) dyadicCode R (fun l => w l.length) ∧
    (δ ≤ α → CodedProjected (profileLaw volume f) dyadicCode R L (fun l => w l.length)) := by
  obtain ⟨s,B,hS,hB,hL,hk⟩ := hs.spec hδ
  have hd := dyadic_decay hδ
  have := hf.probability
  have hr := (hf.interval_regular ha hc hl hh ho).process hS.floor
  have hb := bridgeSupported_of_regular hr (dyadic_decay ha) hd (lt_min hc zero_lt_one)
    ((div_nonneg hh hc.le).trans (le_max_right _ _))
  exact ⟨hb.law (withDensity_absolutelyContinuous _ _),
    castillo_interval_cdf_mean ha hf hc hl hh ho hS.floor hd hp hR,
    fun h => castillo_interval_cdf_empirical ha hδ h hf hc hl hh ho hS hp hR,
    castillo_interval_multiscale ha hf hc hl hh ho hS.floor hd hp hR hw hg,
    fun h => interval_projected ha hf hc hl hh ho hS hd
      (rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg h)) hB hL hk hp hR hw hg⟩

end NonparametricBayes
