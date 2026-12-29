/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.EmpiricalCdfTests
public import NonparametricBayes.PolyaTree.PublishedProfiles
public import NonparametricBayes.PolyaTree.BridgeCovariance

/-! # Posterior distribution functions centered at the empirical CDF
Castillo (2017), Theorem 2, second conclusion, p. 2079. A
second update on the same observations is used only for
bounding the empirical centering error. The actual posterior
can be any version for a prior with the stated coded law.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped unitInterval NNReal Topology
namespace NonparametricBayes

/-- The posterior law of the cdf, centered at the empirical cdf and scaled, converges to the
bridge of `P` in outer probability. -/
def CdfEmpiricalLimit (P : Measure I) (R : ∀ n : ℕ, Kernel (Fin n → I) IntervalLaw) :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n => sampleLaw P n
    {x | empiricalCdfSeparated P x (R n x) ε}) atTop (𝓝 0)

theorem CdfMeanLimit.cdfEmpiricalLimit_recenter {P : Measure I}
    {R : ∀ n : ℕ, Kernel (Fin n → I) IntervalLaw} [∀ n, IsMarkovKernel (R n)]
    (h : CdfMeanLimit P R)
    (hs : ∀ n, 0 < n → ∀ᵐ x ∂sampleLaw P n, CdfSupported n (R n x))
    (hc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => sampleLaw P n
      {x | ¬ CdfCenterClose x (R n x) ε}) atTop (𝓝 0)) :
    CdfEmpiricalLimit P R := by
  intro ε he
  have ht := (hc _ (half_pos he)).add (h _ (half_pos he))
  rw [zero_add] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [hs n hn] with x hx hsep
  by_cases hclose : CdfCenterClose x (R n x) (ε/2)
  · exact Or.inr (hx.cdfSeparated_shift_separation he hclose hsep)
  exact Or.inl hclose

theorem cdfEmpiricalLimit_two_power {P : Measure I} [IsProbabilityMeasure P]
    {α δ c C : ℝ} (ha : 0 < α) (hδ : 0 < δ) (hsmall : δ < α+1/2)
    (hc : 0 < c) (hC : 0 ≤ C)
    (h : RegularPathTruth (P.map dyadicCode) α c C)
    {a : ℕ → ℝ≥0} {A : ℝ} (hA : 0 ≤ A)
    (hl : ShapeFloor a ((2:ℝ)^(-δ))) (hu : ShapeCeiling a ((2:ℝ)^(-δ)) A)
    {prior : Measure IntervalLaw} [IsProbabilityMeasure prior]
    (hp : prior.map toPaths = binaryLawPrior a)
    {R : ∀ n : ℕ, Kernel (Fin n → I) IntervalLaw} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior prior (sampleIID I n) (R n)) :
    CdfEmpiricalLimit P R := by
  let η := min δ (1/4)
  have hη : 0 < η := lt_min hδ (by norm_num)
  have hη' : η < (0:ℝ)+1/2 := (min_le_right _ _).trans_lt (by norm_num)
  have hf : 1 < √2*(2:ℝ)^(-η) := by simpa using cdf_exponent_lt hη'
  have he := dyadic_decay_mem_Ioo hη
  have hd := dyadic_decay_mem_Ioo hδ
  have hb := dyadic_decay_mem_Ioo ha
  have hde : (2:ℝ)^(-δ) ≤ (2:ℝ)^(-η) :=
    rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (min_le_left _ _))
  have h₁ := h.processRegular_two_rpow hl
  have h₂ := h.processRegular_two_rpow (shapeFloor_geometricShape hη)
  have h₃ := geometricShape_profile hη
  have hc' := lt_min hc zero_lt_one
  refine (cdf_mean_limit h₁ hb hd hc' hC hp hR).cdfEmpiricalLimit_recenter
    (fun n hn => cdfSupported_ae h₁ hb hd hc' hC hp (hR n) hn) ?_
  intro ε hε
  exact tendsto_two_grid_sampling h₁ h₂ hu (h₃.shapeCeiling_ceiling hd.1 hde)
      (h₃.shapeCeiling_ceiling he.1 le_rfl)
    hb hd he (cdf_exponent_lt hsmall) hf hc' hC hA h₃.2.1.le
    (tendsto_pureDepth hδ) (tendsto_pureDepth hη) (eventually_scaleBracket_two_rpow hδ)
    (eventually_scaleBracket_two_rpow hη) hp hR hε

theorem cdfEmpiricalLimit_profileLaw {α δ c H : ℝ} (ha : 0 < α)
    (hδ : 0 < δ) (hsmall : δ < α+1/2)
    {f : I → ℝ} (hf : IsUnitDensity volume f) (hc : 0 < c) (hl : ∀ x, c ≤ f x)
    (hh : 0 ≤ H) (ho : ∀ x y, |f y-f x| ≤ H*dist x y^α)
    {a : ℕ → ℝ≥0} {s : ℕ → ℝ} {A : ℝ}
    (hs : ShapeProfile a ((2:ℝ)^(-δ)) A s)
    {prior : Measure IntervalLaw} [IsProbabilityMeasure prior]
    (hp : prior.map toPaths = binaryLawPrior a)
    {R : ∀ n : ℕ, Kernel (Fin n → I) IntervalLaw} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior prior (sampleIID I n) (R n)) :
    CdfEmpiricalLimit (profileLaw volume f) R := by
  have := hf.isProbabilityMeasure_profileLaw
  exact cdfEmpiricalLimit_two_power ha hδ hsmall hc ((div_nonneg hh hc.le).trans (le_max_right _ _))
    (hf.regularPathTruth_map_dyadicCode ha hc hl hh ho) hs.2.1.le hs.shapeFloor_floor
    (hs.shapeCeiling_ceiling (dyadic_decay_mem_Ioo hδ).1 le_rfl) hp hR

end NonparametricBayes
