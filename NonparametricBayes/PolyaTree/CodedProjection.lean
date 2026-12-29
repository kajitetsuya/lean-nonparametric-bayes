/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.ProjectedField
public import NonparametricBayes.PolyaTree.IntervalMultiscale

/-! # Projected empirical centers under generating codes
Castillo (2017), Theorem 3, p. 2081. At any admissible cutoff,
center the posterior via sample averages of the coded Haar
functions. The statement is invariant under posterior versions.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology unitInterval
namespace NonparametricBayes

variable {X : Type*} [mX : MeasurableSpace X] {code : X → ℕ → Bool}
    {P : Measure X} [IsProbabilityMeasure P] {a : ℕ → ℝ≥0} {s : ℕ → ℝ}
    {b d c C A B : ℝ} {L : ℕ → ℕ}
    {π : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure π]

/-- The posterior fluctuation field, read through a binary code and centered at the empirical
measure projected at depth `L n`, converges to the Haar field of the bridge in the space weighted
by `w`, in outer probability. -/
def CodedProjected (P : Measure X) (code : X → ℕ → Bool)
    (R : ∀ n : ℕ, Kernel (Fin n → X) (ProbabilityMeasure X))
    (L : ℕ → ℕ) (w : List Bool → ℝ) :=
  ∀ δ : ℝ, 0 < δ → Tendsto (fun n => sampleLaw P n
    {x | projectedSeparated (P.map code) w δ (L n) (sampleCode code n x)
      ((R n x).map (lawCode code))}) atTop (𝓝 0)

theorem coded_projected (h : ProcessRegular (P.map code) a b d c C)
    (hs : ShapeProfile a d A s)
    (hb : b ∈ Ioo (0:ℝ) 1) (hbd : b ≤ d) (hd : d ∈ Ioo (0:ℝ) 1)
    (hc : 0 < c) (hC : 0 ≤ C) (hB : 0 < B)
    (hL : Tendsto L atTop atTop) (hk : ∀ᶠ n in atTop, ProfileCut d s B n (L n))
    (hm : Measurable code) (hg : mX = MeasurableSpace.pi.comap code)
    (hπ : π.map (lawCode code) = binaryLawPrior a)
    {R : ∀ n : ℕ, Kernel (Fin n → X) (ProbabilityMeasure X)} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior π (sampleIID X n) (R n))
    {w : List Bool → ℝ} (hw : ∀ l, 0 < w l) (hr : WeightedNull w haarEnvelope) :
    CodedProjected P code R L w := by
  have ht : IsProbabilityMeasure (P.map code) :=
    ⟨by rw [Measure.map_apply hm .univ,preimage_univ,measure_univ]⟩
  intro δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h.tendsto_measure_sampleLaw_setOf_projectedSeparated hs hb hbd hd hc hC hB hL hk hw hr hδ)
      (fun _ => bot_le) ?_
  intro n
  have he := coded_posterior_eq (h.positive_shape hc) (h.summable hd hc) hm hg hπ
    (h.absolutelyContinuous_uniformPaths hb hC) (hR n)
  have hf := measurePreserving_sampleCode P hm n
  dsimp only
  rw [← hf.map_eq]
  refine (measure_mono_ae ?_).trans (Measure.le_map_apply hf.measurable.aemeasurable _)
  filter_upwards [he] with x hx hx'
  rw [hx] at hx'
  exact hx'

theorem ShapeProfile.shapeFloor_floor (h : ShapeProfile a d A s) : ShapeFloor a d := by
  intro j
  have he := pow_le_pow_left₀ zero_le_one ((h.2.2 j).1.trans (h.2.2 j).2.2.1) 2
  rwa [one_pow,mul_pow,Real.sq_sqrt (NNReal.coe_nonneg _)] at he

theorem codedProjected_interval {α c₀ H : ℝ} (ha : 0 < α)
    {f : I → ℝ} (hf : IsUnitDensity volume f) (hc : 0 < c₀) (hl : ∀ x, c₀ ≤ f x)
    (hh : 0 ≤ H) (ho : ∀ x y, |f y-f x| ≤ H*dist x y^α)
    (hs : ShapeProfile a d A s) (hd : d ∈ Ioo (0:ℝ) 1) (hbd : (2:ℝ)^(-α) ≤ d)
    (hB : 0 < B) (hL : Tendsto L atTop atTop) (hk : ∀ᶠ n in atTop, ProfileCut d s B n (L n))
    {prior : Measure (ProbabilityMeasure I)} [IsProbabilityMeasure prior]
    (hp : prior.map (lawCode dyadicCode) = binaryLawPrior a)
    {R : ∀ n : ℕ, Kernel (Fin n → I) (ProbabilityMeasure I)} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior prior (sampleIID I n) (R n))
    {w : ℕ → ℝ} (hw : ∀ j, 0 < w j)
    (hg : Tendsto (fun j : ℕ => w j / Real.sqrt (j:ℝ)) atTop atTop) :
    CodedProjected (profileLaw volume f) dyadicCode R L (fun l => w l.length) := by
  have := hf.isProbabilityMeasure_profileLaw
  have h :=
      (hf.regularPathTruth_map_dyadicCode ha hc hl hh ho).processRegular_two_rpow
        hs.shapeFloor_floor
  exact coded_projected h hs (dyadic_decay_mem_Ioo ha) hbd hd (lt_min hc zero_lt_one)
    ((div_nonneg hh hc.le).trans (le_max_right _ _)) hB hL hk
    measurableEmbedding_dyadicCode.measurable measurableEmbedding_dyadicCode.comap_eq.symm hp hR
    (fun _ => hw _) (weightedNull_of_growth hw hg)

end NonparametricBayes
