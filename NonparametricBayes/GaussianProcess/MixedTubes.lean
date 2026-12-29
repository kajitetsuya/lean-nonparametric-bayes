/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.GaussianSieve

/-! # Gaussian mixtures on arbitrary parameter spaces
GV (2017), Theorem 11.57, pp. 345–348. Split the scale region
used to lower-bound prior mass from the one used for covering.
Open tubes make their union measurable without a measurable
selection of covariance directions.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real Metric
open scoped ENNReal
namespace NonparametricBayes

section
variable {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    {ν : Measure A} [IsProbabilityMeasure ν] {K : Kernel A X} [IsMarkovKernel K]
    {G : Set A} {S : Set X}

omit [IsProbabilityMeasure ν] [IsMarkovKernel K] in
theorem le_mixture (hg : MeasurableSet G) (hs : MeasurableSet S)
    {u : ℝ≥0∞} (h : ∀ a ∈ G, u ≤ K a S) :
    u * ν G ≤ (K ∘ₘ ν) S := by
  rw [Measure.bind_apply hs K.aemeasurable,← setLIntegral_const]
  exact (setLIntegral_mono' hg h).trans (setLIntegral_le_lintegral _ _)

theorem mixture_le (hg : MeasurableSet G) (hs : MeasurableSet S)
    {u : ℝ≥0∞} (h : ∀ a ∈ G, K a S ≤ u) :
    (K ∘ₘ ν) S ≤ u + ν Gᶜ := by
  rw [Measure.bind_apply hs K.aemeasurable,← lintegral_add_compl _ hg]
  apply add_le_add
  · refine le_trans (setLIntegral_mono' hg h) ?_
    rw [setLIntegral_const]
    exact (mul_le_mul' le_rfl prob_le_one).trans_eq (mul_one _)
  refine (setLIntegral_mono' (g := fun _ => 1) hg.compl (fun _ _ => prob_le_one)).trans ?_
  rw [setLIntegral_const,one_mul]

end

variable {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {ν : Measure A} [IsProbabilityMeasure ν] {K : Kernel A E} [IsMarkovKernel K]
    {H G : Set A} {w : E} {r s t M : ℝ}

def mixedBody (K : Kernel A E) (G : Set A) (M : ℝ) :=
  ⋃ a ∈ G, shiftBody (K a) M

def mixedTube (K : Kernel A E) (G : Set A) (M r : ℝ) :=
  ⋃ a ∈ G, covarianceTube (K a) M r

omit [CompleteSpace E] [SecondCountableTopology E] [IsMarkovKernel K] in
theorem mixedTube_open (K : Kernel A E) (G : Set A) (M r : ℝ) :
    IsOpen (mixedTube K G M r) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_covarianceTube _ _ _

omit [CompleteSpace E] [SecondCountableTopology E] [IsMarkovKernel K] in
theorem coe_le_mixedTube_and_strictNet_mixedTube {F : Finset E} (hr : 0 < r)
    (hf : (F : Set E) ⊆ mixedBody K G M)
    (h : StrictNet (mixedBody K G M) dist s F) :
    (F : Set E) ⊆ mixedTube K G M r ∧ StrictNet (mixedTube K G M r) dist (s+r) F := by
  constructor
  · intro x hx
    obtain ⟨a,ha,hy⟩ := mem_iUnion₂.mp (hf hx)
    exact mem_iUnion₂.mpr ⟨a,ha,mem_iUnion₂.mpr ⟨x,hy,mem_ball_self hr⟩⟩
  intro x hx
  obtain ⟨a,ha,hy⟩ := mem_iUnion₂.mp hx
  obtain ⟨y,hy',hd⟩ := mem_iUnion₂.mp hy
  obtain ⟨z,hz,ht⟩ := h y (mem_iUnion₂.mpr ⟨a,ha,hy'⟩)
  exact ⟨z,hz,by linarith [dist_triangle z y x,mem_ball.mp hd,dist_comm x y]⟩

omit [IsProbabilityMeasure ν] [IsMarkovKernel K] in
theorem mixed_witness_le (hh : MeasurableSet H) (hr : 0 < r)
    {d b : ℝ} (hv : ENNReal.ofReal (exp (-d)) ≤ ν H)
    (h : ∀ a ∈ H, IsGaussian (K a) ∧ (∫ y, y ∂K a) = 0 ∧ w ∈ (K a).support ∧
      gaussianConcentration (K a) w r ≤ b) :
    ENNReal.ofReal (exp (-(b+d))) ≤ (K ∘ₘ ν) (ball w (2*r)) := by
  rw [neg_add,exp_add,ENNReal.ofReal_mul (exp_pos _).le]
  refine (mul_le_mul' le_rfl hv).trans (le_mixture hh measurableSet_ball ?_)
  intro a ha
  obtain ⟨hg,hc,hw,hb⟩ := h a ha
  exact (gaussian_concentration_mass hc hw hr hb).2

theorem mixed_escape_le (ν : Measure A) [IsProbabilityMeasure ν] (hg : MeasurableSet G)
    (hr : 0 < r) (hm : 0 < M)
    (h : ∀ a ∈ G, IsGaussian (K a) ∧ (∫ y, y ∂K a) = 0 ∧
      ENNReal.ofReal (exp (-t)) ≤ K a (ball 0 r)) :
    (K ∘ₘ ν) (mixedTube K G M r)ᶜ ≤ ENNReal.ofReal (exp (t-M^2/5)) + ν Gᶜ := by
  refine mixture_le hg (mixedTube_open _ _ _ _).measurableSet.compl ?_
  intro a ha
  obtain ⟨ha',hc,ht⟩ := h a ha
  refine (measure_mono (compl_subset_compl.mpr ?_)).trans
      (measure_compl_covarianceTube_le hc hm hr ht)
  exact subset_iUnion₂_of_subset a ha (Subset.refl _)

end NonparametricBayes
