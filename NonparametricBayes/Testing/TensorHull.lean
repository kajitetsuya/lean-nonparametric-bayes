/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.ProductPower
public import NonparametricBayes.Mixture.SigmaProduct
public import NonparametricBayes.Testing.DominatedMinimax

/-! # Mixed product laws and convex-hull Hellinger bounds
GV (2017), Lemma D.6, p. 539. A common finite mixture index can
couple all coordinates. No claim that the mixture is a product is needed.
-/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal
namespace NonparametricBayes

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

def tensorDensities (S : ∀ i, Set (X i → ℝ)) : Set ((∀ i, X i) → ℝ) :=
  (fun q x => ∏ i, q i (x i)) '' Set.pi univ S

theorem powerIntegral_le_prod (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    {p : ∀ i, X i → ℝ} {S : ∀ i, Set (X i → ℝ)}
    {a b : ℝ} (hb : 0 < b) {U : ι → ℝ≥0∞}
    (hp : ∀ i, Measurable (p i)) (hn : ∀ i x, 0 ≤ p i x)
    (hq : ∀ i, ∀ q ∈ S i, Measurable q) (hk : ∀ i, ∀ q ∈ S i, ∀ x, 0 ≤ q x)
    (h : ∀ i, ∀ g ∈ convexHull ℝ (S i), powerIntegral (μ i) (p i) g a b ≤ U i)
    {f : (∀ i, X i) → ℝ} (hf : f ∈ convexHull ℝ (tensorDensities S)) :
    powerIntegral (Measure.pi μ) (fun x => ∏ i, p i (x i)) f a b ≤ ∏ i, U i := by
  obtain ⟨J,hJ,w,z,hw,he,hz,rfl⟩ := mem_convexHull_iff_exists_fintype.mp hf
  unfold tensorDensities at hz
  choose q hQ hZ using hz
  have hmem (j : J) (i : ι) : q j i ∈ S i := hQ j i (mem_univ i)
  have hj (j : J) (i : ι) (x : X i) : 0 ≤ q j i x := hk i _ (hmem j i) x
  have heq : ∑ j, w j • z j = fun x => ∑ j, w j * ∏ i, q j i (x i) := by
    funext x
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← hZ]
  rw [heq]
  have hh := powerIntegral_product_le (q := q) μ hp (fun j i => hq i _ (hmem j i)) hn hj
    (fun i v hv => powerIntegral_weighted_le (fun j => hmem j i) (fun j => hj j i) hv hb (h i)) w hw
  simpa only [he,Real.one_rpow,ENNReal.ofReal_one,one_mul] using hh

/-- Products of coordinate laws. The alternatives need not be probabilities. -/
def tensorLaws (S : ∀ i, Set (Measure (X i))) : Set (Measure (∀ i, X i)) :=
  Measure.pi '' Set.pi univ S

theorem riskDensity_ae_eq_prod (μ P : ∀ i, Measure (X i))
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (P i)] (h : ∀ i, P i ≪ μ i) :
    riskDensity (Measure.pi μ) (Measure.pi P) =ᵐ[Measure.pi μ]
      fun x => ∏ i, riskDensity (μ i) (P i) (x i) := by
  filter_upwards [rnDeriv_pi_sigma_ae_eq h] with x hx
  simp only [riskDensity,hx,ENNReal.toReal_prod]

theorem convexHull_congr_ae {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {S T : Set (Y → ℝ)} (h : ∀ f ∈ S, ∃ g ∈ T, f =ᵐ[ν] g)
    {f : Y → ℝ} (hf : f ∈ convexHull ℝ S) : ∃ g ∈ convexHull ℝ T, f =ᵐ[ν] g := by
  suffices convexHull ℝ S ⊆ {f | ∃ g ∈ convexHull ℝ T, f =ᵐ[ν] g} from this hf
  apply convexHull_min
  · intro f hF
    obtain ⟨g,hg,he⟩ := h f hF
    exact ⟨g,subset_convexHull _ _ hg,he⟩
  rintro f ⟨g,hg,he⟩ f' ⟨g',hg',he'⟩ a b ha hb hab
  refine ⟨_,(convex_convexHull _ _) hg hg' ha hb hab,?_⟩
  filter_upwards [he,he'] with x hx hx'
  simp only [Pi.add_apply,Pi.smul_apply,hx,hx']

theorem tensor_hull_bound (μ P : ∀ i, Measure (X i))
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (P i)] (hp : ∀ i, P i ≪ μ i)
    {S : ∀ i, Set (Measure (X i))} (hf : ∀ i, ∀ Q ∈ S i, SigmaFinite Q)
    (hq : ∀ i, ∀ Q ∈ S i, Q ≪ μ i)
    {a b : ℝ} (hb : 0 < b) {U : ι → ℝ≥0∞}
    (h : ∀ i, ∀ g ∈ convexHull ℝ (riskDensity (μ i) '' S i),
      powerIntegral (μ i) (riskDensity (μ i) (P i)) g a b ≤ U i)
    {f : (∀ i, X i) → ℝ}
    (hc : f ∈ convexHull ℝ (riskDensity (Measure.pi μ) '' tensorLaws S)) :
    powerIntegral (Measure.pi μ) (riskDensity (Measure.pi μ) (Measure.pi P)) f a b ≤
      ∏ i, U i := by
  let D := fun i => riskDensity (μ i) '' S i
  have hd : ∀ g ∈ riskDensity (Measure.pi μ) '' tensorLaws S,
      ∃ r ∈ tensorDensities D, g =ᵐ[Measure.pi μ] r := by
    rintro _ ⟨_,⟨Q,hQ,rfl⟩,rfl⟩
    have hm (i) := hQ i (mem_univ i)
    have : ∀ i, SigmaFinite (Q i) := fun i => hf i _ (hm i)
    exact ⟨_,⟨fun i => riskDensity (μ i) (Q i),fun i _ => ⟨Q i,hm i,rfl⟩,rfl⟩,
      riskDensity_ae_eq_prod μ Q (fun i => hq i _ (hm i))⟩
  obtain ⟨g,hg,he⟩ := convexHull_congr_ae hd hc
  have hm (i) (q) (hq' : q ∈ D i) : Measurable q := by
    obtain ⟨Q,_,rfl⟩ := hq'
    exact (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hn : ∀ i, ∀ q ∈ D i, ∀ x, 0 ≤ q x := by
    rintro i _ ⟨Q,_,rfl⟩ x
    exact ENNReal.toReal_nonneg
  have ht := powerIntegral_le_prod μ hb (fun i =>
    (Measure.measurable_rnDeriv (P i) (μ i)).ennreal_toReal)
    (fun _ _ => ENNReal.toReal_nonneg) hm hn h hg
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) ht
  filter_upwards [he,riskDensity_ae_eq_prod μ P hp] with x hx hx'
  simp only [riskDensity] at hx'
  simp only [hx,hx',riskDensity]

end NonparametricBayes
