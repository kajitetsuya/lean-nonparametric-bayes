/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.PowerSeparation
public import NonparametricBayes.Testing.ProductMinimax
public import NonparametricBayes.Testing.IID

/-! # Testing entropy on an arbitrary family of tilted densities
GV (2017), (8.46) and Theorem 8.36, pp. 220–221. Only finite
mixtures of the cell enter the proof. A different common exponent
may be used for each joint mixture.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace NonparametricBayes
variable {J X : Type*} [Fintype J] [MeasurableSpace X]
    {P : Measure X} [IsProbabilityMeasure P] {q : J → X → ℝ}

/-- A bound for the full marginal convex hull of a finite family
of likelihood functions. -/
theorem blendPower_hull_le (hi : ∀ j, Integrable (q j) P)
    (hn : ∀ j x, 0 ≤ q j x) {t b : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (h : ∀ w ∈ mixWeights J, blendPower P q w t < b)
    {f : X → ℝ} (hf : f ∈ convexHull ℝ (range q)) :
    powerIntegral P (fun _ => 1) f (1-t) t ≤ ENNReal.ofReal b := by
  classical
  let T := {g | ∃ w ∈ mixWeights J, g = finiteBlend q w}
  have hc : Convex ℝ T := by
    rintro _ ⟨w,hw,rfl⟩ _ ⟨z,hz,rfl⟩ a b ha hb he
    refine ⟨_,mixWeights_convex J hw hz ha hb he,?_⟩
    funext x
    simp [finiteBlend,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
  have hm : range q ⊆ T := by
    rintro _ ⟨j,rfl⟩
    refine ⟨fun i => if i = j then 1 else 0,⟨fun i => by dsimp; split <;> simp,by simp⟩,?_⟩
    funext x
    simp [finiteBlend]
  obtain ⟨w,hw,rfl⟩ := convexHull_min hm hc hf
  simp only [powerIntegral,Real.one_rpow,ENNReal.ofReal_one,one_mul]
  rw [← ofReal_integral_eq_lintegral_ofReal (blendPower_integrable hi hn hw ht)
    (Eventually.of_forall fun x => Real.rpow_nonneg (finiteBlend_nonneg hn hw x) t)]
  exact ENNReal.ofReal_le_ofReal (h w hw).le

def repeatedDensity (n : ℕ) (f : X → ℝ) (x : Fin n → X) := ∏ i, f (x i)

theorem densityOverlap_le_pow (n : ℕ) (hi : ∀ j, Integrable (q j) P)
    (hm : ∀ j, Measurable (q j)) (hn : ∀ j x, 0 ≤ q j x)
    {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ w ∈ mixWeights J, ∃ t ∈ Ioo (0:ℝ) 1, blendPower P q w t < b)
    {w : J → ℝ} (hw : w ∈ mixWeights J) :
    densityOverlap (sampleLaw P n) (fun _ => 1) (finiteBlend (repeatedDensity n ∘ q) w) 1 1 ≤ b^n := by
  obtain ⟨t,ht,hu⟩ := exists_common_mixture_order hi hn ⟨w,hw⟩ h
  let Q := fun j (_ : Fin n) => q j
  let F := finiteBlend (repeatedDensity n ∘ q) w
  have hh := powerIntegral_product_le (q := Q) (p := fun _ _ => 1) (a := 1-t) (b := t)
    (U := fun _ => ENNReal.ofReal b) (fun _ : Fin n => P) (fun _ => measurable_const)
    (fun j _ => hm j) (fun _ _ => zero_le_one) (fun j _ => hn j)
    (fun _ v hv => powerIntegral_weighted_le (S := range q) (fun j => mem_range_self j) hn hv ht.1
      (fun _ hf => blendPower_hull_le hi hn ht hu hf)) w hw.1
  have hP : powerIntegral (sampleLaw P n) (fun _ => 1) F (1-t) t ≤ ENNReal.ofReal (b^n) := by
    simpa only [hw.2,Real.one_rpow,ENNReal.ofReal_one,one_mul,Finset.prod_const_one,
      Finset.prod_const,Finset.card_univ,Fintype.card_fin,ENNReal.ofReal_pow hb] using! hh
  have hI : Integrable F (sampleLaw P n) := by
    exact integrable_finsetSum _ fun j _ =>
      (Integrable.fintype_prod_dep (μ := fun _ : Fin n => P) (f := fun _ => q j)
        (fun _ => hi j)).const_mul (w j)
  have hN (x) : 0 ≤ F x :=
    finiteBlend_nonneg (q := repeatedDensity n ∘ q) (fun j y =>
      Finset.prod_nonneg (s := Finset.univ) (f := fun i => q j (y i)) fun i _ => hn j (y i)) hw x
  have hr := powerIntegral_real_le (integrable_const (1:ℝ)) hI
    (fun _ => zero_le_one) (Eventually.of_forall hN) (pow_nonneg hb n) hP
  have hg := densityOverlap_le (integrable_const (μ := sampleLaw P n) (1:ℝ)) hI
    (Eventually.of_forall fun _ => zero_le_one) (Eventually.of_forall hN)
    zero_le_one zero_le_one (show 1-t ∈ Ioo (0:ℝ) 1 by constructor <;> linarith [ht.1,ht.2])
  simp only [Real.one_rpow,one_mul,geometricKernel_eq zero_le_one (hN _)
    (show 1-t ∈ Ioo (0:ℝ) 1 by constructor <;> linarith [ht.1,ht.2]),sub_sub_cancel] at hg
  simp only [Real.one_rpow,one_mul] at hr
  exact hg.trans hr

end NonparametricBayes
