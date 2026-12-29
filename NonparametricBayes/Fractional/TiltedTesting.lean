/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.MisspecifiedCell
public import NonparametricBayes.Testing.WeightedTest

/-! # Uniform tests from misspecified testing entropy
GV (2017), Theorem 8.36, pp. 220–221. A cell consists of nonnegative
functions, not necessarily normalized densities under the true law.
The power can depend on the convex combination.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace NonparametricBayes
variable {X Θ : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
  {q : Θ → X → ℝ} {A : Set Θ} {b : ℝ}

/-- Strict version of the separation criterion, usable at any smaller
positive exponent than the one in (8.46). -/
def PowerSeparated (P : Measure X) (q : Θ → X → ℝ) (A : Set Θ) (b : ℝ) :=
  ∀ g ∈ convexHull ℝ (q '' A), ∃ t ∈ Ioo (0:ℝ) 1, (∫ x, (g x)^t ∂P) < b

def tiltedSample (P : Measure X) (q : Θ → X → ℝ) (n : ℕ) (θ : Θ) :=
  (sampleLaw P n).withDensity (fun x => ENNReal.ofReal (repeatedDensity n (q θ) x))

theorem repeated_integrable {f : X → ℝ} (h : Integrable f P) (n : ℕ) :
    Integrable (repeatedDensity n f) (sampleLaw P n) :=
  Integrable.fintype_prod_dep (f := fun _ : Fin n => f) (μ := fun _ => P) (fun _ => h)

theorem PowerSeparated.densityOverlap_le_pow (h : PowerSeparated P q A b)
    (hm : ∀ θ ∈ A, Measurable (q θ)) (hi : ∀ θ ∈ A, Integrable (q θ) P)
    (hn : ∀ θ ∈ A, ∀ x, 0 ≤ q θ x) (hb : 0 ≤ b)
    {n : ℕ} {f : (Fin n → X) → ℝ}
    (hf : f ∈ convexHull ℝ ((repeatedDensity n ∘ q) '' A)) :
    densityOverlap (sampleLaw P n) (fun _ => 1) f 1 1 ≤ b^n := by
  obtain ⟨J,hJ,w,z,hw,he,hz,rfl⟩ := mem_convexHull_iff_exists_fintype.mp hf
  choose g hg hq using hz
  have h1 : ∑ j, w j • z j = finiteBlend (repeatedDensity n ∘ (q ∘ g)) w := by
    funext x
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← hq,finiteBlend,Function.comp_apply]
  rw [h1]
  refine NonparametricBayes.densityOverlap_le_pow n (q := q ∘ g) (fun j => hi _ (hg j))
      (fun j => hm _ (hg j))
    (fun j => hn _ (hg j)) hb ?_ ⟨hw,he⟩
  intro u hu
  apply h
  refine mem_convexHull_of_exists_fintype u (q ∘ g) hu.1 hu.2
    (fun j => ⟨_,hg j,rfl⟩) ?_
  funext x
  simp [finiteBlend,Finset.sum_apply]

theorem testable_sampleLaw_of_limit (h : ∀ r > b, PowerSeparated P q A r)
    (hm : ∀ θ ∈ A, Measurable (q θ)) (hi : ∀ θ ∈ A, Integrable (q θ) P)
    (hn : ∀ θ ∈ A, ∀ x, 0 ≤ q θ x) (hb : 0 ≤ b) (n : ℕ) :
    Testable (sampleLaw P n) (tiltedSample P q n) A
      (ENNReal.ofReal (b^n)) (ENNReal.ofReal (b^n)) := by
  rcases A.eq_empty_or_nonempty with ha|⟨θ₀,hθ₀⟩
  · exact ⟨fun _ => 0,measurable_const,fun _ => zero_le,by simp,by simp [ha]⟩
  let S := (repeatedDensity n ∘ q) '' A
  have hI : ∀ f ∈ S, Integrable f (sampleLaw P n) := by
    rintro _ ⟨θ,hθ,rfl⟩
    exact repeated_integrable (hi θ hθ) n
  have hN (θ) (hθ : θ ∈ A) (x : Fin n → X) : 0 ≤ repeatedDensity n (q θ) x :=
    Finset.prod_nonneg fun _ _ => hn θ hθ _
  have hNN : ∀ f ∈ S, ∀ᵐ x ∂sampleLaw P n, 0 ≤ f x := by
    rintro _ ⟨θ,hθ,rfl⟩
    exact Eventually.of_forall (hN θ hθ)
  obtain ⟨φ,hφ,hu,ht⟩ := (densityRisk_threshold_iff (integrable_const (1:ℝ))
    (Eventually.of_forall fun _ => le_rfl) hI hNN zero_le_one zero_le_one).mpr
      (fun _ hf => by
        have hh : Tendsto (fun r : ℝ => r^n) (nhdsWithin b (Ioi b)) (nhds (b^n)) :=
          (continuous_id.pow n).continuousWithinAt
        refine ge_of_tendsto hh ?_
        filter_upwards [self_mem_nhdsWithin] with r hr
        exact (h r hr).densityOverlap_le_pow hm hi hn (hb.trans (le_of_lt hr)) hf)
  have hh (θ) (hθ : θ ∈ A) :
      (∫ x, φ x ∂sampleLaw P n) +
        (∫ x, (1-φ x)*repeatedDensity n (q θ) x ∂sampleLaw P n) ≤ b^n := by
    have hh' := ht _ ⟨θ,hθ,rfl⟩
    simpa only [densityRisk,one_mul,mul_one,Function.comp_apply] using hh'
  refine ⟨fun x => ENNReal.ofReal (φ x),hφ.ennreal_ofReal,fun x =>
    (ENNReal.ofReal_le_ofReal (hu x).2).trans_eq ENNReal.ofReal_one,?_,?_⟩
  · rw [test_expectation_eq hφ hu]
    exact ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_right
      (integral_nonneg fun x => mul_nonneg (test_complement_mem_Icc hu x).1 (hN θ₀ hθ₀ x))).trans
        (hh θ₀ hθ₀))
  intro θ hθ
  let f := repeatedDensity n (q θ)
  have hf : Measurable f := Finset.measurable_prod _ fun i _ =>
    (hm θ hθ).comp (measurable_pi_apply i)
  have hg : Measurable (fun x => 1-ENNReal.ofReal (φ x)) :=
    measurable_const.sub hφ.ennreal_ofReal
  have hj := integrable_test_mul (φ := fun x => 1-φ x)
    (measurable_const.sub hφ) (test_complement_mem_Icc hu) (repeated_integrable (hi θ hθ) n)
  rw [tiltedSample,lintegral_withDensity_eq_lintegral_mul _ hf.ennreal_ofReal hg]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_left
    (integral_nonneg fun x => (hu x).1)).trans (hh θ hθ)))
  rw [ofReal_integral_eq_lintegral_ofReal hj (.of_forall fun x =>
    mul_nonneg (test_complement_mem_Icc hu x).1 (hN θ hθ x))]
  refine lintegral_mono fun x => ?_
  rw [ENNReal.ofReal_mul (test_complement_mem_Icc hu x).1,ENNReal.ofReal_sub _ (hu x).1,
    ENNReal.ofReal_one,mul_comm]
  exact le_rfl

theorem PowerSeparated.testable_sampleLaw (h : PowerSeparated P q A b)
    (hm : ∀ θ ∈ A, Measurable (q θ)) (hi : ∀ θ ∈ A, Integrable (q θ) P)
    (hn : ∀ θ ∈ A, ∀ x, 0 ≤ q θ x) (hb : 0 ≤ b) (n : ℕ) :
    Testable (sampleLaw P n) (tiltedSample P q n) A
      (ENNReal.ofReal (b^n)) (ENNReal.ofReal (b^n)) := by
  refine testable_sampleLaw_of_limit ?_ hm hi hn hb n
  intro r hr g hg
  obtain ⟨t,ht,hu⟩ := h g hg
  exact ⟨t,ht,hu.trans hr⟩

end NonparametricBayes
