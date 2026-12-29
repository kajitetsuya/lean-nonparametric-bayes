/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.DualCoefficient

/-! # Local reproduction and uniform approximation
GV (2017), Lemma E.5, pp. 551–552. Local approximants need
only fit at the point and on the supports of its active duals.
No measurable choice of the local approximant is required.
-/
@[expose] public section
open MeasureTheory Set
namespace NonparametricBayes
variable {I X : Type*} [Fintype I] [MeasurableSpace X] {μ : Measure X}
    {B G : I → X → ℝ} {H T L ε : ℝ} {f : X → ℝ}

/-- Near almost every point, one linear combination of the basis approximates `f` within `ε` on
the supports of the active dual functions. -/
def LocalFit (μ : Measure X) (B G : I → X → ℝ) (f : X → ℝ) (ε : ℝ) : Prop :=
  ∀ᵐ x ∂μ, ∃ u : I → ℝ, |f x-basisSeries B u x| ≤ ε ∧
    ∀ i, B i x ≠ 0 → ∀ᵐ y ∂μ, G i y ≠ 0 → |f y-basisSeries B u y| ≤ ε

theorem UnityBasis.localFit_of_oscillation (hb : UnityBasis μ B) (he : 0 ≤ ε)
    (h : ∀ᵐ x ∂μ, ∀ i, B i x ≠ 0 → ∀ᵐ y ∂μ, G i y ≠ 0 → |f y-f x| ≤ ε) :
    LocalFit μ B G f ε := by
  filter_upwards [hb.2,h] with x hx hx'
  refine ⟨fun _ => f x,?_,?_⟩
  · simpa only [basisSeries,← Finset.mul_sum,hx.2,mul_one,sub_self,abs_zero] using he
  intro i hi
  filter_upwards [hb.2,hx' i hi] with y hy hy'
  simpa only [basisSeries,← Finset.mul_sum,hy.2,mul_one] using hy'

omit [MeasurableSpace X] in
theorem abs_basisSeries_le {x : X} (hn : ∀ i, 0 ≤ B i x) (hb : ∑ i, B i x = 1)
    {u v : I → ℝ} (h : ∀ i, B i x ≠ 0 → |u i-v i| ≤ L) :
    |basisSeries B u x-basisSeries B v x| ≤ L := by
  unfold basisSeries
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, L*B i x := Finset.sum_le_sum fun i _ => by
      by_cases hi : B i x = 0
      · simp [hi]
      rw [← sub_mul,abs_mul,abs_of_nonneg (hn i)]
      exact mul_le_mul_of_nonneg_right (h i hi) (hn i)
    _ = L := by rw [← Finset.mul_sum,hb,mul_one]

variable [IsFiniteMeasure μ]

theorem LocalizedFamily.integrable_mul (hg : LocalizedFamily μ G H T)
    (hf : Measurable f) (hl : ∀ᵐ x ∂μ, |f x| ≤ L) (i : I) :
    Integrable (fun x => G i x*f x) μ :=
  (hg.integrable i).mul_bdd hf.aestronglyMeasurable
    (hl.mono fun _ hx => by rwa [Real.norm_eq_abs])

theorem DualBasis.abs_dualCoefficient_sub_le (hd : DualBasis μ B G) (hb : UnityBasis μ B)
    (hg : LocalizedFamily μ G H T) (hf : Measurable f) (hl : ∀ᵐ x ∂μ, |f x| ≤ L)
    (he : 0 ≤ ε) {u : I → ℝ} {i : I}
    (h : ∀ᵐ y ∂μ, G i y ≠ 0 → |f y-basisSeries B u y| ≤ ε) :
    |dualCoefficient μ G f i-u i| ≤ T*ε := by
  obtain ⟨hi,hm⟩ := hd.integrable_basisSeries_and_integral_basisSeries_eq hb hg u i
  have hi' := hg.integrable_mul hf hl i
  have hu : Integrable (fun x => G i x*(f x-basisSeries B u x)) μ := by
    simp_rw [mul_sub]
    exact hi'.sub hi
  have ht := hg.abs_dualCoefficient_le i he hu h
  unfold dualCoefficient at ht
  simp_rw [mul_sub,integral_sub hi' hi,hm] at ht
  exact ht

theorem LocalFit.ae_abs_sub_basisSeries_le (h : LocalFit μ B G f ε) (hd : DualBasis μ B G)
    (hb : UnityBasis μ B) (hg : LocalizedFamily μ G H T)
    (hf : Measurable f) (hl : ∀ᵐ x ∂μ, |f x| ≤ L) (he : 0 ≤ ε) :
    ∀ᵐ x ∂μ, |f x-basisSeries B (dualCoefficient μ G f) x| ≤ (1+T)*ε := by
  filter_upwards [h,hb.2] with x hx hB
  obtain ⟨u,ha,hu⟩ := hx
  have ht := abs_basisSeries_le (u := dualCoefficient μ G f) (v := u) hB.1 hB.2
    (fun i hi => hd.abs_dualCoefficient_sub_le hb hg hf hl he (hu i hi))
  rw [abs_sub_comm] at ht
  exact (abs_sub_le _ (basisSeries B u x) _).trans ((add_le_add ha ht).trans_eq (by ring))

end NonparametricBayes
