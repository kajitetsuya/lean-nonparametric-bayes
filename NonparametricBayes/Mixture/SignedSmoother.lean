/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.Extrapolation
public import NonparametricBayes.Mixture.TrimSmoothing

/-! # A finite extrapolation theorem for probability mixtures
GV (2017), Lemmas 9.10–9.11, pp. 242–244. Positive pilot inputs
can be combined with signed weights before applying a common
smoothing kernel. Moment cancellation occurs on the output side.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Real
open scoped ENNReal
namespace NonparametricBayes
open Hellinger
variable {I X Y : Type*} [Fintype I] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {k : X → Y → ℝ}

def signedSeries (w : I → ℝ) (f : I → X → ℝ) (x : X) : ℝ := ∑ i, w i*f i x

theorem signedSeries_measurable (w : I → ℝ) {f : I → X → ℝ}
    (hf : ∀ i, Measurable (f i)) : Measurable (signedSeries w f) :=
  Finset.measurable_sum Finset.univ fun i _ => (measurable_const (a := w i)).mul (hf i)

theorem signedSeries_integrable (w : I → ℝ) {f : I → X → ℝ}
    (hf : ∀ i, Integrable (f i) μ) : Integrable (signedSeries w f) μ :=
  integrable_finsetSum _ fun i _ => (hf i).const_mul (w i)

variable [SFinite μ] [SigmaFinite ν]

theorem SmoothingDensity.smoothProfile_ae_eq_signedSeries (h : SmoothingDensity ν k) (w : I → ℝ)
    {f : I → X → ℝ} (hf : ∀ i, IsUnitDensity μ (f i)) :
    smoothProfile μ k (signedSeries w f) =ᵐ[ν] signedSeries w (fun i => smoothProfile μ k (f i)) := by
  have hi : ∀ᵐ y ∂ν, ∀ i, Integrable (fun x => f i x*k x y) μ :=
    ae_all_iff.mpr fun i => (h.integrable_joint (hf i).1 (hf i).2.2.1).prod_left_ae
  filter_upwards [hi] with y hy
  simp only [smoothProfile,signedSeries,Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum _ fun i _ => (hy i).const_mul (w i)]
  simp only [integral_const_mul]

variable {m : ℕ} {v w : Fin (m+1) → ℝ}

theorem Extrapolates.ae_abs_smoothProfile_sub_le (hw : Extrapolates m v w)
    (h : SmoothingDensity ν k) {f : Fin (m+1) → X → ℝ}
    (hf : ∀ i, IsUnitDensity μ (f i)) (s : ℝ) (p L : Y → ℝ)
    (he : ∀ᵐ y ∂ν, ∃ a : Fin (m+1) → ℝ, a 0 = p y ∧ ∀ i,
      |smoothProfile μ k (f i) y-∑ j, a j*(s*v i)^j.val| ≤ L y) :
    ∀ᵐ y ∂ν, |smoothProfile μ k (signedSeries w f) y-p y| ≤ (∑ i, |w i|)*L y := by
  filter_upwards [h.smoothProfile_ae_eq_signedSeries w hf,he] with y hy hy'
  obtain ⟨a,ha,he⟩ := hy'
  rw [hy,← ha,Finset.sum_mul]
  exact hw.error_le a (fun i => smoothProfile μ k (f i) y) s he

theorem Extrapolates.exists_trim (hw : Extrapolates m v w) (h : SmoothingDensity ν k)
    {f : Fin (m+1) → X → ℝ} (hf : ∀ i, IsUnitDensity μ (f i))
    {u d : X → ℝ} {p L e : Y → ℝ} {E : Set X} (hu : IsUnitDensity μ u)
    (hp : IsUnitDensity ν p) (hE : MeasurableSet E) (hd : Measurable d)
    (hi : Integrable d μ) (s : ℝ)
    (hb : ∀ᵐ x ∂μ, 0 ≤ d x ∧ ∀ i, |f i x-u x| ≤ u x/(2*(1+∑ j, |w j|))+d x)
    (hm : (1+∑ i, |w i|)*(∫ x, d x ∂μ)+2*(∫ x in Eᶜ, u x ∂μ) < 1/2)
    (hpoly : ∀ᵐ y ∂ν, ∃ a : Fin (m+1) → ℝ, a 0 = p y ∧ ∀ i,
      |smoothProfile μ k (f i) y-∑ j, a j*(s*v i)^j.val| ≤ L y)
    (he : Integrable e ν)
    (ha : ∀ᵐ y ∂ν, 0 ≤ e y ∧
      (0 < p y → ((∑ i, |w i|)*L y)^2 ≤ p y*e y) ∧
      (p y = 0 → (∑ i, |w i|)*L y ≤ e y)) :
    ∃ q : X → ℝ, IsUnitDensity μ q ∧ (∀ x ∉ E, q x = 0) ∧
      hellingerSq (profileLaw ν p) (profileLaw ν (smoothProfile μ k q)) ≤
        ENNReal.ofReal (4*((∫ y, e y ∂ν)+(1+∑ i, |w i|)*(∫ x, d x ∂μ)+
          2*(∫ x in Eᶜ, u x ∂μ))) := by
  let W := 1+∑ i, |w i|
  have hi' := hi.const_mul W
  have hm' : (∫ x, W*d x ∂μ)+2*(∫ x in Eᶜ, u x ∂μ) < 1/2 := by
    rw [integral_const_mul];exact hm
  have ht : ∀ᵐ x ∂μ, 0 ≤ W*d x ∧ |signedSeries w f x-u x| ≤ u x/2+W*d x := by
    filter_upwards [hb,hu.2.1] with x hx hx'
    exact ⟨mul_nonneg (by unfold W;positivity) hx.1,hw.relative_le hx.1 hx.2 hx'⟩
  have ha' := hw.ae_abs_smoothProfile_sub_le h hf s p L hpoly
  have hh : ∀ᵐ y ∂ν, 0 ≤ e y ∧
      (0 < p y → (p y-smoothProfile μ k (signedSeries w f) y)^2 ≤ p y*e y) ∧
      (p y = 0 → smoothProfile μ k (signedSeries w f) y ≤ e y) := by
    filter_upwards [ha,ha'] with y hy hy'
    refine ⟨hy.1,fun h₀ => ?_,fun h₀ => ?_⟩
    · rw [sub_sq_comm,← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) hy' 2).trans (hy.2.1 h₀)
    linarith [hy.2.2 h₀,(le_abs_self _).trans hy']
  simpa only [Pi.mul_apply,integral_const_mul,W] using h.exists_trim hu hp hE
    (signedSeries_measurable w fun i => (hf i).1)
    (signedSeries_integrable w fun i => (hf i).2.2.1) (measurable_const.mul hd) hi' ht hm' he hh

end NonparametricBayes
