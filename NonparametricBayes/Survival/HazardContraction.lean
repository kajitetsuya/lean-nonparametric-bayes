/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.HazardSupremum

/-! # The iteration for the supremum distance
For fixed data, a bound for the supremum distance on a set of large posterior mass gives a better bound on a slightly smaller set. The posterior mass that one step loses is at most the reciprocal of a slack factor. A finite number of steps gives the rate of Theorem 4 (a) of Castillo and van der Pas, arXiv:2005.02889v3, pp. 33–34 of the PDF.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace NonparametricBayes.HazardContraction
open DyadicMean HaarDensity HaarBias HazardExpansion HazardCoefficient HazardGaussian HazardPath PosteriorMass HazardBounds HazardLevels HazardSupremum

/-- The conditions for a set A of hazard rates that are close to the true one in the mean, for step hazard rates and fixed data. -/
structure Frame {Θ : Type*} [MeasurableSpace Θ] {n : ℕ} (K : ℕ) (Pi : Measure Θ) (A : Set Θ) (d : Fin n → ℝ × Bool) (lam : Θ → ℝ → ℝ) (l₀ m : ℝ → ℝ) (c C M ε δ S R : ℝ) : Prop where
  size_pos : 0 < n
  regular : Regular m c C
  measurable_true : Measurable l₀
  integrable_true : Integrable l₀ unit
  bound_nonneg : 0 ≤ M
  bound : ∀ x ∈ Ioc (0 : ℝ) 1, l₀ x ≤ M
  measurableSet : MeasurableSet A
  measurable : Measurable (Function.uncurry lam)
  integrable : ∀ θ, Integrable (lam θ) unit
  pos : ∀ θ x, 0 < lam θ x
  step : ∀ θ, IsStep K (lam θ)
  close : ∀ θ ∈ A, ∫ x, |lam θ x-l₀ x| ∂unit ≤ ε
  rate_nonneg : 0 ≤ ε
  risk : ∀ x, √(n : ℝ)*|atRisk d x-m x| ≤ δ
  scale_nonneg : 0 ≤ S
  scale : (K : ℝ)*2^K ≤ S^2*n
  shift_nonneg : 0 ≤ R
  shift : ∀ w : List Bool, w.length < K → ∀ t : ℝ, |t| = √(w.length+1 : ℝ) → fullRatio Pi A unit d lam (direction K m (haar w)) t ≤ ENNReal.ofReal (Real.exp (R*(1+t^2)))
  nonzero : total Pi univ unit d lam ≠ 0
  finite : total Pi univ unit d lam ≠ ⊤

variable {Θ : Type*} [MeasurableSpace Θ] {n K : ℕ} {Pi : Measure Θ} {A A' : Set Θ} {d : Fin n → ℝ × Bool} {lam : Θ → ℝ → ℝ} {l₀ m : ℝ → ℝ} {c C M ε ζ δ S R : ℝ}

/-- The bound for the mean of the weighted sum of the coefficients, relative to √n. -/
def meanBound (n K : ℕ) (c C M ε δ S R v : ℝ) : ℝ := (3*(boundConstant c M v δ S R+2)*√((K : ℝ)*2^K)+biasRate n K c C ε*2^K)/√(n : ℝ)

/-- The bound for the supremum distance from the data and the coefficients. -/
def radius {n : ℕ} (K : ℕ) (l₀ m : ℝ → ℝ) (d : Fin n → ℝ × Bool) (b ε : ℝ) (l : ℝ → ℝ) : ℝ := b+ε+(weighted (projected K l₀ m d l) K+weighted (scoreLevels K l₀ m d) K)/√(n : ℝ)

namespace Frame
variable (h : Frame K Pi A d lam l₀ m c C M ε δ S R)
include h

/-- A subset of large posterior mass on which the supremum distance is bounded satisfies the conditions for the bounds of the levels. -/
theorem near (hA' : MeasurableSet A') (hs : A' ⊆ A) (hm : posterior Pi unit d lam A'ᶜ ≤ 2⁻¹) (hζ : 0 ≤ ζ) (hu : ∀ θ ∈ A', ∀ x ∈ Ioc (0 : ℝ) 1, |lam θ x-l₀ x| ≤ ζ) : Near K Pi A' d lam l₀ m c C M ε ζ δ S (R+1) := by
  have hp := isProbabilityMeasure_posterior h.nonzero h.finite
  refine ⟨h.size_pos,h.regular,h.measurable_true,h.integrable_true,h.bound_nonneg,h.bound,hA',h.measurable,h.integrable,h.pos,fun θ hθ => h.close θ (hs hθ),hu,h.rate_nonneg,hζ,h.risk,h.scale_nonneg,h.scale,by linarith [h.shift_nonneg],fun w hw t ht => ?_⟩
  have h₁ : (posterior Pi unit d lam A')⁻¹ ≤ 2 := by
    rw [ENNReal.inv_le_iff_inv_le,show posterior Pi unit d lam A' = 1-posterior Pi unit d lam A'ᶜ by rw [← prob_compl_eq_one_sub hA'.compl,compl_compl]]
    exact le_trans (le_of_eq ENNReal.one_sub_inv_two.symm) (tsub_le_tsub_left hm 1)
  rw [shiftRatio_eq hA' h.nonzero h.finite]
  refine (mul_le_mul' h₁ ((fullRatio_mono hs).trans (h.shift w hw t ht))).trans ?_
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,← ENNReal.ofReal_mul zero_le_two]
  refine ENNReal.ofReal_le_ofReal ?_
  have h₄ : (2 : ℝ) ≤ Real.exp (1+t^2) := by nlinarith [Real.add_one_le_exp (1+t^2),sq_nonneg t]
  calc 2*Real.exp (R*(1+t^2)) ≤ Real.exp (1+t^2)*Real.exp (R*(1+t^2)) := mul_le_mul_of_nonneg_right h₄ (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- The first bound for the supremum distance. -/
theorem first_le {b : ℝ} (hb : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ y ∈ cell K x, |l₀ y-l₀ x| ≤ b) {θ : Θ}
    (hθ : θ ∈ A) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) : |lam θ x-l₀ x| ≤ 2^K*ε+b := by
  have hc := cell_unit_le (J := K) hx
  have i₁ : IntegrableOn (lam θ) (cell K x) := IntegrableOn.mono_set (h.integrable θ) hc
  have i₂ : IntegrableOn l₀ (cell K x) := IntegrableOn.mono_set h.integrable_true hc
  have e : lam θ x-l₀ x = 2^K*(∫ y in cell K x, (lam θ y-l₀ y))+(cellMean K l₀ x-l₀ x) := by
    have e₁ := (h.step θ).cellMean_eq x
    rw [integral_sub i₁ i₂,mul_sub]
    change _ = cellMean K (lam θ) x-cellMean K l₀ x+(cellMean K l₀ x-l₀ x)
    rw [e₁]
    ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ (cellMean_sub_le i₂ (hb x hx)))
  rw [abs_mul,abs_of_pos (by positivity)]
  refine mul_le_mul_of_nonneg_left ((abs_integral_le_integral_abs).trans (le_trans ?_ (h.close θ hθ))) (by positivity)
  exact setIntegral_mono_set ((h.integrable θ).sub h.integrable_true).abs (Filter.Eventually.of_forall fun y => abs_nonneg _) (Filter.Eventually.of_forall hc)

theorem abs_sub_le_radius {b : ℝ} (hb : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ y ∈ cell K x, |l₀ y-l₀ x| ≤ b)
    {θ : Θ} (hθ : θ ∈ A) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) : |lam θ x-l₀ x| ≤
      radius K l₀ m d b ε (lam θ) :=
  supremum_le h.size_pos d (h.step θ) (h.integrable θ) h.integrable_true hx (hb x hx) (h.close θ hθ)

theorem measurable_weighted : Measurable fun θ => weighted (projected K l₀ m d (lam θ)) K := by
  have h₁ (w : List Bool) : Measurable fun θ => projected K l₀ m d (lam θ) w := by
    unfold projected
    split_ifs
    · exact HazardMarginal.measurable_coefficient h.measurable h.measurable_true (haar_isStep w).measurable d _
    · exact measurable_const
  exact Finset.measurable_fun_sum _ fun k _ => (TentTail.measurable_levelMax (X := fun w θ => projected K l₀ m d (lam θ) w) h₁ k).const_mul _

/-- One step of the iteration. -/
theorem improve_le {b : ℝ} (hA' : MeasurableSet A') (hs : A' ⊆ A)
    (hm : posterior Pi unit d lam A'ᶜ ≤ 2⁻¹) (hζ : 0 ≤ ζ)
      (hu : ∀ θ ∈ A', ∀ x ∈ Ioc (0 : ℝ) 1, |lam θ x-l₀ x| ≤ ζ) {t q : ℝ} (ht : 0 < t)
    (hq : b+ε+(t*meanBound n K c C M ε δ S (R+1) ζ+weighted (scoreLevels K l₀ m d) K/√(n : ℝ)) ≤ q) :
    posterior Pi unit d lam {θ | radius K l₀ m d b ε (lam θ) ≤ q}ᶜ ≤ posterior Pi unit d lam A'ᶜ+ENNReal.ofReal (1/t) := by
  have hn := h.near hA' hs hm hζ hu
  have hr : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr h.size_pos)
  have mw := h.measurable_weighted
  let W : ℝ := 3*(boundConstant c M ζ δ S (R+1)+2)*√((K : ℝ)*2^K)+biasRate n K c C ε*2^K
  have hW : 0 ≤ W := by
    have := hn.constant_nonneg
    have := hn.rate_bound_nonneg
    positivity
  have mr : Measurable fun θ => radius K l₀ m d b ε (lam θ) := measurable_const.add ((mw.add measurable_const).div_const _)
  have mE : MeasurableSet {θ | radius K l₀ m d b ε (lam θ) ≤ q}ᶜ := (measurableSet_le mr measurable_const).compl
  refine (posterior_le hA' mE).trans ?_
  rw [add_comm]
  refine add_le_add le_rfl ?_
  -- Markov's inequality
  have h₁ := lintegral_localLaw_le hn
  have h₂ : ∀ θ ∈ {θ | radius K l₀ m d b ε (lam θ) ≤ q}ᶜ, t*W < weighted (projected K l₀ m d (lam θ)) K := fun θ hθ => by
    have h₃ : q < radius K l₀ m d b ε (lam θ) := not_le.mp hθ
    have h₄ := lt_of_le_of_lt hq h₃
    have h₅ : t*meanBound n K c C M ε δ S (R+1) ζ < weighted (projected K l₀ m d (lam θ)) K/√(n : ℝ) := by
      rw [radius,add_div] at h₄
      linarith
    rw [meanBound,← mul_div_assoc] at h₅
    exact (div_lt_div_iff_of_pos_right hr).mp h₅
  have hZ : ∀ θ, 0 ≤ weighted (projected K l₀ m d (lam θ)) K := fun θ => weighted_nonneg _ _
  let μ := localLaw Pi A' unit d lam
  change μ _ ≤ _
  rcases hW.eq_or_lt with hW₀ | hW₀
  · have h₃ : ∫⁻ θ, ENNReal.ofReal (weighted (projected K l₀ m d (lam θ)) K) ∂μ = 0 := le_antisymm (h₁.trans_eq (by
      change ENNReal.ofReal W = 0
      rw [← hW₀,ENNReal.ofReal_zero])) zero_le
    rw [lintegral_eq_zero_iff mw.ennreal_ofReal] at h₃
    refine le_trans (le_of_eq ?_) zero_le
    refine measure_mono_null (fun θ hθ => ?_) h₃
    have h₄ := h₂ θ hθ
    rw [← hW₀,mul_zero] at h₄
    exact (ENNReal.ofReal_pos.mpr h₄).ne'
  · have hp : 0 < t*W := mul_pos ht hW₀
    refine (measure_mono fun θ hθ => ENNReal.ofReal_le_ofReal (h₂ θ hθ).le).trans ((meas_ge_le_lintegral_div mw.ennreal_ofReal.aemeasurable (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).trans ?_)
    refine (ENNReal.div_le_div_right h₁ _).trans (le_of_eq ?_)
    change ENNReal.ofReal W/ENNReal.ofReal (t*W) = _
    rw [← ENNReal.ofReal_div_of_pos hp]
    congr 1
    field_simp

/-- The radii of the iteration. -/
def radii (q v₀ : ℝ) : ℕ → ℝ
  | 0 => v₀
  | j+1 => q*(1+radii q v₀ j)

omit h in
theorem radii_nonneg {q v₀ : ℝ} (hq : 0 ≤ q) (hv : 0 ≤ v₀) : ∀ j, 0 ≤ radii q v₀ j
  | 0 => hv
  | j+1 => mul_nonneg hq (by linarith [radii_nonneg hq hv j])

omit h in
theorem radii_le {q v₀ : ℝ} (hq : 0 ≤ q) (hq' : 2*q ≤ 1) (hv : 0 ≤ v₀) : ∀ j, radii q v₀ j ≤ 2*q+(2*q)^j*v₀
  | 0 => by
    rw [radii,pow_zero,one_mul]
    linarith
  | j+1 => by
    have ih := radii_le hq hq' hv j
    have hp : 0 ≤ (2*q)^j*v₀ := by positivity
    rw [radii,pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left ih hq,mul_nonneg hq hp]

/-- After j steps, the supremum distance is at most the radius outside a set of small posterior mass. -/
theorem exists_iterate {b : ℝ} (hb₀ : 0 ≤ b)
    (hb : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ y ∈ cell K x, |l₀ y-l₀ x| ≤ b) {t q : ℝ} (ht : 0 < t) (hq₀ : 0 ≤ q)
    (hq : ∀ v, 0 ≤ v → b+ε+(t*meanBound n K c C M ε δ S (R+1) v+weighted (scoreLevels K l₀ m d) K/√(n : ℝ)) ≤ q*(1+v)) (j : ℕ)
    (hj : (j : ℝ≥0∞)*(posterior Pi unit d lam Aᶜ+ENNReal.ofReal (1/t))+posterior Pi unit d lam Aᶜ ≤ 2⁻¹) :
    ∃ A' : Set Θ, MeasurableSet A' ∧ A' ⊆ A ∧ (∀ θ ∈ A', ∀ x ∈ Ioc (0 : ℝ) 1, |lam θ x-l₀ x| ≤ radii q (2^K*ε+b) j) ∧ posterior Pi unit d lam A'ᶜ ≤ (j : ℝ≥0∞)*(posterior Pi unit d lam Aᶜ+ENNReal.ofReal (1/t))+posterior Pi unit d lam Aᶜ := by
  have hv : 0 ≤ 2^K*ε+b := add_nonneg (mul_nonneg (by positivity) h.rate_nonneg) hb₀
  induction j with
  | zero => exact ⟨A,h.measurableSet,subset_rfl,fun θ hθ x hx => h.first_le hb hθ hx,by simp⟩
  | succ j ih =>
    have e : ((j+1 : ℕ) : ℝ≥0∞)*(posterior Pi unit d lam Aᶜ+ENNReal.ofReal (1/t))+posterior Pi unit d lam Aᶜ = ((j : ℝ≥0∞)*(posterior Pi unit d lam Aᶜ+ENNReal.ofReal (1/t))+posterior Pi unit d lam Aᶜ)+(posterior Pi unit d lam Aᶜ+ENNReal.ofReal (1/t)) := by
      push_cast
      ring
    rw [e] at hj ⊢
    obtain ⟨A',hA',hs,hu,hm⟩ := ih (le_self_add.trans hj)
    have hr := radii_nonneg hq₀ hv j
    have h₁ :=
        h.improve_le (b := b) (q := q*(1+radii q (2^K*ε+b) j)) hA' hs
          (hm.trans (le_self_add.trans hj)) hr hu ht (hq _ hr)
    have mr : Measurable fun θ => radius K l₀ m d b ε (lam θ) := measurable_const.add ((h.measurable_weighted.add measurable_const).div_const _)
    refine ⟨A ∩ {θ | radius K l₀ m d b ε (lam θ) ≤ q*(1+radii q (2^K*ε+b) j)},
        h.measurableSet.inter (measurableSet_le mr measurable_const),inter_subset_left,fun θ hθ x hx
          => (h.abs_sub_le_radius hb hθ.1 hx).trans hθ.2,?_⟩
    rw [compl_inter]
    refine (measure_union_le _ _).trans ?_
    calc posterior Pi unit d lam Aᶜ+posterior Pi unit d lam {θ | radius K l₀ m d b ε (lam θ) ≤ q*(1+radii q (2^K*ε+b) j)}ᶜ ≤ posterior Pi unit d lam Aᶜ+(((j : ℝ≥0∞)*(posterior Pi unit d lam Aᶜ+ENNReal.ofReal (1/t))+posterior Pi unit d lam Aᶜ)+ENNReal.ofReal (1/t)) := add_le_add le_rfl (h₁.trans (add_le_add hm le_rfl))
      _ = _ := by ring
end Frame

end NonparametricBayes.HazardContraction
end
