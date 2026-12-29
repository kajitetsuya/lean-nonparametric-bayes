/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.HazardBounds
public import NonparametricBayes.Survival.HazardMarginal

/-! # The means of the levels of the centered cumulative hazard
Bounds for the mean of the largest coefficient of a level, and for the mean of the sum of the high levels, under the posterior law on a set of hazard rates that are close to the true one. The coefficients have the centering (13) of Castillo and van der Pas, arXiv:2005.02889v3. These bounds give the tightness in Theorem 3 of that paper. They are not asymptotic.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set unitInterval
open scoped ENNReal
namespace NonparametricBayes.HazardLevels
open DyadicMean HaarDensity HaarBias HazardExpansion HazardCoefficient HazardGaussian HazardPath HazardFunctional CenteringError PosteriorMass HazardBounds HazardMarginal TentTail

/-- The conditions for a set A of hazard rates that are close to the true hazard rate, and for the data. -/
structure Near {Θ : Type*} [MeasurableSpace Θ] {n : ℕ} (K : ℕ) (Pi : Measure Θ) (A : Set Θ) (d : Fin n → ℝ × Bool) (lam : Θ → ℝ → ℝ) (l₀ m : ℝ → ℝ) (c C M ε ζ δ S R : ℝ) : Prop where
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
  close : ∀ θ ∈ A, ∫ x, |lam θ x-l₀ x| ∂unit ≤ ε
  uniform : ∀ θ ∈ A, ∀ x ∈ Ioc (0 : ℝ) 1, |lam θ x-l₀ x| ≤ ζ
  rate_nonneg : 0 ≤ ε
  uniform_nonneg : 0 ≤ ζ
  risk : ∀ x, √(n : ℝ)*|atRisk d x-m x| ≤ δ
  scale_nonneg : 0 ≤ S
  scale : (K : ℝ)*2^K ≤ S^2*n
  shift_nonneg : 0 ≤ R
  shift : ∀ w : List Bool, w.length < K → ∀ t : ℝ, |t| = √(w.length+1 : ℝ) → shiftRatio Pi A unit d lam (direction K m (haar w)) t ≤ ENNReal.ofReal (Real.exp (R*(1+t^2)))

/-- The centered coefficients of the levels below K. -/
def levels {n : ℕ} (K : ℕ) (l₀ m : ℝ → ℝ) (d : Fin n → ℝ × Bool) (l : ℝ → ℝ) (w : List Bool) : ℝ := if w.length < K then value l₀ m d (haar w) l else 0

/-- The coefficients with the projected directions. -/
def projected {n : ℕ} (K : ℕ) (l₀ m : ℝ → ℝ) (d : Fin n → ℝ × Bool) (l : ℝ → ℝ) (w : List Bool) : ℝ := if w.length < K then coefficient unit d l₀ (haar w) (direction K m (haar w)) l else 0

/-- The projection error of the centering. -/
def error {n : ℕ} (K : ℕ) (l₀ m : ℝ → ℝ) (d : Fin n → ℝ × Bool) : ℝ := tailBound (fun w => scoreAt unit l₀ d (gap K m (haar w))) 0 K

variable {Θ : Type*} [MeasurableSpace Θ] {n K : ℕ} {Pi : Measure Θ} {A : Set Θ} {d : Fin n → ℝ × Bool} {lam : Θ → ℝ → ℝ} {l₀ m : ℝ → ℝ} {c C M ε ζ δ S R : ℝ}

theorem levelMax_error_le {k : ℕ} (hk : k < K) : levelMax (fun w => scoreAt unit l₀ d (gap K m (haar w))) k/(2*(√2)^k) ≤ error K l₀ m d :=
  Finset.single_le_sum (f := fun k => levelMax (fun w => scoreAt unit l₀ d (gap K m (haar w))) k/(2*(√2)^k)) (fun k _ => div_nonneg (levelMax_nonneg _ k) (by positivity)) (Finset.mem_Ico.mpr ⟨Nat.zero_le k,hk⟩)

theorem error_nonneg : 0 ≤ error K l₀ m d := by
  unfold error tailBound
  exact Finset.sum_nonneg fun k _ => div_nonneg (levelMax_nonneg _ k) (by positivity)

theorem levels_max_le (h : Regular m c C) (hl₀ : Integrable l₀ unit) (l : ℝ → ℝ) {k : ℕ} (hk : k < K) : levelMax (levels K l₀ m d l) k ≤ levelMax (projected K l₀ m d l) k+levelMax (fun w => scoreAt unit l₀ d (gap K m (haar w))) k := by
  obtain ⟨w,hw⟩ := exists_levelMax_le_abs (levels K l₀ m d l) k
  have hl := mem_binaryLevel_iff_length_eq.mp w.2
  have hs : IsStep K (haar w.1) := (haar_isStep w.1).mono (hl.trans_lt hk)
  refine hw.trans ?_
  have e : levels K l₀ m d l w.1 = projected K l₀ m d l w.1-scoreAt unit l₀ d (gap K m (haar w.1)) := by
    rw [levels,projected,ite_eq_left (hl.trans_lt hk),ite_eq_left (hl.trans_lt hk)]
    exact value_eq_coefficient d h hl₀ hs (fun x hx => haar_zero w.1 hx) (abs_haar_le_sqrt w.1) l
  rw [e]
  exact (abs_sub _ _).trans (add_le_add (le_levelMax _ hl) (le_levelMax (fun w => scoreAt unit l₀ d (gap K m (haar w))) hl))

namespace Near
variable (h : Near K Pi A d lam l₀ m c C M ε ζ δ S R)
include h

theorem risk_nonneg : 0 ≤ δ := (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)).trans (h.risk 0)

theorem constant_nonneg : 0 ≤ boundConstant c M ζ δ S R := by
  have := h.risk_nonneg
  have := h.uniform_nonneg
  have := h.regular.lower_pos
  have := h.bound_nonneg
  have := h.shift_nonneg
  unfold boundConstant
  positivity

theorem rate_bound_nonneg : 0 ≤ biasRate n K c C ε := by
  have := h.rate_nonneg
  have := h.regular.constant_nonneg
  unfold biasRate
  positivity

theorem measurable_projected (w : List Bool) : Measurable fun θ => projected K l₀ m d (lam θ) w := by
  unfold projected
  split_ifs
  · exact measurable_coefficient h.measurable h.measurable_true (haar_isStep w).measurable d _
  · exact measurable_const

theorem measurable_levels (w : List Bool) : Measurable fun θ => levels K l₀ m d (lam θ) w := by
  unfold levels
  split_ifs
  · exact measurable_coefficient h.measurable h.measurable_true (haar_isStep w).measurable d _
  · exact measurable_const

theorem projected_laplace_le {w : List Bool} (hw : w.length < K) {t : ℝ}
    (ht : |t| = √(w.length+1 : ℝ)) :
    ∫⁻ θ, ENNReal.ofReal (Real.exp (t*projected K l₀ m d (lam θ) w)) ∂localLaw Pi A unit d lam ≤ ENNReal.ofReal (Real.exp (boundConstant c M ζ δ S R*(w.length+1)+√(w.length+1 : ℝ)*(biasRate n K c C ε*(√2)^w.length))) := by
  have e (θ : Θ) : projected K l₀ m d (lam θ) w = coefficient unit d l₀ (haar w) (direction K m (haar w)) (lam θ) := ite_eq_left hw
  simp only [e]
  exact lintegral_localLaw_le h.size_pos h.regular h.integrable_true h.bound_nonneg h.bound
      h.measurableSet (fun θ _ => h.integrable θ) (fun θ _ => h.pos θ) h.close h.uniform
        h.uniform_nonneg h.risk h.scale_nonneg h.scale (measurable_logLik h.measurable d) hw
          (measurable_coefficient h.measurable h.measurable_true (haar_isStep w).measurable d _) ht
            h.shift_nonneg (h.shift w hw t ht)

/-- The mean of the largest coefficient of a level. -/
theorem level_mean_le {k : ℕ} (hk : k < K) : ∫⁻ θ,
    ENNReal.ofReal (levelMax (levels K l₀ m d (lam θ)) k) ∂localLaw Pi A unit d lam ≤
    ENNReal.ofReal ((boundConstant c M ζ δ S R+2)*√(k+1 : ℝ)+biasRate n K c C ε*(√2)^k+2*(√2)^k*error K l₀ m d) := by
  have hr := h.rate_bound_nonneg
  have hc := h.constant_nonneg
  have hE := error_nonneg (K := K) (l₀ := l₀) (m := m) (d := d)
  have a (t : ℝ) (ht : 0 ≤ t) : |-t| = t := by rw [abs_neg,abs_of_nonneg ht]
  have g :=
      lintegral_ofReal_levelMax_le (μ := localLaw Pi A unit d lam) localLaw_le
        (X := fun w θ => projected K l₀ m d (lam θ) w) h.measurable_projected (k := k) hc
          (b := biasRate n K c C ε*(√2)^k) (by positivity)
    (fun l hl => by
      subst hl
      exact h.projected_laplace_le hk (abs_of_nonneg (Real.sqrt_nonneg _)))
    (fun l hl => by
      subst hl
      have := h.projected_laplace_le hk (a _ (Real.sqrt_nonneg (l.length+1 : ℝ)))
      simpa only [neg_mul] using this)
  have p (θ : Θ) : ENNReal.ofReal (levelMax (levels K l₀ m d (lam θ)) k) ≤ ENNReal.ofReal (levelMax (projected K l₀ m d (lam θ)) k)+ENNReal.ofReal (2*(√2)^k*error K l₀ m d) := by
    rw [← ENNReal.ofReal_add (levelMax_nonneg _ k) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((levels_max_le h.regular h.integrable_true (lam θ) hk).trans (add_le_add le_rfl ?_))
    have := levelMax_error_le (l₀ := l₀) (m := m) (d := d) hk
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  refine (lintegral_mono p).trans ?_
  rw [lintegral_add_right _ measurable_const,lintegral_const]
  refine (add_le_add g (mul_le_of_le_one_right' localLaw_le)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- The mean of the bound for the high levels. -/
theorem levels_tail_mean_le (J : ℕ) : ∫⁻ θ,
    ENNReal.ofReal (tailBound (levels K l₀ m d (lam θ)) J K) ∂localLaw Pi A unit d lam ≤
    ENNReal.ofReal ((boundConstant c M ζ δ S R+2)*(∑ k ∈ Finset.Ico J K, √(k+1 : ℝ)/(√2)^k)+biasRate n K c C ε*K+error K l₀ m d) := by
  have hr := h.rate_bound_nonneg
  have hc := h.constant_nonneg
  have hE := error_nonneg (K := K) (l₀ := l₀) (m := m) (d := d)
  have a (t : ℝ) (ht : 0 ≤ t) : |-t| = t := by rw [abs_neg,abs_of_nonneg ht]
  have g :=
      lintegral_ofReal_tailBound_le (μ := localLaw Pi A unit d lam) localLaw_le
        (X := fun w θ => projected K l₀ m d (lam θ) w) h.measurable_projected (J := J) (K := K) hc
          (β := biasRate n K c C ε) hr
    (fun l hl => h.projected_laplace_le (Finset.mem_Ico.mp hl).2
      (abs_of_nonneg (Real.sqrt_nonneg _)))
    (fun l hl => by
      have := h.projected_laplace_le (Finset.mem_Ico.mp hl).2
          (a _ (Real.sqrt_nonneg (l.length+1 : ℝ)))
      simpa only [neg_mul] using this)
  have hT (z : List Bool → ℝ) : 0 ≤ tailBound z J K := Finset.sum_nonneg fun k _ => div_nonneg (levelMax_nonneg _ k) (by positivity)
  have p (θ : Θ) : ENNReal.ofReal (tailBound (levels K l₀ m d (lam θ)) J K) ≤ ENNReal.ofReal (tailBound (projected K l₀ m d (lam θ)) J K)+ENNReal.ofReal (error K l₀ m d) := by
    rw [← ENNReal.ofReal_add (hT _) hE]
    refine ENNReal.ofReal_le_ofReal ?_
    have s₁ : tailBound (levels K l₀ m d (lam θ)) J K ≤ tailBound (projected K l₀ m d (lam θ)) J K+tailBound (fun w => scoreAt unit l₀ d (gap K m (haar w))) J K := by
      unfold tailBound
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [← add_div]
      exact div_le_div_of_nonneg_right (levels_max_le h.regular h.integrable_true (lam θ) (Finset.mem_Ico.mp hk).2) (by positivity)
    refine s₁.trans (add_le_add le_rfl ?_)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (Nat.zero_le J)) fun k _ _ => div_nonneg (levelMax_nonneg _ k) (by positivity)
  refine (lintegral_mono p).trans ?_
  rw [lintegral_add_right _ measurable_const,lintegral_const]
  refine (add_le_add g (mul_le_of_le_one_right' localLaw_le)).trans ?_
  have hs : 0 ≤ ∑ k ∈ Finset.Ico J K, √(k+1 : ℝ)/(√2)^k := Finset.sum_nonneg fun k _ => by positivity
  rw [← ENNReal.ofReal_add (by positivity) hE]
  refine ENNReal.ofReal_le_ofReal ?_
  have : ((K-J : ℕ) : ℝ) ≤ K := Nat.cast_le.mpr (Nat.sub_le K J)
  have := mul_le_mul_of_nonneg_left this hr
  linarith

end Near
end NonparametricBayes.HazardLevels
end
