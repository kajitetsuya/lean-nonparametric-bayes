/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.CoxHaar
public import NonparametricBayes.Survival.TiltPosterior

/-! # The means of the levels of the centered cumulative baseline hazard in the Cox model
Bounds for the mean of the largest coefficient of a level, and for the mean of the sum of the high levels, under the posterior law on a set of parameters close to the true one. These bounds give the tightness in Theorem 2 of Ning and Castillo, arXiv:2205.12489v3. They are not asymptotic.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set unitInterval
open scoped ENNReal
namespace NonparametricBayes.CoxLevels
open DyadicMean HaarDensity HazardExpansion HazardPath CoxExpansion CoxPairing CoxDirection CoxMarginal CoxHaar TentTail

section shifted
variable {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ} {Y : List Bool → Θ → ℝ} {e : List Bool → ℝ} {Q β : ℝ} {J : ℕ}

/-- The coefficients of the levels below J. -/
def cut (J : ℕ) (z : List Bool → ℝ) (w : List Bool) : ℝ := if w.length < J then z w else 0

/-- The sum of the largest shifts of the levels below J, with the weights of the tent functions. -/
def shiftError (J : ℕ) (e : List Bool → ℝ) : ℝ := tailBound e 0 J

theorem shiftError_nonneg (J : ℕ) (e : List Bool → ℝ) : 0 ≤ shiftError J e := by
  unfold shiftError tailBound
  exact Finset.sum_nonneg fun k _ => div_nonneg (levelMax_nonneg _ k) (by positivity)

theorem levelMax_le {k : ℕ} (hk : k < J) : levelMax e k ≤ 2*(√2)^k*shiftError J e := by
  have h : levelMax e k/(2*(√2)^k) ≤ shiftError J e := Finset.single_le_sum (f := fun k => levelMax e k/(2*(√2)^k)) (fun k _ => div_nonneg (levelMax_nonneg _ k) (by positivity)) (Finset.mem_Ico.mpr ⟨Nat.zero_le k,hk⟩)
  rw [div_le_iff₀ (by positivity)] at h
  linarith

theorem levelMax_cut_le (y : List Bool → ℝ) {k : ℕ} (hk : k < J) :
    levelMax (cut J fun w => y w+e w) k ≤ levelMax (cut J y) k+levelMax e k := by
  obtain ⟨w,hw⟩ := exists_levelMax_le_abs (cut J fun w => y w+e w) k
  have hl := mem_binaryLevel_iff_length_eq.mp w.2
  have hJ : w.1.length < J := hl.trans_lt hk
  refine hw.trans ?_
  have h₁ := le_levelMax (cut J y) hl
  have h₂ := le_levelMax e hl
  rw [cut,ite_eq_left hJ] at h₁ ⊢
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

/-- The conditions for the coefficients: exponential moments at the points √(k+1) and -√(k+1). -/
structure Moderate (μ : Measure Θ) (Y : List Bool → Θ → ℝ) (Q β : ℝ) (J : ℕ) : Prop where
  mass : μ univ ≤ 1
  measurable : ∀ w, Measurable (Y w)
  constant_nonneg : 0 ≤ Q
  rate_nonneg : 0 ≤ β
  transform : ∀ w : List Bool, w.length < J → ∀ t : ℝ, |t| = √(w.length+1 : ℝ) → ∫⁻ θ, ENNReal.ofReal (Real.exp (t*Y w θ)) ∂μ ≤ ENNReal.ofReal (Real.exp (Q*(w.length+1)+√(w.length+1 : ℝ)*(β*(√2)^w.length)))

variable (h : Moderate μ Y Q β J)
include h

theorem measurable_cut (w : List Bool) : Measurable fun θ => cut J (fun w => Y w θ) w := by
  unfold cut
  split_ifs
  · exact h.measurable w
  · exact measurable_const

theorem cut_transform_le {w : List Bool} (hw : w.length < J) {t : ℝ} (ht : |t| = √(w.length+1 : ℝ))
    : ∫⁻ θ, ENNReal.ofReal (Real.exp (t*cut J (fun w => Y w θ) w)) ∂μ ≤
      ENNReal.ofReal (Real.exp (Q*(w.length+1)+√(w.length+1 : ℝ)*(β*(√2)^w.length))) := by
  have c (θ : Θ) : cut J (fun w => Y w θ) w = Y w θ := ite_eq_left hw
  simp only [c]
  exact h.transform w hw t ht

/-- The mean of the largest coefficient of a level. -/
theorem lintegral_ofReal_levelMax_le {k : ℕ} (hk : k < J) : ∫⁻ θ,
    ENNReal.ofReal (levelMax (cut J fun w => Y w θ+e w) k) ∂μ ≤
      ENNReal.ofReal ((Q+2)*√(k+1 : ℝ)+β*(√2)^k+2*(√2)^k*shiftError J e) := by
  have hQ := h.constant_nonneg
  have hβ := h.rate_nonneg
  have hE := shiftError_nonneg J e
  have a (t : ℝ) (ht : 0 ≤ t) : |-t| = t := by rw [abs_neg,abs_of_nonneg ht]
  have g :=
      TentTail.lintegral_ofReal_levelMax_le h.mass (X := fun w θ => cut J (fun w => Y w θ) w)
        (measurable_cut h) (k := k) hQ (b := β*(√2)^k) (by positivity)
    (fun l hl => by
      subst hl
      exact cut_transform_le h hk (abs_of_nonneg (Real.sqrt_nonneg _)))
    (fun l hl => by
      subst hl
      have := cut_transform_le h hk (a _ (Real.sqrt_nonneg (l.length+1 : ℝ)))
      simpa only [neg_mul] using this)
  have p (θ : Θ) : ENNReal.ofReal (levelMax (cut J fun w => Y w θ+e w) k) ≤ ENNReal.ofReal (levelMax (cut J fun w => Y w θ) k)+ENNReal.ofReal (2*(√2)^k*shiftError J e) := by
    rw [← ENNReal.ofReal_add (levelMax_nonneg _ k) (by positivity)]
    exact ENNReal.ofReal_le_ofReal
        ((levelMax_cut_le _ hk).trans (add_le_add le_rfl (levelMax_le hk)))
  refine (lintegral_mono p).trans ?_
  rw [lintegral_add_right _ measurable_const,lintegral_const]
  refine (add_le_add g (mul_le_of_le_one_right' h.mass)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- The mean of the bound for the high levels. -/
theorem lintegral_ofReal_tailBound_le (J₀ : ℕ) : ∫⁻ θ,
    ENNReal.ofReal (tailBound (cut J fun w => Y w θ+e w) J₀ J) ∂μ ≤
      ENNReal.ofReal ((Q+2)*(∑ k ∈ Finset.Ico J₀ J, √(k+1 : ℝ)/(√2)^k)+β*J+shiftError J e) := by
  have hQ := h.constant_nonneg
  have hβ := h.rate_nonneg
  have hE := shiftError_nonneg J e
  have a (t : ℝ) (ht : 0 ≤ t) : |-t| = t := by rw [abs_neg,abs_of_nonneg ht]
  have g :=
      TentTail.lintegral_ofReal_tailBound_le h.mass (X := fun w θ => cut J (fun w => Y w θ) w)
        (measurable_cut h) (J := J₀) (K := J) hQ hβ
    (fun l hl => cut_transform_le h (Finset.mem_Ico.mp hl).2 (abs_of_nonneg (Real.sqrt_nonneg _)))
    (fun l hl => by
      have := cut_transform_le h (Finset.mem_Ico.mp hl).2 (a _ (Real.sqrt_nonneg (l.length+1 : ℝ)))
      simpa only [neg_mul] using this)
  have hT (z : List Bool → ℝ) : 0 ≤ tailBound z J₀ J := Finset.sum_nonneg fun k _ => div_nonneg (levelMax_nonneg _ k) (by positivity)
  have p (θ : Θ) : ENNReal.ofReal (tailBound (cut J fun w => Y w θ+e w) J₀ J) ≤ ENNReal.ofReal (tailBound (cut J fun w => Y w θ) J₀ J)+ENNReal.ofReal (shiftError J e) := by
    rw [← ENNReal.ofReal_add (hT _) hE]
    refine ENNReal.ofReal_le_ofReal ?_
    have s₁ : tailBound (cut J fun w => Y w θ+e w) J₀ J ≤ tailBound (cut J fun w => Y w θ) J₀ J+tailBound e J₀ J := by
      unfold tailBound
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [← add_div]
      exact div_le_div_of_nonneg_right (levelMax_cut_le _ (Finset.mem_Ico.mp hk).2) (by positivity)
    refine s₁.trans (add_le_add le_rfl ?_)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (Nat.zero_le J₀)) fun k _ _ => div_nonneg (levelMax_nonneg _ k) (by positivity)
  refine (lintegral_mono p).trans ?_
  rw [lintegral_add_right _ measurable_const,lintegral_const]
  refine (add_le_add g (mul_le_of_le_one_right' h.mass)).trans ?_
  have hs : 0 ≤ ∑ k ∈ Finset.Ico J₀ J, √(k+1 : ℝ)/(√2)^k := Finset.sum_nonneg fun k _ => by positivity
  rw [← ENNReal.ofReal_add (by positivity) hE]
  refine ENNReal.ofReal_le_ofReal ?_
  have h₁ : ((J-J₀ : ℕ) : ℝ) ≤ J := Nat.cast_le.mpr (Nat.sub_le J J₀)
  have := mul_le_mul_of_nonneg_left h₁ hβ
  linarith
end shifted

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]

/-- The conditions for a set A of parameters close to the true ones, and for the data. The vector a w is the vector part of the least favorable direction of the Haar function of w. -/
structure Near {Θ : Type*} [MeasurableSpace Θ] {n : ℕ} (J : ℕ) (Pi : Measure Θ) (A : Set Θ) (d : Fin n → ℝ × Bool × V) (th : Θ → V) (lam : Θ → ℝ → ℝ) (θ₀ : V) (l₀ : ℝ → ℝ) (M : Moments V) (a : List Bool → V) (C m L F H c δ ε S R : ℝ) : Prop where
  size_pos : 0 < n
  smooth : Smooth M C m L
  measurable_true : Measurable l₀
  integrable_true : Integrable l₀ unit
  nonneg_true : ∀ x, 0 ≤ l₀ x
  bound : ∀ x ∈ Ioc (0 : ℝ) 1, l₀ x ≤ F
  vector : ∀ w, ‖a w‖ ≤ H
  equation : ∀ w u, efficient l₀ M u (a w) = -mixed l₀ M (haar w) u
  covariate_nonneg : 0 ≤ c
  covariate : ∀ i, ‖(d i).2.2‖ ≤ c
  error_nonneg : 0 ≤ δ
  risk : Close θ₀ d M δ
  measurableSet : MeasurableSet A
  measurable_vector : Measurable th
  measurable : Measurable (Function.uncurry lam)
  integrable : ∀ θ, Integrable (lam θ) unit
  pos : ∀ θ x, 0 < lam θ x
  close_vector : ∀ θ ∈ A, ‖th θ-θ₀‖ ≤ ε
  close : ∀ θ ∈ A, ∫ x, |lam θ x-l₀ x| ∂unit ≤ ε
  upper : ∀ θ ∈ A, ∀ x ∈ Ioc (0 : ℝ) 1, lam θ x ≤ F+1
  rate_nonneg : 0 ≤ ε
  rate_le : ε ≤ 1
  scale_nonneg : 0 ≤ S
  scale : (J : ℝ)*2^J ≤ S^2*n
  shift_nonneg : 0 ≤ R
  shift : ∀ w : List Bool, w.length < J → ∀ t : ℝ, |t| = √(w.length+1 : ℝ) → (TiltPosterior.mass Pi (logLikelihood d th lam) A)⁻¹*TiltPosterior.mass Pi (movedLikelihood d th lam (a w) (projection J M (a w) (haar w)) t) A ≤ ENNReal.ofReal (Real.exp (R*(1+t^2)))

/-- The score of the projection error for a Haar function. -/
def haarGap {n : ℕ} (θ₀ : V) (l₀ : ℝ → ℝ) (J : ℕ) (M : Moments V) (d : Fin n → ℝ × Bool × V) (a : List Bool → V) (w : List Bool) : ℝ := coxScore unit θ₀ l₀ d (a w) (projection J M (a w) (haar w))-coxScore unit θ₀ l₀ d (a w) (least M (a w) (haar w))

omit [MeasurableSpace V] in
/-- The centered coefficient is a coefficient with the projected direction plus the score of the projection error. -/
theorem scaled_eq_projectedValue {n : ℕ} {θ₀ : V} {l₀ : ℝ → ℝ} {J : ℕ} {M : Moments V}
    {d : Fin n → ℝ × Bool × V} {a : List Bool → V} (w : List Bool) (θ : V) (l : ℝ → ℝ) :
      scaled θ₀ l₀ M d 0 (haar w) (a w) θ l =
        projectedValue θ₀ l₀ M J d (haar w) (a w) θ l+haarGap θ₀ l₀ J M d a w := by
  rw [scaled,projectedValue,haarGap]
  ring

variable [BorelSpace V] [SecondCountableTopology V] {Θ : Type*} [MeasurableSpace Θ] {n J : ℕ} {Pi : Measure Θ} {A : Set Θ} {d : Fin n → ℝ × Bool × V} {th : Θ → V} {lam : Θ → ℝ → ℝ} {θ₀ : V} {l₀ : ℝ → ℝ} {M : Moments V} {a : List Bool → V} {C m L F H c δ ε S R : ℝ}

omit [SecondCountableTopology V] in
/-- The exponential moments of the coefficients under the posterior law on A. -/
theorem Near.moderate (h : Near J Pi A d th lam θ₀ l₀ M a C m L F H c δ ε S R) : Moderate (TiltPosterior.restricted Pi (logLikelihood d th lam) A) (fun w θ => projectedValue θ₀ l₀ M J d (haar w) (a w) (th θ) (lam θ)) (quadraticConstant θ₀ C m F H c S+2*R) (linearRate θ₀ C m L F H c δ n J ε) J := by
  have hC := h.smooth.bound_nonneg
  have hL := h.smooth.constant_nonneg
  have hm := h.smooth.lower_pos
  have hH : 0 ≤ H := (norm_nonneg _).trans (h.vector [])
  have hF : 0 ≤ F := (h.nonneg_true 1).trans (h.bound 1 ⟨one_pos,le_rfl⟩)
  have hG := slopeConstant_nonneg hC hm hH
  have hc := h.covariate_nonneg
  have hδ := h.error_nonneg
  have hε := h.rate_nonneg
  have hR := h.shift_nonneg
  have hU : 0 ≤ directionConstant C m H c := by unfold directionConstant; positivity
  have hW : 0 ≤ CoxFunctional.linkBound θ₀ c := mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  have mv (w : List Bool) : Measurable fun θ => projectedValue θ₀ l₀ M J d (haar w) (a w) (th θ) (lam θ) := ((measurable_functional h.measurable_vector h.measurable h.measurable_true (haar_isStep w).measurable θ₀ 0).const_mul _).sub measurable_const
  refine ⟨TiltPosterior.restricted_le,mv,?_,?_,fun w hw t ht => ?_⟩
  · unfold quadraticConstant
    positivity
  · unfold linearRate
    positivity
  · have t₁ : t^2 = w.length+1 := by rw [← sq_abs,ht,Real.sq_sqrt (by positivity)]
    have k := TiltPosterior.exponential_le (Pi := Pi) h.measurableSet (measurable_logLikelihood h.measurable_vector h.measurable d) (mv w) (t := t) (L' := movedLikelihood d th lam (a w) (projection J M (a w) (haar w)) t) fun θ hθ =>
      haar_le h.size_pos h.smooth hc h.covariate h.risk hδ (h.integrable θ) (h.pos θ) h.integrable_true h.nonneg_true h.bound (h.close_vector θ hθ) h.rate_le (h.close θ hθ) (h.upper θ hθ) h.scale_nonneg h.scale hw (h.vector w) (h.equation w) ht
    refine k.trans ((mul_le_mul' le_rfl (h.shift w hw t ht)).trans ?_)
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    rw [t₁]
    nlinarith [mul_nonneg hR (Nat.cast_nonneg w.length : (0 : ℝ) ≤ w.length)]

end NonparametricBayes.CoxLevels
end
