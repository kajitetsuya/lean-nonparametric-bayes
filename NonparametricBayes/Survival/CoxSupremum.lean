/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.CoxLevels
public import NonparametricBayes.Survival.CoxScore
public import NonparametricBayes.Survival.HazardSupremum

/-! # The supremum distance of the baseline hazard rate in the Cox model
Bounds that are not asymptotic for the proof of Theorem 3 of Ning and Castillo, arXiv:2205.12489v3, p. 15 of the PDF. The remainder of the likelihood expansion in the direction of a Haar function of level k has a part that decreases with k, because the hazard rates are uniformly close to the true one. This gives the mean of the weighted sum of the largest coefficients. The scores have a similar bound.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace NonparametricBayes.CoxSupremum
open DyadicMean HaarDensity HaarBias HazardExpansion HazardPath HazardSupremum TentTail CoxExpansion CoxPairing CoxFunctional CoxDirection CoxMarginal CoxHaar CoxLevels CoxScore SumBounds

/-- The integral of the absolute value of a Haar function. -/
theorem integral_abs_haar (w : List Bool) : ∫ x, |haar w x| ∂unit = ((√2)^w.length)⁻¹ := by
  have hp : (0 : ℝ) < (√2)^w.length := by positivity
  have h₂ : (√2 : ℝ)^w.length*(√2)^w.length = 2^w.length := by rw [← mul_pow,Real.mul_self_sqrt zero_le_two]
  have e (x : ℝ) : |haar w x| = ((√2)^w.length)⁻¹*haar w x^2 := by
    rw [abs_haar_eq_sqrt,sq_haar_eq,← h₂]
    field_simp
  simp only [e]
  rw [integral_const_mul,integral_haar_square,mul_one]

/-- The mean of the weighted sum of the levels, when the exponents have three linear terms. -/
theorem lintegral_ofReal_weighted_le {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    (hμ : μ univ ≤ 1) {X : List Bool → Θ → ℝ} (hX : ∀ w, Measurable (X w)) {K : ℕ} {Q r₁ r₂ r₃ : ℝ}
      (hQ : 0 ≤ Q) (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂) (h₃ : 0 ≤ r₃)
    (h : ∀ w : List Bool, w.length < K → ∀ t : ℝ, |t| = √(w.length+1 : ℝ) → ∫⁻ θ, ENNReal.ofReal (Real.exp (t*X w θ)) ∂μ ≤ ENNReal.ofReal (Real.exp (Q*(w.length+1)+√(w.length+1 : ℝ)*(r₁*(√2)^w.length+r₂+r₃*((√2)^w.length)⁻¹)))) :
    ∫⁻ θ, ENNReal.ofReal (weighted (fun w => X w θ) K) ∂μ ≤ ENNReal.ofReal (3*(Q+2)*√((K : ℝ)*2^K)+r₁*2^K+3*r₂*(√2)^K+r₃*K) := by
  have mX (k : ℕ) : Measurable fun θ => levelMax (fun w => X w θ) k := measurable_levelMax (X := X) hX k
  have a (t : ℝ) (ht : 0 ≤ t) : |-t| = t := by rw [abs_neg,abs_of_nonneg ht]
  have e (θ : Θ) : ENNReal.ofReal (weighted (fun w => X w θ) K) = ∑ k ∈ Finset.range K, ENNReal.ofReal ((√2)^k)*ENNReal.ofReal (levelMax (fun w => X w θ) k) := by
    rw [weighted,ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (by positivity) (levelMax_nonneg _ k)]
    exact Finset.sum_congr rfl fun k _ => ENNReal.ofReal_mul (by positivity)
  simp only [e]
  rw [lintegral_finsetSum _ fun k _ => (mX k).ennreal_ofReal.const_mul _]
  have b₁ : ∀ k ∈ Finset.range K, ∫⁻ θ, ENNReal.ofReal ((√2)^k)*ENNReal.ofReal (levelMax (fun w => X w θ) k) ∂μ ≤ ENNReal.ofReal ((Q+2)*√(K : ℝ)*(√2)^k+r₁*2^k+r₂*(√2)^k+r₃) := fun k hk => by
    have hk' := Finset.mem_range.mp hk
    have hp : (0 : ℝ) < (√2)^k := by positivity
    have g :=
        lintegral_ofReal_levelMax_le hμ hX (k := k) hQ (b := r₁*(√2)^k+r₂+r₃*((√2)^k)⁻¹)
          (by positivity)
      (fun l hl => by
        subst hl
        exact h l hk' _ (abs_of_nonneg (Real.sqrt_nonneg _)))
      (fun l hl => by
        subst hl
        have := h l hk' _ (a _ (Real.sqrt_nonneg (l.length+1 : ℝ)))
        simpa only [neg_mul] using this)
    rw [lintegral_const_mul _ (mX k).ennreal_ofReal]
    refine (mul_le_mul' le_rfl g).trans ?_
    rw [← ENNReal.ofReal_mul hp.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have q₁ : (√2 : ℝ)^k*(√2)^k = 2^k := by rw [← mul_pow,Real.mul_self_sqrt zero_le_two]
    have q₂ : √(k+1 : ℝ) ≤ √(K : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hk')
    have q₃ := mul_le_mul_of_nonneg_left q₂ (mul_nonneg (by linarith : 0 ≤ Q+2) hp.le)
    have q₄ : (√2 : ℝ)^k*((√2)^k)⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
    calc (√2)^k*((Q+2)*√(k+1 : ℝ)+(r₁*(√2)^k+r₂+r₃*((√2)^k)⁻¹)) = (Q+2)*(√2)^k*√(k+1 : ℝ)+r₁*((√2)^k*(√2)^k)+r₂*(√2)^k+r₃*((√2)^k*((√2)^k)⁻¹) := by ring
      _ ≤ (Q+2)*(√2)^k*√(K : ℝ)+r₁*((√2)^k*(√2)^k)+r₂*(√2)^k+r₃*((√2)^k*((√2)^k)⁻¹) := by linarith
      _ = _ := by rw [q₁,q₄]; ring
  refine (Finset.sum_le_sum b₁).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have s₀ : (7/5 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have s₁ : ∑ k ∈ Finset.range K, (√2 : ℝ)^k ≤ 3*(√2)^K := by
    rw [geom_sum_eq (by linarith),div_le_iff₀ (by linarith)]
    have : (1 : ℝ) ≤ (√2)^K := one_le_pow₀ (by linarith)
    nlinarith
  have s₂ : ∑ k ∈ Finset.range K, (2 : ℝ)^k ≤ 2^K := by
    rw [geom_sum_eq (by norm_num)]
    norm_num
  have s₃ : √((K : ℝ)*2^K) = √(K : ℝ)*(√2)^K := by
    rw [Real.sqrt_mul (Nat.cast_nonneg K)]
    congr 1
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity),← mul_pow,Real.mul_self_sqrt zero_le_two]
  rw [s₃]
  have s₄ := mul_le_mul_of_nonneg_left s₁ (mul_nonneg (by linarith : 0 ≤ Q+2) (Real.sqrt_nonneg (K : ℝ)))
  have s₅ := mul_le_mul_of_nonneg_left s₂ h₁
  have s₆ := mul_le_mul_of_nonneg_left s₁ h₂
  linarith

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {M : Moments V} {C m L F H c δ ε ζ S R : ℝ} {l₀ l : ℝ → ℝ} {θ₀ θ : V} {n J : ℕ}

/-- The part of the rate that increases with the level. -/
def growRate (C m L F H : ℝ) (n J : ℕ) (ε : ℝ) : ℝ := √(n : ℝ)*ε*((2 : ℝ)^J)⁻¹*(((1+C*H)*(L/m^2)+L*H*m⁻¹)*C*(1+F))

/-- The part of the rate that is the same for all levels. -/
def flatRate (θ₀ : V) (C m F H c δ : ℝ) (n : ℕ) (ε : ℝ) : ℝ := ε*(δ*directionConstant C m H c*(1+F))+√(n : ℝ)*ε^2*(linkBound θ₀ c*directionConstant C m H c*(c+c^2*F))

/-- The part of the rate that decreases with the level. -/
def fallRate (θ₀ : V) (m c δ : ℝ) (n : ℕ) (ε ζ : ℝ) : ℝ := ζ*(δ*m⁻¹+√(n : ℝ)*ε*(linkBound θ₀ c*c*m⁻¹))

/-- The size of a direction against a function that is small in the mean and uniformly. -/
theorem mass_le_directionConstant (h : Smooth M C m L) {a : V} {w : List Bool} (hw : w.length < J)
    (hH : ‖a‖ ≤ H) (hc : 0 ≤ c) {k : ℝ → ℝ} (hk : Integrable k unit) (hp : ∀ x, 0 ≤ k x)
      (h₁ : ∫ x, k x ∂unit ≤ ε) (h₂ : ∀ x ∈ Ioc (0 : ℝ) 1, k x ≤ ζ) :
    mass unit (‖a‖*(1+c)) (projection J M a (haar w)) k ≤ directionConstant C m H c*ε+m⁻¹*ζ*((√2)^w.length)⁻¹ := by
  have hC := h.bound_nonneg
  have hm := h.lower_pos
  have hH₀ : 0 ≤ H := (norm_nonneg a).trans hH
  have hζ : 0 ≤ ζ := (hp 1).trans (h₂ 1 ⟨one_pos,le_rfl⟩)
  have i₁ : Integrable (fun x => |haar w x|) unit := by
    refine (Integrable.of_bound (haar_isStep w).measurable.aestronglyMeasurable ((√2)^w.length) (ae_of_all _ fun x => ?_)).abs
    exact abs_haar_le_sqrt w x
  have i₂ : Integrable (fun x => (H*(1+c)+C*H*m⁻¹)*k x+m⁻¹*ζ*|haar w x|) unit := (hk.const_mul _).add (i₁.const_mul _)
  have h₃ : mass unit (‖a‖*(1+c)) (projection J M a (haar w)) k ≤ ∫ x, ((H*(1+c)+C*H*m⁻¹)*k x+m⁻¹*ζ*|haar w x|) ∂unit := by
    refine integral_mono_ae (integrable_size hk measurable_projection (haar_projection_le h hw hH) _) i₂ (ae_unit fun x hx => ?_)
    change k x*(‖a‖*(1+c)+|projection J M a (haar w) x|) ≤ (H*(1+c)+C*H*m⁻¹)*k x+m⁻¹*ζ*|haar w x|
    have q₁ := mul_le_mul_of_nonneg_right hH (by linarith : 0 ≤ 1+c)
    have q₂ :=
        mul_le_mul_of_nonneg_left (add_le_add q₁ (abs_projection_le_abs_haar h hw hH x)) (hp x)
    have q₃ := mul_le_mul_of_nonneg_right (h₂ x hx) (mul_nonneg (abs_nonneg (haar w x)) (inv_pos.mpr hm).le)
    linarith
  refine h₃.trans ?_
  rw [integral_add (hk.const_mul _) (i₁.const_mul _),integral_const_mul,integral_const_mul,integral_abs_haar]
  refine add_le_add ?_ le_rfl
  have q₄ : H*(1+c)+C*H*m⁻¹ ≤ directionConstant C m H c := by
    rw [directionConstant,slopeConstant]
    have := inv_pos.mpr hm
    linarith
  have hε : 0 ≤ ε := (integral_nonneg hp).trans h₁
  exact mul_le_mul q₄ h₁ (integral_nonneg hp) ((by positivity : 0 ≤ H*(1+c)+C*H*m⁻¹).trans q₄)

variable [MeasurableSpace V] [BorelSpace V] {Θ : Type*} [MeasurableSpace Θ] {Pi : Measure Θ} {A : Set Θ} {d : Fin n → ℝ × Bool × V} {th : Θ → V} {lam : Θ → ℝ → ℝ} {a : List Bool → V}

/-- The mean of the weighted sum of the centered coefficients under the posterior law on A. -/
theorem lintegral_restricted_le (h : Near J Pi A d th lam θ₀ l₀ M a C m L F H c δ ε S R)
    (hζ : ∀ θ ∈ A, ∀ x ∈ Ioc (0 : ℝ) 1, |lam θ x-l₀ x| ≤ ζ) (hζ₀ : 0 ≤ ζ) :
    ∫⁻ θ, ENNReal.ofReal (weighted (cut J fun w => projectedValue θ₀ l₀ M J d (haar w) (a w) (th θ) (lam θ)) J) ∂TiltPosterior.restricted Pi (logLikelihood d th lam) A ≤
      ENNReal.ofReal (3*(quadraticConstant θ₀ C m F H c S+2*R+2)*√((J : ℝ)*2^J)+growRate C m L F H n J ε*2^J+3*flatRate θ₀ C m F H c δ n ε*(√2)^J+fallRate θ₀ m c δ n ε ζ*J) := by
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
  have hW : 0 ≤ linkBound θ₀ c := mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  have hmo := h.moderate
  have hI : ∫ x, l₀ x ∂unit ≤ F := by
    refine (integral_mono_ae h.integrable_true (integrable_const F) (ae_unit h.bound)).trans (le_of_eq ?_)
    simp [unit]
  refine lintegral_ofReal_weighted_le
      (X := fun w θ => cut J (fun w => projectedValue θ₀ l₀ M J d (haar w) (a w) (th θ) (lam θ)) w)
        TiltPosterior.restricted_le (measurable_cut hmo) hmo.constant_nonneg
          (by unfold growRate; positivity) (by unfold flatRate; positivity)
            (by unfold fallRate; positivity) fun w hw t ht => ?_
  have c₁ (θ : Θ) : cut J (fun w => projectedValue θ₀ l₀ M J d (haar w) (a w) (th θ) (lam θ)) w = projectedValue θ₀ l₀ M J d (haar w) (a w) (th θ) (lam θ) := ite_eq_left hw
  simp only [c₁]
  have t₁ : t^2 = w.length+1 := by rw [← sq_abs,ht,Real.sq_sqrt (by positivity)]
  set p : ℝ := (√2)^w.length
  have hp : 0 < p := by positivity
  have hp₁ : p⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_root _)
  have k := TiltPosterior.exponential_le (Pi := Pi) h.measurableSet (measurable_logLikelihood h.measurable_vector h.measurable d) (hmo.measurable w) (t := t) (L' := movedLikelihood d th lam (a w) (projection J M (a w) (haar w)) t) fun θ hθ => by
    have hk : Integrable (fun x => lam θ x-l₀ x) unit := (h.integrable θ).sub h.integrable_true
    have D₁ :=
        mass_le_directionConstant (c := c) h.smooth hw (h.vector w) hc hk.abs
          (fun x => abs_nonneg _) (h.close θ hθ) (hζ θ hθ)
    have iw : Integrable (fun x => |haar w x|) unit :=
        (Integrable.of_bound (haar_isStep w).measurable.aestronglyMeasurable ((√2)^w.length)
          (ae_of_all _ fun x => abs_haar_le_sqrt w x)).abs
    have iq : Integrable (fun _ : ℝ => F*(H*(1+c)+C*H*m⁻¹)) unit := integrable_const _
    have D₀ : mass unit (‖a w‖*(1+c)) (projection J M (a w) (haar w)) l₀ ≤ directionConstant C m H c*F := by
      refine (integral_mono_ae (integrable_size h.integrable_true measurable_projection (haar_projection_le h.smooth hw (h.vector w)) _) (g := fun x => F*(H*(1+c)+C*H*m⁻¹)+F*m⁻¹*|haar w x|) (iq.add (iw.const_mul _)) (ae_unit fun x hx => ?_)).trans ?_
      · change l₀ x*(‖a w‖*(1+c)+|projection J M (a w) (haar w) x|) ≤ F*(H*(1+c)+C*H*m⁻¹)+F*m⁻¹*|haar w x|
        have q₁ := mul_le_mul_of_nonneg_right (h.vector w) (by linarith : 0 ≤ 1+c)
        have q₂ := add_le_add q₁ (abs_projection_le_abs_haar h.smooth hw (h.vector w) x)
        have q₃ := mul_le_mul (h.bound x hx) q₂ (by positivity) hF
        linarith
      · rw [integral_add iq (iw.const_mul _),integral_const_mul (F*m⁻¹),integral_abs_haar]
        have e₁ : ∫ _ : ℝ, F*(H*(1+c)+C*H*m⁻¹) ∂unit = F*(H*(1+c)+C*H*m⁻¹) := by simp [unit]
        rw [e₁,directionConstant,slopeConstant]
        have := mul_le_mul_of_nonneg_left hp₁ (by positivity : 0 ≤ F*m⁻¹)
        linarith
    exact projectedValue_add_coxLik_le_coxLik h.size_pos h.smooth hc h.covariate h.risk hδ
        (h.integrable θ) (h.pos θ) h.integrable_true h.nonneg_true h.bound (h.close_vector θ hθ)
          h.rate_le (h.close θ hθ) (h.upper θ hθ) h.scale_nonneg h.scale hw (h.vector w)
            (h.equation w) D₁ D₀ ht
  refine k.trans ((mul_le_mul' le_rfl (h.shift w hw t ht)).trans ?_)
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have e₂ : √(n : ℝ)*(p*((1+C*H)*(L/m^2)+L*H*m⁻¹)*((2 : ℝ)^J)⁻¹*C*(ε*(1+F)))+linearError n θ₀ c δ ε (directionConstant C m H c*ε+m⁻¹*ζ*p⁻¹) (directionConstant C m H c*F) = growRate C m L F H n J ε*p+flatRate θ₀ C m F H c δ n ε+fallRate θ₀ m c δ n ε ζ*p⁻¹ := by
    rw [linearError,growRate,flatRate,fallRate,linkBound]
    ring
  rw [e₂,t₁]
  nlinarith [mul_nonneg hR (Nat.cast_nonneg w.length : (0 : ℝ) ≤ w.length)]

/-- The scores of the projected directions. -/
def scores (θ₀ : V) (l₀ : ℝ → ℝ) (M : Moments V) (a : List Bool → V) (K : ℕ) {n : ℕ} (d : Fin n → ℝ × Bool × V) (w : List Bool) : ℝ := cut K (fun w => coxScore unit θ₀ l₀ d (a w) (projection K M (a w) (haar w))) w

/-- The bound for the squared size of the directions. -/
def energyConstant (C m F H c : ℝ) : ℝ := 2*(H*c)^2*F+2*((F+1)*(2*(m⁻¹)^2*(1+(C*H)^2)))

/-- The constant for the scores. -/
def scoreConstant (θ₀ : V) (C m F H c S : ℝ) : ℝ := Real.exp (S*(H*c+slopeConstant C m H)*(1+Real.exp (‖θ₀‖*c)*F))*(2*(Real.exp (‖θ₀‖*c)*energyConstant C m F H c)+2*(Real.exp (‖θ₀‖*c)*(F+energyConstant C m F H c))^2)

variable {P : Measure (ℝ × Bool × V)} [IsProbabilityMeasure P]

/-- The mean of the weighted sum of the scores. -/
theorem measurable_scores_and_lintegral_pi_le (h : Smooth M C m L) (hn : 0 < n)
    (hP : Compensated P unit θ₀ l₀) (hl₀ : Integrable l₀ unit) (hp₀ : ∀ x, 0 ≤ l₀ x)
      (hF : ∀ x ∈ Ioc (0 : ℝ) 1, l₀ x ≤ F) (hc : 0 ≤ c) (hz : ∀ᵐ z ∂P, ‖z.2.2‖ ≤ c)
        (ha : ∀ w, ‖a w‖ ≤ H) (hS₀ : 0 ≤ S) (hS : (J : ℝ)*2^J ≤ S^2*n) :
    (∀ w, Measurable fun d : Fin n → ℝ × Bool × V => scores θ₀ l₀ M a J d w) ∧ ∫⁻ d, ENNReal.ofReal (weighted (scores θ₀ l₀ M a J d) J) ∂Measure.pi (fun _ : Fin n => P) ≤ ENNReal.ofReal (3*(scoreConstant θ₀ C m F H c S+2)*√((J : ℝ)*2^J)) := by
  have hC := h.bound_nonneg
  have hm := h.lower_pos
  have hH : 0 ≤ H := (norm_nonneg _).trans (ha [])
  have hF₀ : 0 ≤ F := (hp₀ 1).trans (hF 1 ⟨one_pos,le_rfl⟩)
  have hG := slopeConstant_nonneg hC hm hH
  have hE : 0 ≤ energyConstant C m F H c := by unfold energyConstant; positivity
  have hr : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hI₀ : 0 ≤ ∫ x, l₀ x ∂unit := integral_nonneg hp₀
  have hI : ∫ x, l₀ x ∂unit ≤ F := by
    refine (integral_mono_ae hl₀ (integrable_const F) (ae_unit hF)).trans (le_of_eq ?_)
    simp [unit]
  have ct (w : List Bool) (hw : w.length < J) := centered_term (P := P) (a := a w) hP hl₀ hp₀ (measurable_projection (J := J) (M := M) (a := a w) (b := haar w)) (haar_projection_le h hw (ha w)) hc hz
  have ms (w : List Bool) : Measurable fun d : Fin n → ℝ × Bool × V => scores θ₀ l₀ M a J d w := by
    unfold scores cut
    split_ifs with hw
    · exact measurable_normalized (ct w hw).measurable
    · exact measurable_const
  refine ⟨ms,
      (lintegral_ofReal_weighted_le (X := fun w d => scores θ₀ l₀ M a J d w) prob_le_one ms
        (Q := scoreConstant θ₀ C m F H c S) (r₁ := 0) (r₂ := 0) (r₃ := 0)
          (by unfold scoreConstant; positivity) le_rfl le_rfl le_rfl fun w hw s hs => ?_).trans_eq
            (by congr 1; ring)⟩
  have e (d : Fin n → ℝ × Bool × V) : scores θ₀ l₀ M a J d w = normalized (term unit θ₀ l₀ (a w) (projection J M (a w) (haar w))) d := ite_eq_left hw
  simp only [e]
  set p : ℝ := (√2)^w.length
  have hp₁ : 1 ≤ p := one_le_root _
  set g := projection J M (a w) (haar w)
  have mg : Measurable g := measurable_projection
  have bg : ∀ x, |g x| ≤ p*slopeConstant C m H := haar_projection_le h hw (ha w)
  have s₁ : abs s*p ≤ S*√(n : ℝ) := by
    refine abs_le_of_sq_le_sq' ?_ (mul_nonneg hS₀ hr.le) |>.2
    rw [mul_pow,mul_pow,hs,Real.sq_sqrt (by positivity),Real.sq_sqrt (Nat.cast_nonneg n),← pow_mul,mul_comm w.length 2,pow_mul,Real.sq_sqrt zero_le_two]
    refine le_trans (mul_le_mul ?_ (pow_le_pow_right₀ one_le_two hw.le) (by positivity) (Nat.cast_nonneg J)) hS
    exact_mod_cast hw
  have s₂ : abs s*((‖a w‖*c+p*slopeConstant C m H)*(1+Real.exp (‖θ₀‖*c)*∫ x, l₀ x ∂unit)) ≤ S*(H*c+slopeConstant C m H)*(1+Real.exp (‖θ₀‖*c)*F)*√(n : ℝ) := by
    have q₁ : ‖a w‖*c+p*slopeConstant C m H ≤ p*(H*c+slopeConstant C m H) := by
      have : ‖a w‖*c ≤ p*(H*c) := (mul_le_mul_of_nonneg_right (ha w) hc).trans (le_mul_of_one_le_left (by positivity) hp₁)
      linarith
    calc abs s*((‖a w‖*c+p*slopeConstant C m H)*(1+Real.exp (‖θ₀‖*c)*∫ x, l₀ x ∂unit)) ≤ abs s*((p*(H*c+slopeConstant C m H))*(1+Real.exp (‖θ₀‖*c)*F)) := by gcongr
      _ = abs s*p*((H*c+slopeConstant C m H)*(1+Real.exp (‖θ₀‖*c)*F)) := by ring
      _ ≤ S*√(n : ℝ)*((H*c+slopeConstant C m H)*(1+Real.exp (‖θ₀‖*c)*F)) := mul_le_mul_of_nonneg_right s₁ (by positivity)
      _ = _ := by ring
  refine ((ct w hw).sum_laplace_le hn s₂).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  -- the second moment
  have en : ∫ x, l₀ x*g x^2 ∂unit ≤ (F+1)*(2*(m⁻¹)^2*(1+(C*H)^2)) :=
      haar_energy_le h hw (ha w) hF₀ hp₀ fun x hx => (hF x hx).trans (by linarith)
  have i₂ : Integrable (fun x => l₀ x*g x^2) unit := integrable_mul (B := (p*slopeConstant C m H)^2) hl₀ (mg.pow_const 2) fun x => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (bg x) 2
  have i₃ : Integrable (fun x => 2*(H*c)^2*l₀ x+2*(l₀ x*g x^2)) unit := (hl₀.const_mul _).add (i₂.const_mul _)
  have v₀ : ∫ x, (2*(H*c)^2*l₀ x+2*(l₀ x*g x^2)) ∂unit ≤ energyConstant C m F H c := by
    rw [integral_add (hl₀.const_mul _) (i₂.const_mul _),integral_const_mul,integral_const_mul,energyConstant]
    gcongr
  have pt (x : ℝ) : (‖a w‖*c+|g x|)^2 ≤ 2*(H*c)^2+2*g x^2 := by
    have q₁ := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (ha w) hc) 2
    nlinarith [sq_nonneg (‖a w‖*c-|g x|),sq_abs (g x)]
  have v₁ : squareMass unit (‖a w‖*c) g l₀ ≤ energyConstant C m F H c := by
    refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (hp₀ x) (sq_nonneg _)) i₃ (ae_of_all _ fun x => ?_)) v₀
    have := mul_le_mul_of_nonneg_left (pt x) (hp₀ x)
    change l₀ x*(‖a w‖*c+|g x|)^2 ≤ 2*(H*c)^2*l₀ x+2*(l₀ x*g x^2)
    linarith
  have v₂ : mass unit (‖a w‖*c) g l₀ ≤ F+energyConstant C m F H c := by
    refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (hp₀ x) (by positivity)) (hl₀.add i₃) (ae_of_all _ fun x => ?_)) ?_
    · have q₁ : ‖a w‖*c+|g x| ≤ 1+(‖a w‖*c+|g x|)^2 := by nlinarith [sq_nonneg (‖a w‖*c+|g x|-1),(by positivity : 0 ≤ ‖a w‖*c+|g x|)]
      have := mul_le_mul_of_nonneg_left (q₁.trans (add_le_add le_rfl (pt x))) (hp₀ x)
      change l₀ x*(‖a w‖*c+|g x|) ≤ l₀ x+(2*(H*c)^2*l₀ x+2*(l₀ x*g x^2))
      linarith
    · exact (integral_add hl₀ i₃).trans_le (add_le_add hI v₀)
  have v₃ : 0 ≤ squareMass unit (‖a w‖*c) g l₀ := integral_nonneg fun x => mul_nonneg (hp₀ x) (sq_nonneg _)
  have v₄ : 0 ≤ mass unit (‖a w‖*c) g l₀ := integral_nonneg fun x => mul_nonneg (hp₀ x) (by positivity)
  have v₅ : scoreVariance unit θ₀ l₀ c (a w) g ≤ 2*(Real.exp (‖θ₀‖*c)*energyConstant C m F H c)+2*(Real.exp (‖θ₀‖*c)*(F+energyConstant C m F H c))^2 := by
    rw [scoreVariance]
    gcongr
  have s₃ : s^2 = w.length+1 := by rw [← sq_abs,hs,Real.sq_sqrt (by positivity)]
  rw [s₃,scoreConstant]
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left v₅ (Real.exp_nonneg (S*(H*c+slopeConstant C m H)*(1+Real.exp (‖θ₀‖*c)*F)))) (by positivity : (0 : ℝ) ≤ (w.length : ℝ)+1)
  linarith

omit [MeasurableSpace V] [BorelSpace V] in
/-- The bound for the supremum distance of the baseline hazard rate. -/
theorem supremum_le (hn : 0 < n) (hs : IsStep J l) (hl : Integrable l unit) (hl₀ : Integrable l₀ unit) {b : ℝ} {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) (hb : ∀ y ∈ cell J x, |l₀ y-l₀ x| ≤ b) (hε : ∫ x, |l x-l₀ x| ∂unit ≤ ε) :
    |l x-l₀ x| ≤ b+ε+(weighted (cut J fun w => projectedValue θ₀ l₀ M J d (haar w) (a w) θ l) J+weighted (scores θ₀ l₀ M a J d) J)/√(n : ℝ) := by
  have hr : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hc := cell_unit_le (J := J) hx
  have hg : IntegrableOn (fun y => l y-l₀ y) (Ioc 0 1) := hl.sub hl₀
  have e₁ : cellMean J (fun y => l y-l₀ y) x = l x-cellMean J l₀ x := by
    have i₁ : IntegrableOn l (cell J x) := IntegrableOn.mono_set hl hc
    have i₂ : IntegrableOn l₀ (cell J x) := IntegrableOn.mono_set hl₀ hc
    conv_rhs => rw [← hs.cellMean_eq x]
    rw [cellMean,integral_sub i₁ i₂,mul_sub]
    rfl
  have h₁ : |cellMean J l₀ x-l₀ x| ≤ b := cellMean_sub_le (IntegrableOn.mono_set hl₀ hc) hb
  have h₂ := cellMean_le hg hx J
  have h₃ : |∫ y in Ioc (0 : ℝ) 1, (l y-l₀ y)| ≤ ε := (abs_integral_le_integral_abs).trans hε
  have h₄ : weighted (fun w => ∫ y in Ioc (0 : ℝ) 1, (l y-l₀ y)*haar w y) J ≤ (weighted (cut J fun w => projectedValue θ₀ l₀ M J d (haar w) (a w) θ l) J+weighted (scores θ₀ l₀ M a J d) J)/√(n : ℝ) := by
    rw [weighted,weighted,weighted,← Finset.sum_add_distrib,Finset.sum_div]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [← mul_add,mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (levelMax_le fun w hw => ?_) (by positivity)
    have hk' : w.length < J := hw ▸ Finset.mem_range.mp hk
    have e : √(n : ℝ)*(∫ y in Ioc (0 : ℝ) 1, (l y-l₀ y)*haar w y) = cut J (fun w => projectedValue θ₀ l₀ M J d (haar w) (a w) θ l) w+scores θ₀ l₀ M a J d w := by
      rw [scores,cut,cut,ite_eq_left hk',ite_eq_left hk',projectedValue,sub_add_cancel,functional,inner_zero_left,zero_add]
      rfl
    rw [le_div_iff₀ hr]
    calc abs (∫ y in Ioc (0 : ℝ) 1, (l y-l₀ y)*haar w y)*√(n : ℝ) = abs (√(n : ℝ)*(∫ y in Ioc (0 : ℝ) 1, (l y-l₀ y)*haar w y)) := by rw [abs_mul,abs_of_pos hr,mul_comm]
      _ ≤ |cut J (fun w => projectedValue θ₀ l₀ M J d (haar w) (a w) θ l) w|+|scores θ₀ l₀ M a J d w| := by
        rw [e]
        exact abs_add_le _ _
      _ ≤ _ := add_le_add (le_levelMax _ hw) (le_levelMax _ hw)
  have h₅ : l x-l₀ x = cellMean J (fun y => l y-l₀ y) x+(cellMean J l₀ x-l₀ x) := by
    rw [e₁]
    ring
  rw [h₅]
  refine (abs_add_le _ _).trans ?_
  linarith

end NonparametricBayes.CoxSupremum
end
