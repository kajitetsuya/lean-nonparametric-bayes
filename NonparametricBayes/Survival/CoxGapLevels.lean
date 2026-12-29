/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.CoxLevels
public import NonparametricBayes.Survival.CoxGap

/-! # The projection errors of the scores of the Haar functions in the Cox model
The sum over the levels of the largest score of a projection error has a small mean. This is the bias of the centering in Theorem 2 of Ning and Castillo, arXiv:2205.12489v3.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes.CoxGapLevels
open DyadicMean HaarDensity HazardExpansion HazardPath TentTail CoxExpansion CoxPairing CoxDirection CoxMarginal CoxLevels CoxScore CoxGap

section general
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : List Bool → Ω → ℝ} {r : ℝ} {J : ℕ}

/-- The mean of the largest value of a level, from the second moments. -/
theorem lintegral_ofReal_levelMax_le (hX : ∀ w, Measurable (X w)) (hr : 0 < r) {k : ℕ}
    (h : ∀ w : List Bool, w.length = k → ∫⁻ ω, ENNReal.ofReal (X w ω^2) ∂μ ≤
      ENNReal.ofReal (((√2)^k*r)^2)) :
    ∫⁻ ω, ENNReal.ofReal (levelMax (fun w => X w ω) k/(2*(√2)^k)) ∂μ ≤ ENNReal.ofReal ((√2)^k*r) := by
  set p : ℝ := (√2)^k
  have hp : 0 < p := by positivity
  have h2 : p*p = (2 : ℝ)^k := by rw [← mul_pow,Real.mul_self_sqrt zero_le_two]
  let a : ℝ := p*(p*r)
  have ha : 0 < a := by positivity
  have b (ω : Ω) : ENNReal.ofReal (levelMax (fun w => X w ω) k/(2*p)) ≤ ENNReal.ofReal (2*p)⁻¹*(ENNReal.ofReal a+ENNReal.ofReal a⁻¹*∑ w ∈ binaryLevel k, ENNReal.ofReal (X w ω^2)) := by
    obtain ⟨w,hw⟩ := exists_levelMax_le_abs (fun w => X w ω) k
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,← ENNReal.ofReal_mul (inv_pos.mpr ha).le,← ENNReal.ofReal_add ha.le (mul_nonneg (inv_pos.mpr ha).le (Finset.sum_nonneg fun _ _ => sq_nonneg _)),← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₁ : X w ω^2 ≤ ∑ w ∈ binaryLevel k, X w ω^2 := Finset.single_le_sum (f := fun w => X w ω^2) (fun _ _ => sq_nonneg _) w.2
    have h₂ : |X w ω| ≤ a+a⁻¹*X w ω^2 := by
      have h₃ : 0 ≤ a⁻¹*(a-|X w ω|)^2 := mul_nonneg (inv_pos.mpr ha).le (sq_nonneg _)
      have h₄ : a⁻¹*(a-|X w ω|)^2 = a-2*|X w ω|+a⁻¹*X w ω^2 := by
        rw [sub_sq,sq_abs]
        field_simp
      have h₅ := abs_nonneg (X w ω)
      linarith
    have h₅ := mul_le_mul_of_nonneg_left h₁ (inv_pos.mpr ha).le
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine (lintegral_mono b).trans ?_
  have m₁ (w : List Bool) : Measurable fun ω => ENNReal.ofReal (X w ω^2) := ((hX w).pow_const 2).ennreal_ofReal
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_finsetSum _ fun w _ => m₁ w]
  have s₁ : ∑ w ∈ binaryLevel k, ∫⁻ ω, ENNReal.ofReal (X w ω^2) ∂μ ≤ ENNReal.ofReal (2^k*(p*r)^2) := by
    refine (Finset.sum_le_sum fun w hw => h w (mem_binaryLevel_iff_length_eq.mp hw)).trans_eq ?_
    rw [Finset.sum_const,card_binaryLevel,nsmul_eq_mul,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow zero_le_two]
    norm_num
  refine (mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl s₁))).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (inv_pos.mpr ha).le,← ENNReal.ofReal_add ha.le (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  change (2*p)⁻¹*(p*(p*r)+(p*(p*r))⁻¹*(2^k*(p*r)^2)) = p*r
  rw [← h2]
  field_simp
  ring

/-- The mean of the sum of the largest values of the levels. -/
theorem lintegral_ofReal_shiftError_le (hX : ∀ w, Measurable (X w)) (hr : 0 < r)
    (h : ∀ w : List Bool, w.length < J → ∫⁻ ω, ENNReal.ofReal (X w ω^2) ∂μ ≤
      ENNReal.ofReal (((√2)^w.length*r)^2)) :
    ∫⁻ ω, ENNReal.ofReal (shiftError J fun w => X w ω) ∂μ ≤ ENNReal.ofReal (J*((√2)^J*r)) := by
  have m (k : ℕ) : Measurable fun ω => ENNReal.ofReal (levelMax (fun w => X w ω) k/(2*(√2)^k)) := ((measurable_levelMax hX k).div_const _).ennreal_ofReal
  unfold shiftError tailBound
  simp only [ENNReal.ofReal_sum_of_nonneg fun k _ => div_nonneg (levelMax_nonneg _ k) (by positivity : (0 : ℝ) ≤ 2*(√2)^k)]
  rw [lintegral_finsetSum _ fun k _ => m k]
  have b (k : ℕ) (hk : k ∈ Finset.Ico 0 J) : ∫⁻ ω, ENNReal.ofReal (levelMax (fun w => X w ω) k/(2*(√2)^k)) ∂μ ≤ ENNReal.ofReal ((√2)^J*r) := by
    have hk' := (Finset.mem_Ico.mp hk).2
    refine (lintegral_ofReal_levelMax_le hX hr fun w hw => ?_).trans
        (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (Real.one_le_sqrt.mpr one_le_two) hk'.le)
            hr.le))
    have := h w (hw.trans_lt hk')
    rwa [hw] at this
  refine (Finset.sum_le_sum b).trans_eq ?_
  rw [Finset.sum_const,Nat.card_Ico,Nat.sub_zero,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg J),ENNReal.ofReal_natCast]
end general

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V] {P : Measure (ℝ × Bool × V)} [IsProbabilityMeasure P] {n : ℕ} {θ₀ : V} {l₀ : ℝ → ℝ} {M : Moments V} {C m L H c : ℝ} {a : List Bool → V}

/-- The constant of the mean of the projection errors. -/
def gapLevel (θ₀ : V) (l₀ : ℝ → ℝ) (C m L H c : ℝ) : ℝ := ((1+C*H)*(L/m^2)+L*H*m⁻¹+1)*√(gapConstant θ₀ l₀ c+1)

/-- The mean of the total projection error of the scores of the Haar functions. -/
theorem haarGap_mean_le (h : Smooth M C m L) (hP : Compensated P unit θ₀ l₀)
    (hl₀ : Integrable l₀ unit) (hp₀ : ∀ x, 0 ≤ l₀ x) (hc : 0 ≤ c) (hz : ∀ᵐ z ∂P, ‖z.2.2‖ ≤ c)
      (ha : ∀ w, ‖a w‖ ≤ H) (J : ℕ) :
    ∫⁻ d, ENNReal.ofReal (shiftError J (haarGap θ₀ l₀ J M d a)) ∂Measure.pi (fun _ : Fin n => P) ≤ ENNReal.ofReal (gapLevel θ₀ l₀ C m L H c*(J*(√2)^J/2^J)) := by
  have hC := h.bound_nonneg
  have hL := h.constant_nonneg
  have hm := h.lower_pos
  have hH : 0 ≤ H := (norm_nonneg _).trans (ha [])
  have hG : 0 ≤ gapConstant θ₀ l₀ c := by
    have : 0 ≤ ∫ x, l₀ x ∂unit := integral_nonneg hp₀
    unfold gapConstant
    positivity
  let q : ℝ := (1+C*H)*(L/m^2)+L*H*m⁻¹
  have hq : 0 ≤ q := by positivity
  have hr : 0 < (q+1)*√(gapConstant θ₀ l₀ c+1)*((2 : ℝ)^J)⁻¹ := by positivity
  refine (lintegral_ofReal_shiftError_le (X := fun w d => haarGap θ₀ l₀ J M d a w)
      (fun w => measurable_gap h hl₀ hp₀ (haar_isStep w).measurable (abs_haar_le_sqrt w)) hr fun w
        hw => ?_).trans (le_of_eq ?_)
  · have hp := CoxHaar.one_le_root w.length
    have k (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) : |projection J M (a w) (haar w) x-slope M (a w) (haar w) x| ≤ (√2)^w.length*q*((2 : ℝ)^J)⁻¹ := by
      refine (h.projection_error_le ((haar_isStep w).mono hw) hx).trans
          (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have k₁ : |haar w x|+C*‖a w‖ ≤ (√2)^w.length*(1+C*H) := by
        have := abs_haar_le_sqrt w x
        nlinarith [mul_le_mul_of_nonneg_left (ha w) hC,mul_nonneg hC hH]
      have k₂ : L*‖a w‖*m⁻¹ ≤ (√2)^w.length*(L*H*m⁻¹) := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ha w) hL) (inv_pos.mpr hm).le).trans (le_mul_of_one_le_left (by positivity) hp)
      have k₃ := mul_le_mul_of_nonneg_right k₁ (by positivity : 0 ≤ L/m^2)
      change _ ≤ (√2)^w.length*((1+C*H)*(L/m^2)+L*H*m⁻¹)
      linarith
    refine (gap_square_le (n := n) h hP hl₀ hp₀ (haar_isStep w).measurable (abs_haar_le_sqrt w) hc
        hz (by positivity) k).trans (ENNReal.ofReal_le_ofReal ?_)
    have e : ((√2)^w.length*((q+1)*√(gapConstant θ₀ l₀ c+1)*((2 : ℝ)^J)⁻¹))^2 = ((√2)^w.length*(q+1)*((2 : ℝ)^J)⁻¹)^2*(gapConstant θ₀ l₀ c+1) := by
      rw [← Real.sq_sqrt (by linarith : 0 ≤ gapConstant θ₀ l₀ c+1)]
      rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
      ring
    rw [e]
    refine mul_le_mul (pow_le_pow_left₀ (by positivity) ?_ 2) (by linarith) hG (by positivity)
    gcongr
    linarith
  · congr 1
    rw [gapLevel]
    change _ = (q+1)*√(gapConstant θ₀ l₀ c+1)*(J*(√2)^J/2^J)
    ring

/-- The total projection error tends to zero in probability. -/
theorem tendsto_haarGap (h : Smooth M C m L) (hP : Compensated P unit θ₀ l₀)
    (hl₀ : Integrable l₀ unit) (hp₀ : ∀ x, 0 ≤ l₀ x) (hc : 0 ≤ c) (hz : ∀ᵐ z ∂P, ‖z.2.2‖ ≤ c)
      (ha : ∀ w, ‖a w‖ ≤ H) {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => P) {d | η < shiftError (K n) (haarGap θ₀ l₀ (K n) M d a)}) atTop (𝓝 0) := by
  have h₂ : (1 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have t₁ : Tendsto (fun k : ℕ => (k : ℝ)*(√2)^k/2^k) atTop (𝓝 0) := by
    refine (tendsto_pow_const_div_const_pow_of_one_lt 1 h₂).congr fun k => ?_
    have e : (2 : ℝ)^k = (√2)^k*(√2)^k := by rw [← mul_pow,Real.mul_self_sqrt zero_le_two]
    rw [e,pow_one]
    field_simp
  have t : Tendsto (fun n => ENNReal.ofReal (gapLevel θ₀ l₀ C m L H c*((K n : ℝ)*(√2)^(K n)/2^(K n)))/ENNReal.ofReal η) atTop (𝓝 0) := by
    have k₁ := (t₁.comp hK).const_mul (gapLevel θ₀ l₀ C m L H c)
    rw [mul_zero] at k₁
    have k₃ := ENNReal.Tendsto.div_const ((ENNReal.continuous_ofReal.tendsto 0).comp k₁) (Or.inr (ENNReal.ofReal_pos.mpr hη).ne')
    rw [ENNReal.ofReal_zero,ENNReal.zero_div] at k₃
    exact k₃
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t (fun _ => zero_le) fun n => ?_
  have me : Measurable fun d : Fin n → ℝ × Bool × V => shiftError (K n) (haarGap θ₀ l₀ (K n) M d a) := by
    unfold shiftError tailBound
    exact Finset.measurable_fun_sum _ fun k _ =>
        (measurable_levelMax (X := fun w d => haarGap θ₀ l₀ (K n) M d a w)
          (fun w => measurable_gap h hl₀ hp₀ (haar_isStep w).measurable (abs_haar_le_sqrt w))
            k).div_const _
  refine le_trans ?_
      (ENNReal.div_le_div_right (haarGap_mean_le (n := n) h hP hl₀ hp₀ hc hz ha (K n)) _)
  exact le_trans (measure_mono fun d hd => ENNReal.ofReal_le_ofReal (le_of_lt hd)) (meas_ge_le_lintegral_div me.ennreal_ofReal.aemeasurable (ENNReal.ofReal_pos.mpr hη).ne' ENNReal.ofReal_ne_top)

end NonparametricBayes.CoxGapLevels
end
