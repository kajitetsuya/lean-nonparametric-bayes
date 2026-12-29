/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.HazardScore
public import NonparametricBayes.Survival.HazardFunctional
public import NonparametricBayes.Survival.HaarBias
public import NonparametricBayes.Survival.TentTail

/-! # The projection error in the centering
The coefficients of the centering of Castillo and van der Pas, arXiv:2005.02889v3, (13), use the Haar functions divided by the probability at risk. The posterior expansion uses the projections of these quotients. The scores of the differences are small in mean square, and the sum over all levels of their largest values, with the weights of the tents, has a small mean.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set unitInterval
open scoped ENNReal
namespace NonparametricBayes.CenteringError
open DyadicMean HaarDensity HazardExpansion HazardScore HazardPath HazardFunctional HaarBias TentTail

/-- The difference of the quotient and its projection. -/
def gap (J : ℕ) (m b : ℝ → ℝ) (x : ℝ) : ℝ := b x/m x-direction J m b x

variable {m b l₀ : ℝ → ℝ} {c C B : ℝ} {J : ℕ}

theorem measurable_gap (hm : Measurable m) (hb : Measurable b) : Measurable (gap J m b) := (hb.div hm).sub (measurable_direction J m b)

theorem gap_le (h : Regular m c C) (hb : IsStep J b) (hb₀ : ∀ x, x ∉ Ioc (0 : ℝ) 1 → b x = 0) (hB : ∀ x, |b x| ≤ B) (x : ℝ) : |gap J m b x| ≤ B*(C/c^2*((2 : ℝ)^J)⁻¹) := by
  have hc : 0 ≤ C/c^2*((2 : ℝ)^J)⁻¹ := mul_nonneg (div_nonneg h.constant_nonneg (sq_nonneg c)) (by positivity)
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · exact (h.quotient_error_le hb hx).trans (mul_le_mul_of_nonneg_right (hB x) hc)
  · rw [gap,hb₀ x hx,direction_zero hx,zero_div,sub_zero,abs_zero]
    exact mul_nonneg ((abs_nonneg _).trans (hB 0)) hc

instance : IsFiniteMeasure unit := ⟨by rw [unit,Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩

variable {P : Measure (ℝ × Bool)} [IsProbabilityMeasure P] {n : ℕ}

theorem measurable_scoreAt {ν : Measure ℝ} [SFinite ν] {l h : ℝ → ℝ} (hl : Integrable l ν) (hh : Measurable h) (hB : ∀ x, |h x| ≤ B) (hp : ∀ x, 0 ≤ l x) : Measurable fun d : Fin n → ℝ × Bool => scoreAt ν l d h := by
  have ht := measurable_term (ν := ν) hl hh hB hp
  simp only [scoreAt_eq]
  exact (Finset.measurable_fun_sum _ fun i _ => ht.comp (measurable_pi_apply i)).div_const _

/-- The mean square of a score, as a Lebesgue integral. -/
theorem score_lintegral_le {ν : Measure ℝ} [SFinite ν] {l h : ℝ → ℝ} (hP : Compensated P ν l)
    (hl : Integrable l ν) (hh : Measurable h) (hB : ∀ x, |h x| ≤ B) (hp : ∀ x, 0 ≤ l x) :
    ∫⁻ d, ENNReal.ofReal (scoreAt ν l d h^2) ∂Measure.pi (fun _ : Fin n => P) ≤ ENNReal.ofReal ((B*(1+∫ x, l x ∂ν))^2) := by
  have hb (d : Fin n → ℝ × Bool) : |scoreAt ν l d h| ≤ (∑ _i : Fin n, B*(1+∫ x, l x ∂ν))/√(n : ℝ) := by
    rw [scoreAt_eq,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right
        ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => term_le hl hB hp (d i))) (Real.sqrt_nonneg _)
  have i : Integrable (fun d => scoreAt ν l d h^2) (Measure.pi fun _ : Fin n => P) := by
    refine Integrable.of_bound ((measurable_scoreAt hl hh hB hp).pow_const 2).aestronglyMeasurable (((∑ _i : Fin n, B*(1+∫ x, l x ∂ν))/√(n : ℝ))^2) (ae_of_all _ fun d => ?_)
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb d) 2
  rw [← ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun d => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (score_square_le hP hl hh hB hp n)

/-- The sum over the levels below K of the largest scores of the gaps, with the weights of the tents. -/
theorem centering_mean_le (h : Regular m c C) (hP : Compensated P unit l₀) (hl : Integrable l₀ unit)
    (hp : ∀ x, 0 ≤ l₀ x) (K : ℕ) :
    ∫⁻ d, ENNReal.ofReal (tailBound (fun w => scoreAt unit l₀ d (gap K m (haar w))) 0 K) ∂Measure.pi (fun _ : Fin n => P) ≤ ENNReal.ofReal (C/c^2*(1+∫ x, l₀ x ∂unit)*((K : ℝ)*(√2)^K/2^K)) := by
  let μ : Measure (Fin n → ℝ × Bool) := Measure.pi fun _ : Fin n => P
  let D : ℝ := C/c^2*((2 : ℝ)^K)⁻¹*(1+∫ x, l₀ x ∂unit)
  have hI : 0 ≤ ∫ x, l₀ x ∂unit := integral_nonneg hp
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg (div_nonneg h.constant_nonneg (sq_nonneg c)) (by positivity)) (by linarith)
  have hg (w : List Bool) (hw : w.length < K) : ∀ x, |gap K m (haar w) x| ≤
      (√2)^w.length*(C/c^2*((2 : ℝ)^K)⁻¹) :=
        gap_le h ((haar_isStep w).mono hw) (fun x hx => haar_zero w hx) (abs_haar_le_sqrt w)
  have mg (w : List Bool) : Measurable (gap K m (haar w)) := measurable_gap h.measurable (haar_isStep w).measurable
  have mean (k : ℕ) (hk : k < K) : ∫⁻ d, ENNReal.ofReal (levelMax (fun w => scoreAt unit l₀ d (gap K m (haar w))) k/(2*(√2)^k)) ∂μ ≤ ENNReal.ofReal ((√2)^K*D) := by
    have hs : (0 : ℝ) < (√2)^k := by positivity
    have h2 : (√2)^k*(√2)^k = (2 : ℝ)^k := by rw [← mul_pow,Real.mul_self_sqrt zero_le_two]
    have hkK : (√2 : ℝ)^k ≤ (√2)^K := pow_le_pow_right₀ (Real.one_le_sqrt.mpr one_le_two) hk.le
    have hE : 0 ≤ (√2)^k*D := mul_nonneg hs.le hD
    have ms (w : List Bool) (hw : w.length < K) : Measurable fun d : Fin n → ℝ × Bool => scoreAt unit l₀ d (gap K m (haar w)) := measurable_scoreAt hl (mg w) (hg w hw) hp
    -- the largest value is at most a/2 plus the sum of the squares over 2a
    by_cases hz : (√2)^k*D = 0
    · have hz' : D = 0 := (mul_eq_zero.mp hz).resolve_left hs.ne'
      have e : ∀ d : Fin n → ℝ × Bool, levelMax (fun w => scoreAt unit l₀ d (gap K m (haar w))) k = 0 := fun d => by
        refine le_antisymm ?_ (levelMax_nonneg _ k)
        obtain ⟨w,hw⟩ := exists_levelMax_le_abs (fun w => scoreAt unit l₀ d (gap K m (haar w))) k
        refine hw.trans (le_of_eq ?_)
        have hl' : w.1.length = k := mem_binaryLevel_iff_length_eq.mp w.2
        have h₀ : C/c^2*((2 : ℝ)^K)⁻¹ = 0 := (mul_eq_zero.mp hz').resolve_right (by linarith)
        have hg₀ : ∀ x, gap K m (haar w.1) x = 0 := fun x => abs_nonpos_iff.mp (by simpa [h₀] using hg w.1 (hl'.trans_lt hk) x)
        simp [scoreAt,hg₀]
      simp [e]
    · have ha : 0 < (√2)^k*D := lt_of_le_of_ne hE (Ne.symm hz)
      let a : ℝ := (√2)^k*((√2)^k*D)
      have ha' : 0 < a := mul_pos hs ha
      have b (d : Fin n → ℝ × Bool) : ENNReal.ofReal (levelMax (fun w => scoreAt unit l₀ d (gap K m (haar w))) k/(2*(√2)^k)) ≤ ENNReal.ofReal (4*(√2)^k)⁻¹*(ENNReal.ofReal a+ENNReal.ofReal a⁻¹*∑ w ∈ binaryLevel k, ENNReal.ofReal (scoreAt unit l₀ d (gap K m (haar w))^2)) := by
        obtain ⟨w,hw⟩ := exists_levelMax_le_abs (fun w => scoreAt unit l₀ d (gap K m (haar w))) k
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,← ENNReal.ofReal_mul (inv_pos.mpr ha').le,← ENNReal.ofReal_add ha'.le (mul_nonneg (inv_pos.mpr ha').le (Finset.sum_nonneg fun _ _ => sq_nonneg _)),← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h₁ : scoreAt unit l₀ d (gap K m (haar w.1))^2 ≤ ∑ w ∈ binaryLevel k, scoreAt unit l₀ d (gap K m (haar w))^2 := Finset.single_le_sum (f := fun w => scoreAt unit l₀ d (gap K m (haar w))^2) (fun _ _ => sq_nonneg _) w.2
        have h₂ : 2*|scoreAt unit l₀ d (gap K m (haar w.1))| ≤ a+a⁻¹*scoreAt unit l₀ d (gap K m (haar w.1))^2 := by
          have h₃ : 0 ≤ a⁻¹*(a-|scoreAt unit l₀ d (gap K m (haar w.1))|)^2 := mul_nonneg (inv_pos.mpr ha').le (sq_nonneg _)
          have h₄ : a⁻¹*(a-|scoreAt unit l₀ d (gap K m (haar w.1))|)^2 = a-2*|scoreAt unit l₀ d (gap K m (haar w.1))|+a⁻¹*scoreAt unit l₀ d (gap K m (haar w.1))^2 := by
            rw [sub_sq,sq_abs]
            field_simp
          linarith
        have h₅ := mul_le_mul_of_nonneg_left h₁ (inv_pos.mpr ha').le
        rw [div_eq_inv_mul]
        have h₆ : (2*(√2)^k : ℝ)⁻¹ = (4*(√2)^k)⁻¹*2 := by field_simp; norm_num
        rw [h₆,mul_assoc]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      refine (lintegral_mono b).trans ?_
      have m₁ : ∀ w ∈ binaryLevel k, Measurable fun d : Fin n →
          ℝ × Bool => ENNReal.ofReal (scoreAt unit l₀ d (gap K m (haar w))^2) :=
            fun w hw =>
              ((ms w ((mem_binaryLevel_iff_length_eq.mp hw).trans_lt hk)).pow_const
                2).ennreal_ofReal
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_finsetSum' _ fun w hw => (m₁ w hw).aemeasurable]
      have s₁ : ∑ w ∈ binaryLevel k, ∫⁻ d, ENNReal.ofReal (scoreAt unit l₀ d (gap K m (haar w))^2) ∂μ ≤ ENNReal.ofReal (2^k*((√2)^k*D)^2) := by
        have s₂ : ∀ w ∈ binaryLevel k, ∫⁻ d, ENNReal.ofReal (scoreAt unit l₀ d (gap K m (haar w))^2) ∂μ ≤ ENNReal.ofReal (((√2)^k*D)^2) := fun w hw => by
          have hw' := mem_binaryLevel_iff_length_eq.mp hw
          refine (score_lintegral_le hP hl (mg w) (hg w (hw'.trans_lt hk)) hp).trans_eq ?_
          rw [hw']
          congr 2
          change _ = (√2)^k*(C/c^2*((2 : ℝ)^K)⁻¹*(1+∫ x, l₀ x ∂unit))
          ring
        refine (Finset.sum_le_sum s₂).trans_eq ?_
        rw [Finset.sum_const,card_binaryLevel,nsmul_eq_mul,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow zero_le_two]
        norm_num
      refine (mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl s₁))).trans ?_
      rw [← ENNReal.ofReal_mul (inv_pos.mpr ha').le,← ENNReal.ofReal_add ha'.le (by positivity),← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e : (4*(√2)^k)⁻¹*(a+a⁻¹*(2^k*((√2)^k*D)^2)) = (√2)^k*D/2 := by
        change (4*(√2)^k)⁻¹*((√2)^k*((√2)^k*D)+((√2)^k*((√2)^k*D))⁻¹*(2^k*((√2)^k*D)^2)) = _
        have hD' : D ≠ 0 := fun h => hz (by rw [h,mul_zero])
        rw [← h2]
        field_simp
        norm_num
      rw [e]
      have := mul_le_mul_of_nonneg_right hkK hD
      linarith
  have ml (k : ℕ) (hk : k ∈ Finset.Ico 0 K) : AEMeasurable (fun d : Fin n → ℝ × Bool => ENNReal.ofReal (levelMax (fun w => scoreAt unit l₀ d (gap K m (haar w))) k/(2*(√2)^k))) μ := by
    let Y : List Bool → (Fin n → ℝ × Bool) → ℝ := fun w d => if w.length < K then scoreAt unit l₀ d (gap K m (haar w)) else 0
    have hY : ∀ w, Measurable (Y w) := fun w => by
      by_cases hw : w.length < K
      · simpa [Y,hw] using measurable_scoreAt (n := n) hl (mg w) (hg w hw) hp
      · simp [Y,hw]
    have e : ∀ d : Fin n → ℝ × Bool, levelMax (fun w => scoreAt unit l₀ d (gap K m (haar w))) k = levelMax (fun w => Y w d) k := fun d => by
      unfold levelMax
      refine Finset.sup'_congr _ rfl fun w hw => ?_
      have hw' : w.length < K :=
          (mem_binaryLevel_iff_length_eq.mp hw).trans_lt (Finset.mem_Ico.mp hk).2
      simp [Y,hw']
    simp only [e]
    exact ((measurable_levelMax hY k).div_const _).ennreal_ofReal.aemeasurable
  have p (d : Fin n → ℝ × Bool) : ENNReal.ofReal (tailBound (fun w => scoreAt unit l₀ d (gap K m (haar w))) 0 K) = ∑ k ∈ Finset.Ico 0 K, ENNReal.ofReal (levelMax (fun w => scoreAt unit l₀ d (gap K m (haar w))) k/(2*(√2)^k)) :=
    ENNReal.ofReal_sum_of_nonneg fun k _ => div_nonneg (levelMax_nonneg _ k) (by positivity)
  simp only [p]
  rw [lintegral_finsetSum' _ ml]
  refine (Finset.sum_le_sum fun k hk => mean k (Finset.mem_Ico.mp hk).2).trans_eq ?_
  rw [Finset.sum_const,Nat.card_Ico,Nat.sub_zero,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg K)]
  congr 1
  change (K : ℝ)*((√2)^K*(C/c^2*((2 : ℝ)^K)⁻¹*(1+∫ x, l₀ x ∂unit))) = _
  ring

end NonparametricBayes.CenteringError
end
