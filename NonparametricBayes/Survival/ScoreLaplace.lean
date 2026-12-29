/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.HazardSupremum
public import NonparametricBayes.Contraction.Product

/-! # Exponential bounds for the scores
The Laplace transform of the score of n independent observations has a Gaussian bound as long as the argument times the bound for the direction is at most a multiple of √n. This gives the mean of the weighted sum of the largest scores of the levels, as Lemma 21 of Castillo and van der Pas, arXiv:2005.02889v3, does for part (ii) of the proof of Theorem 4 (a).
-/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace NonparametricBayes.ScoreLaplace
open HaarDensity HaarBias HazardExpansion HazardScore HazardPath HazardSupremum TentTail

theorem exp_le (x : ℝ) : Real.exp x ≤ 1+x+x^2*Real.exp |x| := by
  have h₁ := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 2
  have h₂ : Complex.exp (x : ℂ)-∑ m ∈ Finset.range 2, (x : ℂ)^m/(m.factorial : ℂ) = ((Real.exp x-(1+x) : ℝ) : ℂ) := by
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.factorial]
    push_cast
    ring
  rw [h₂,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs] at h₁
  linarith [le_abs_self (Real.exp x-(1+x))]

variable {P : Measure (ℝ × Bool)} {ν : Measure ℝ} {l h : ℝ → ℝ} {B V W κ : ℝ}

/-- The second moment of the score of one observation, from the second moment of the direction. -/
theorem term_square_le [IsProbabilityMeasure P] [SFinite ν] (hP : Compensated P ν l)
    (hl : Integrable l ν) (hh : Measurable h) (hB : ∀ x, |h x| ≤ B) (hp : ∀ x, 0 ≤ l x)
      (hV : ∫ x, l x*h x^2 ∂ν ≤ V) (hW : ∫ x, l x*|h x| ∂ν ≤ W) :
    ∫ z, term ν l h z^2 ∂P ≤ 2*V+2*W^2 := by
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have ih : Integrable (fun x => l x*h x^2) ν := integrable_mul (B := B^2) hl (hh.pow_const 2) fun x => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2
  have ia : Integrable (fun x => l x*|h x|) ν := integrable_mul (B := B) hl (continuous_abs.measurable.comp hh) fun x => by
    rw [abs_abs]
    exact hB x
  have hV₀ : 0 ≤ V := (integral_nonneg fun x => mul_nonneg (hp x) (sq_nonneg _)).trans hV
  have hW₀ : 0 ≤ W := (integral_nonneg fun x => mul_nonneg (hp x) (abs_nonneg _)).trans hW
  have mh : Measurable fun x => ENNReal.ofReal (h x^2) := (hh.pow_const 2).ennreal_ofReal
  have mt := measurable_term (ν := ν) hl hh hB hp
  -- the failure part
  have h₁ : ∫⁻ z, (if z.2 = true then ENNReal.ofReal (h z.1^2) else 0) ∂P ≤ ENNReal.ofReal V := by
    rw [hP _ mh]
    have e : ∫⁻ x, ENNReal.ofReal (l x)*ENNReal.ofReal (h x^2) ∂ν ≤ ENNReal.ofReal V := by
      have e₁ : ∀ x, ENNReal.ofReal (l x)*ENNReal.ofReal (h x^2) = ENNReal.ofReal (l x*h x^2) := fun x => (ENNReal.ofReal_mul (hp x)).symm
      simp only [e₁]
      rw [← ofReal_integral_eq_lintegral_ofReal ih (Filter.Eventually.of_forall fun x => mul_nonneg (hp x) (sq_nonneg _))]
      exact ENNReal.ofReal_le_ofReal hV
    refine (lintegral_mono fun z => (setLIntegral_le_lintegral _ _).trans e).trans ?_
    rw [lintegral_const,measure_univ,mul_one]
  -- the compensator part
  have h₂ (y : ℝ) : (∫ x in Iic y, l x*h x ∂ν)^2 ≤ W^2 := by
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) (le_trans (abs_integral_le_integral_abs) ?_) 2
    refine le_trans (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))) ((setIntegral_le_integral ia (Filter.Eventually.of_forall fun x => mul_nonneg (hp x) (abs_nonneg _))).trans hW)
    change |l x*h x| = l x*|h x|
    rw [abs_mul,abs_of_nonneg (hp x)]
  have h₃ (z : ℝ × Bool) : ENNReal.ofReal (term ν l h z^2) ≤ 2*(if z.2 = true then ENNReal.ofReal (h z.1^2) else 0)+ENNReal.ofReal (2*W^2) := by
    have e : 2*(if z.2 = true then ENNReal.ofReal (h z.1^2) else 0) = ENNReal.ofReal (2*(if z.2 = true then h z.1 else 0)^2) := by
      split_ifs
      · rw [ENNReal.ofReal_mul zero_le_two,ENNReal.ofReal_ofNat]
      · simp
    rw [e,← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := h₂ z.1
    rw [term]
    nlinarith [sq_nonneg ((if z.2 = true then h z.1 else 0)+∫ x in Iic z.1, l x*h x ∂ν)]
  have h₄ : ∫⁻ z, ENNReal.ofReal (term ν l h z^2) ∂P ≤ ENNReal.ofReal (2*V+2*W^2) := by
    refine (lintegral_mono h₃).trans ?_
    rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one,lintegral_const_mul _ (measurable_failure mh),ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (q := V) zero_le_two,ENNReal.ofReal_ofNat]
    exact add_le_add (mul_le_mul' le_rfl h₁) le_rfl
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun z => sq_nonneg _) (mt.pow_const 2).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h₄

/-- The Laplace transform of the score of one observation. -/
theorem term_laplace_le [IsProbabilityMeasure P] [SFinite ν] (hP : Compensated P ν l)
    (hl : Integrable l ν) (hh : Measurable h) (hB : ∀ x, |h x| ≤ B) (hp : ∀ x, 0 ≤ l x)
      (hV : ∫ x, l x*h x^2 ∂ν ≤ V) (hW : ∫ x, l x*|h x| ∂ν ≤ W) {u : ℝ}
        (hu : abs u*(B*(1+∫ x, l x ∂ν)) ≤ κ) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (u*term ν l h z)) ∂P ≤ ENNReal.ofReal (Real.exp (u^2*(Real.exp κ*(2*V+2*W^2)))) := by
  have mt := measurable_term (ν := ν) hl hh hB hp
  have hb := term_le (ν := ν) hl hB hp
  have i₁ : Integrable (term ν l h) P := Integrable.of_bound mt.aestronglyMeasurable _ (Filter.Eventually.of_forall hb)
  have i₂ : Integrable (fun z => term ν l h z^2) P := Integrable.of_bound (mt.pow_const 2).aestronglyMeasurable ((B*(1+∫ x, l x ∂ν))^2) (Filter.Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb z) 2)
  have h₁ (z : ℝ × Bool) : Real.exp (u*term ν l h z) ≤ 1+u*term ν l h z+u^2*Real.exp κ*term ν l h z^2 := by
    have h₂ : |u*term ν l h z| ≤ κ := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hb z) (abs_nonneg u)).trans hu
    have h₃ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₂) (sq_nonneg (u*term ν l h z))
    have h₄ := exp_le (u*term ν l h z)
    have e : u^2*Real.exp κ*term ν l h z^2 = (u*term ν l h z)^2*Real.exp κ := by ring
    rw [e]
    linarith
  have j₁ : Integrable (fun z => 1+u*term ν l h z) P := (integrable_const 1).add (i₁.const_mul u)
  have j₂ : Integrable (fun z => u^2*Real.exp κ*term ν l h z^2) P := i₂.const_mul _
  have j₃ : Integrable (fun z => 1+u*term ν l h z+u^2*Real.exp κ*term ν l h z^2) P := j₁.add j₂
  refine (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (h₁ z)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal j₃ (Filter.Eventually.of_forall fun z => (Real.exp_nonneg _).trans (h₁ z))]
  refine ENNReal.ofReal_le_ofReal ?_
  have e₁ : ∫ z, (1+u*term ν l h z) ∂P = 1 := by
    rw [integral_add (integrable_const 1) (i₁.const_mul u),integral_const_mul,integral_term hP hl hh hB hp,integral_const]
    simp
  rw [integral_add j₁ j₂,e₁,integral_const_mul]
  have h₅ :=
      mul_le_mul_of_nonneg_left (term_square_le hP hl hh hB hp hV hW)
        (by positivity : 0 ≤ u^2*Real.exp κ)
  linarith [Real.add_one_le_exp (u^2*(Real.exp κ*(2*V+2*W^2)))]

/-- The Laplace transform of the score of n independent observations. -/
theorem score_laplace_le [IsProbabilityMeasure P] [SFinite ν] {n : ℕ} (hn : 0 < n)
    (hP : Compensated P ν l) (hl : Integrable l ν) (hh : Measurable h) (hB : ∀ x, |h x| ≤ B)
      (hp : ∀ x, 0 ≤ l x) (hV : ∫ x, l x*h x^2 ∂ν ≤ V) (hW : ∫ x, l x*|h x| ∂ν ≤ W) {s : ℝ}
        (hs : abs s*(B*(1+∫ x, l x ∂ν)) ≤ κ*√(n : ℝ)) :
    ∫⁻ d, ENNReal.ofReal (Real.exp (s*scoreAt ν l d h)) ∂Measure.pi (fun _ : Fin n => P) ≤ ENNReal.ofReal (Real.exp (s^2*(Real.exp κ*(2*V+2*W^2)))) := by
  have hr : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have mt := measurable_term (ν := ν) hl hh hB hp
  let f : ℝ × Bool → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (s/√(n : ℝ)*term ν l h z))
  have mf : Measurable f := (Real.measurable_exp.comp (mt.const_mul _)).ennreal_ofReal
  have e (d : Fin n → ℝ × Bool) : ENNReal.ofReal (Real.exp (s*scoreAt ν l d h)) = ∏ i, f (d i) := by
    rw [scoreAt_eq,← ENNReal.ofReal_prod_of_nonneg fun i _ => Real.exp_nonneg _,← Real.exp_sum,← Finset.mul_sum]
    congr 2
    ring
  simp only [e]
  rw [lintegral_pi_prod (P := fun _ : Fin n => P) (f := fun _ => f) fun _ => mf]
  have h₁ : ∫⁻ z, f z ∂P ≤ ENNReal.ofReal (Real.exp ((s/√(n : ℝ))^2*(Real.exp κ*(2*V+2*W^2)))) := by
    refine term_laplace_le hP hl hh hB hp hV hW ?_
    rw [abs_div,abs_of_pos hr,div_mul_eq_mul_div,div_le_iff₀ hr]
    exact hs
  refine (Finset.prod_le_prod fun _ _ => h₁).trans (le_of_eq ?_)
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_natCast_mul]
  congr 2
  rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp

/-- The constant for the scores of the projected Haar functions. -/
def scoreConstant (c M S : ℝ) : ℝ := Real.exp (S*c⁻¹*(1+M))*(2*(M*(c⁻¹)^2)+2*(M+M*(c⁻¹)^2)^2)

theorem scoreConstant_nonneg {c M S : ℝ} (hM : 0 ≤ M) : 0 ≤ scoreConstant c M S := by
  unfold scoreConstant
  positivity

variable {l₀ m : ℝ → ℝ} {c C M S : ℝ} {n K : ℕ}

theorem measurable_scoreLevels (h : Regular m c C) (hl₀ : Integrable l₀ unit) (hp : ∀ x, 0 ≤ l₀ x) (w : List Bool) : Measurable fun d : Fin n → ℝ × Bool => scoreLevels K l₀ m d w := by
  unfold scoreLevels
  split_ifs with hw
  · have hs := (haar_isStep w).mono (show w.length+1 ≤ K from hw)
    have hc := h.lower_pos
    exact CenteringError.measurable_scoreAt (B := (√2)^w.length*c⁻¹) hl₀
        (measurable_direction K m (haar w))
          (fun x => (h.abs_direction_le hs x).trans
            (mul_le_mul_of_nonneg_right (abs_haar_le_sqrt w x) (inv_nonneg.mpr hc.le))) hp
  · exact measurable_const

/-- The mean of the weighted sum of the scores. -/
theorem scores_mean_le [IsProbabilityMeasure P] (hn : 0 < n) (hP : Compensated P unit l₀)
    (h : Regular m c C) (hl₀ : Integrable l₀ unit) (hp : ∀ x, 0 ≤ l₀ x) (hM₀ : 0 ≤ M)
      (hM : ∀ x ∈ Ioc (0 : ℝ) 1, l₀ x ≤ M) (hS₀ : 0 ≤ S) (hS : (K : ℝ)*2^K ≤ S^2*n) :
    ∫⁻ d, ENNReal.ofReal (weighted (scoreLevels K l₀ m d) K) ∂Measure.pi (fun _ : Fin n => P) ≤ ENNReal.ofReal (3*(scoreConstant c M S+2)*√((K : ℝ)*2^K)) := by
  have hc := h.lower_pos
  have hci : 0 < c⁻¹ := inv_pos.mpr hc
  have hr : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hU := scoreConstant_nonneg (c := c) (S := S) hM₀
  have hI : ∫ x, l₀ x ∂unit ≤ M := by
    have h₁ := setIntegral_mono_on (μ := volume) hl₀ (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc hM
    exact h₁.trans_eq (by simp)
  have hI₀ : 0 ≤ ∫ x, l₀ x ∂unit := integral_nonneg hp
  have key (w : List Bool) (hw : w.length < K) (s : ℝ) (hs : |s| = √(w.length+1 : ℝ)) : ∫⁻ d, ENNReal.ofReal (Real.exp (s*scoreLevels K l₀ m d w)) ∂Measure.pi (fun _ : Fin n => P) ≤ ENNReal.ofReal (Real.exp (scoreConstant c M S*(w.length+1)+√(w.length+1 : ℝ)*0)) := by
    have hst := (haar_isStep w).mono (show w.length+1 ≤ K from hw)
    have hB (x : ℝ) : |direction K m (haar w) x| ≤ (√2)^w.length*c⁻¹ :=
        (h.abs_direction_le hst x).trans (mul_le_mul_of_nonneg_right (abs_haar_le_sqrt w x) hci.le)
    have mh := measurable_direction K m (haar w)
    have hV : ∫ x, l₀ x*direction K m (haar w) x^2 ∂unit ≤ M*(c⁻¹)^2 :=
        h.square_integral_le hw hl₀ hp hM
    have i₁ : Integrable (fun x => l₀ x*direction K m (haar w) x^2) unit := integrable_mul (B := ((√2)^w.length*c⁻¹)^2) hl₀ (mh.pow_const 2) fun x => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2
    have i₂ : Integrable (fun x => l₀ x*|direction K m (haar w) x|) unit := integrable_mul (B := (√2)^w.length*c⁻¹) hl₀ (continuous_abs.measurable.comp mh) fun x => by
      rw [abs_abs]
      exact hB x
    have hW : ∫ x, l₀ x*|direction K m (haar w) x| ∂unit ≤ M+M*(c⁻¹)^2 := by
      refine (integral_mono i₂ (hl₀.add i₁) fun x => ?_).trans ?_
      · change l₀ x*|direction K m (haar w) x| ≤ l₀ x+l₀ x*direction K m (haar w) x^2
        have h₁ : |direction K m (haar w) x| ≤ 1+direction K m (haar w) x^2 := by nlinarith [sq_abs (direction K m (haar w) x),sq_nonneg (|direction K m (haar w) x|-1),abs_nonneg (direction K m (haar w) x)]
        nlinarith [mul_le_mul_of_nonneg_left h₁ (hp x)]
      · have := integral_add hl₀ i₁
        change ∫ x, (l₀ x+l₀ x*direction K m (haar w) x^2) ∂unit ≤ _
        rw [this]
        exact add_le_add hI hV
    have hs₁ : abs s*((√2)^w.length*c⁻¹*(1+∫ x, l₀ x ∂unit)) ≤ S*c⁻¹*(1+M)*√(n : ℝ) := by
      have a₁ : abs s*(√2)^w.length ≤ S*√(n : ℝ) := by
        refine abs_le_of_sq_le_sq' ?_ (mul_nonneg hS₀ hr.le) |>.2
        rw [mul_pow,mul_pow,hs,Real.sq_sqrt (by positivity),Real.sq_sqrt (Nat.cast_nonneg n),← pow_mul,mul_comm w.length 2,pow_mul,Real.sq_sqrt zero_le_two]
        refine le_trans (mul_le_mul ?_ (pow_le_pow_right₀ one_le_two hw.le) (by positivity) (Nat.cast_nonneg K)) hS
        exact_mod_cast hw
      calc abs s*((√2)^w.length*c⁻¹*(1+∫ x, l₀ x ∂unit)) = abs s*(√2)^w.length*(c⁻¹*(1+∫ x, l₀ x ∂unit)) := by ring
        _ ≤ S*√(n : ℝ)*(c⁻¹*(1+M)) := by gcongr
        _ = _ := by ring
    have h₁ := score_laplace_le hn hP hl₀ mh hB hp hV hW hs₁
    have e (d : Fin n → ℝ × Bool) : scoreLevels K l₀ m d w = scoreAt unit l₀ d (direction K m (haar w)) := ite_eq_left hw
    simp only [e]
    refine h₁.trans (le_of_eq ?_)
    congr 2
    rw [← sq_abs s,hs,Real.sq_sqrt (by positivity),scoreConstant]
    ring
  have ms := fun w => measurable_scoreLevels (n := n) (K := K) h hl₀ hp w
  have a (t : ℝ) (ht : 0 ≤ t) : |-t| = t := by rw [abs_neg,abs_of_nonneg ht]
  have hμ : (Measure.pi fun _ : Fin n => P) univ ≤ 1 := prob_le_one
  refine (lintegral_ofReal_weighted_le (X := fun d => scoreLevels K l₀ m d) ms
      (Q := scoreConstant c M S+2) (β := 0) (by linarith) le_rfl fun k hk => ?_).trans_eq
        (by rw [zero_mul,add_zero])
  rw [zero_mul]
  exact lintegral_ofReal_levelMax_le hμ (X := fun w d => scoreLevels K l₀ m d w) ms hU le_rfl
    (fun w hw => by
      subst hw
      exact key w hk _ (abs_of_nonneg (Real.sqrt_nonneg _)))
    (fun w hw => by
      subst hw
      have := key w hk _ (a _ (Real.sqrt_nonneg (w.length+1 : ℝ)))
      simpa only [neg_mul] using this)

end NonparametricBayes.ScoreLaplace
end
