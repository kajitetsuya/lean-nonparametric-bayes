/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.CoxFactors

/-! # Comparison of the norming constants of the jumps
GV (2017), Theorem 13.36, p. 427. The norming constant of the jump at a failure with the relative risk w, among observations at risk with the total relative risk R, is close to a constant times w/R. The logarithm of the quotient is Lipschitz in (log w, log R) with a constant of order R^(-α). A direct comparison of the densities gives this result without derivatives.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonparametricBayes.CoxNorming
open HazardMoments hiding moment
open CoxFactors

/-- The norming constant of the jump at a failure with the relative risk w, where R is the sum of the relative risks at risk. -/
def norming (q : ℝ → ℝ) (w R : ℝ) : ℝ := HazardMoments.moment (failed q w) 0 (R-w+1)

/-- The weight of the jump s in the norming constant. -/
def weight (w R s : ℝ) : ℝ := (1-s)^(R-w)*CoxFactors.ratio w s

theorem norming_eq (q : ℝ → ℝ) (w R : ℝ) : norming q w R = ∫ s in Ioo (0 : ℝ) 1, weight w R s*q s := by
  rw [norming,HazardMoments.moment]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  simp only [pow_zero,one_mul,add_sub_cancel_right,failed,weight]
  ring

theorem exponential_ratio_le {w w' v : ℝ} (hw : 0 < w) (hw' : 0 < w') (hv₀ : 0 < v) :
    (1-Real.exp (-(w*v)))*(w'*Real.exp (-(abs (w'-w)*v))) ≤ w*Real.exp (-((w-w')*v))*(1-Real.exp (-(w'*v))) := by
  rcases le_total w w' with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),show -((w'-w)*v) = (w-w')*v by ring]
    have hc := convexOn_exp.secant_mono (a := 0) (x := w*v) (y := w'*v) (mem_univ _) (mem_univ _) (mem_univ _) (by positivity) (by positivity) (mul_le_mul_of_nonneg_right h hv₀.le)
    rw [Real.exp_zero,sub_zero,sub_zero,div_le_div_iff₀ (by positivity) (by positivity)] at hc
    have hc' : (Real.exp (w*v)-1)*w' ≤ (Real.exp (w'*v)-1)*w := le_of_mul_le_mul_right (by linarith : (Real.exp (w*v)-1)*w'*v ≤ (Real.exp (w'*v)-1)*w*v) hv₀
    have e₂ : (1-Real.exp (-(w*v))) = Real.exp (-(w*v))*(Real.exp (w*v)-1) := by rw [mul_sub,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
    have e₃ : Real.exp (-((w-w')*v))*(1-Real.exp (-(w'*v))) = Real.exp (-(w*v))*(Real.exp (w'*v)-1) := by
      rw [mul_sub,mul_sub,← Real.exp_add,← Real.exp_add,mul_one,mul_one]
      congr 2 <;> ring
    have e₄ : Real.exp ((w-w')*v) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hv₀.le)
    have h₂ : 0 ≤ 1-Real.exp (-(w*v)) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    calc _ ≤ (1-Real.exp (-(w*v)))*w' := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hw'.le e₄) h₂
      _ = Real.exp (-(w*v))*((Real.exp (w*v)-1)*w') := by rw [e₂]; ring
      _ ≤ Real.exp (-(w*v))*((Real.exp (w'*v)-1)*w) := mul_le_mul_of_nonneg_left hc' (Real.exp_pos _).le
      _ = _ := by rw [mul_assoc w,e₃]; ring
  · rw [abs_of_nonpos (sub_nonpos.mpr h),show -(-(w'-w)*v) = -((w-w')*v) by ring]
    have hc := convexOn_exp.secant_mono (a := 0) (x := -(w*v)) (y := -(w'*v)) (mem_univ _) (mem_univ _) (mem_univ _) (neg_ne_zero.mpr (by positivity)) (neg_ne_zero.mpr (by positivity)) (neg_le_neg (mul_le_mul_of_nonneg_right h hv₀.le))
    rw [Real.exp_zero,sub_zero,sub_zero,div_neg,div_neg,neg_le_neg_iff,div_le_div_iff₀ (by positivity) (by positivity)] at hc
    have hc' : (1-Real.exp (-(w*v)))*w' ≤ (1-Real.exp (-(w'*v)))*w := le_of_mul_le_mul_right (by linarith : (1-Real.exp (-(w*v)))*w'*v ≤ (1-Real.exp (-(w'*v)))*w*v) hv₀
    have h₂ := mul_le_mul_of_nonneg_right hc' (Real.exp_pos (-((w-w')*v))).le
    linarith

/-- A lower bound for the logarithm of the ratio of two weights. -/
theorem weight_ratio_le {w w' R R' s : ℝ} (hw : 0 < w) (hw' : 0 < w') (hs : s ∈ Ioo (0 : ℝ) 1) :
    weight w R s*(w'/w*Real.exp (-((R'-R)*s+abs (w'-w)*s+(|R'-R|+|w'-w|)*(s^2*(1-s)⁻¹)))) ≤ weight w' R' s := by
  have p := sub_pos.mpr hs.2
  obtain ⟨v,hv⟩ : ∃ v, v = -Real.log (1-s) := ⟨_,rfl⟩
  have e₁ (x : ℝ) : (1-s)^x = Real.exp (-(x*v)) := by
    rw [Real.rpow_def_of_pos p,hv]
    congr 1
    ring
  have hv₁ : s ≤ v := by
    have := Real.log_le_sub_one_of_pos p
    linarith
  have hv₂ : v ≤ s+s^2*(1-s)⁻¹ := by
    have h₁ := Real.log_le_sub_one_of_pos (inv_pos.mpr p)
    rw [Real.log_inv] at h₁
    have h₂ : (1-s)⁻¹-1 = s+s^2*(1-s)⁻¹ := by field_simp; ring
    linarith
  have hv₀ : 0 < v := hs.1.trans_le hv₁
  have h₁ := exponential_ratio_le hw hw' hv₀
  have h₂ : Real.exp (-((R'-R)*s+abs (w'-w)*s+(|R'-R|+|w'-w|)*(s^2*(1-s)⁻¹))) ≤ Real.exp (-((R'-R)*v))*Real.exp (-(abs (w'-w)*v)) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    have t₁ : (R'-R)*(v-s) ≤ abs (R'-R)*(s^2*(1-s)⁻¹) := mul_le_mul (le_abs_self _) (by linarith) (by linarith) (abs_nonneg _)
    have t₂ : abs (w'-w)*(v-s) ≤ abs (w'-w)*(s^2*(1-s)⁻¹) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    linarith
  have h₃ : 0 ≤ weight w R s*(w'/w) := mul_nonneg (mul_nonneg (Real.rpow_nonneg p.le _) (ratio_nonneg hw.le hs)) (div_pos hw' hw).le
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_left h₂ h₃).trans ?_
  have e₅ : weight w R s*(w'/w)*(Real.exp (-((R'-R)*v))*Real.exp (-(abs (w'-w)*v))) = Real.exp (-((R'-w)*v))/(w*s)*((1-Real.exp (-(w*v)))*(w'*Real.exp (-(abs (w'-w)*v)))) := by
    rw [weight,CoxFactors.ratio,e₁,e₁,show -((R'-w)*v) = -((R-w)*v)+-((R'-R)*v) by ring,Real.exp_add]
    field_simp [hs.1.ne']
  have e₆ : weight w' R' s = Real.exp (-((R'-w)*v))/(w*s)*(w*Real.exp (-((w-w')*v))*(1-Real.exp (-(w'*v)))) := by
    rw [weight,CoxFactors.ratio,e₁,e₁,show -((R'-w')*v) = -((R'-w)*v)+-((w-w')*v) by ring,Real.exp_add]
    field_simp [hs.1.ne']
  rw [e₅,e₆]
  exact mul_le_mul_of_nonneg_left h₁ (div_nonneg (Real.exp_pos _).le (mul_pos hw hs.1).le)

/-- The error in the logarithm of the weights. -/
def shift (w w' R R' s : ℝ) : ℝ := (R'-R)*s+abs (w'-w)*s+(abs (R'-R)+abs (w'-w))*(s^2*(1-s)⁻¹)

variable {q : ℝ → ℝ} {q₀ C α κ : ℝ}

/-- A lower bound for a norming constant by another norming constant and by the mean of the error under the first jump law. -/
theorem norming_compare_le {w w' R R' c : ℝ} (hn : Near (failed q w) (w*q₀) C α κ)
    (hn' : Near (failed q w') (w'*q₀) C α κ) (hq : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ q s) (hα : 0 < α)
      (hκ : 0 ≤ κ) (hw : 0 < w) (hw' : 0 < w')
    (hy : κ < R-w) (hy' : κ < R'-w')
    (hc : (R'-R)*HazardMoments.moment (failed q w) 1 (R-w+1)+abs (w'-w)*HazardMoments.moment (failed q w) 1 (R-w+1)+(abs (R'-R)+abs (w'-w))*HazardMoments.moment (failed q w) 2 (R-w) ≤ c*norming q w R) :
    norming q w R*(w'/w*Real.exp (-c)) ≤ norming q w' R' := by
  have i₀ := JumpMoments.integrableOn_pow_mul_one hn hα hκ 0 (y := R-w+1) (by linarith)
  have i₁ := JumpMoments.integrableOn_pow_mul_one hn hα hκ 1 (y := R-w+1) (by linarith)
  have i₂ := JumpMoments.integrableOn_pow_mul_one hn hα hκ 2 (y := R-w) hy
  have i₃ := JumpMoments.integrableOn_pow_mul_one hn' hα hκ 0 (y := R'-w'+1) (by linarith)
  have j := ((i₀.const_mul (1+c)).sub (((i₁.const_mul (R'-R)).add (i₁.const_mul (abs (w'-w)))).add (i₂.const_mul (abs (R'-R)+abs (w'-w))))).const_mul (w'/w*Real.exp (-c))
  have h₁ : ∫ s in Ioo (0 : ℝ) 1, w'/w*Real.exp (-c)*((1+c)*(s^0*(1-s)^(R-w+1-1)*failed q w s)-((R'-R)*(s^1*(1-s)^(R-w+1-1)*failed q w s)+abs (w'-w)*(s^1*(1-s)^(R-w+1-1)*failed q w s)+(abs (R'-R)+abs (w'-w))*(s^2*(1-s)^(R-w-1)*failed q w s))) =
      w'/w*Real.exp (-c)*((1+c)*norming q w R-((R'-R)*HazardMoments.moment (failed q w) 1 (R-w+1)+abs (w'-w)*HazardMoments.moment (failed q w) 1 (R-w+1)+(abs (R'-R)+abs (w'-w))*HazardMoments.moment (failed q w) 2 (R-w))) := by
    have k₀ := i₀.const_mul (1+c)
    have k₁ := i₁.const_mul (R'-R)
    have k₂ := i₁.const_mul (abs (w'-w))
    have k₃ := i₂.const_mul (abs (R'-R)+abs (w'-w))
    have k₄ : Integrable (fun s : ℝ => (R'-R)*(s^1*(1-s)^(R-w+1-1)*failed q w s)+abs (w'-w)*(s^1*(1-s)^(R-w+1-1)*failed q w s)) (volume.restrict (Ioo (0 : ℝ) 1)) := k₁.add k₂
    have k₅ : Integrable (fun s : ℝ => (R'-R)*(s^1*(1-s)^(R-w+1-1)*failed q w s)+abs (w'-w)*(s^1*(1-s)^(R-w+1-1)*failed q w s)+(abs (R'-R)+abs (w'-w))*(s^2*(1-s)^(R-w-1)*failed q w s)) (volume.restrict (Ioo (0 : ℝ) 1)) := k₄.add k₃
    rw [integral_const_mul (w'/w*Real.exp (-c)),integral_sub k₀ k₅,integral_add k₄ k₃,integral_add k₁ k₂,integral_const_mul (1+c),integral_const_mul (R'-R),integral_const_mul (abs (w'-w)),integral_const_mul (abs (R'-R)+abs (w'-w))]
    rfl
  have h₂ : w'/w*Real.exp (-c)*((1+c)*norming q w R-((R'-R)*HazardMoments.moment (failed q w) 1 (R-w+1)+abs (w'-w)*HazardMoments.moment (failed q w) 1 (R-w+1)+(abs (R'-R)+abs (w'-w))*HazardMoments.moment (failed q w) 2 (R-w))) ≤ norming q w' R' := by
    rw [← h₁]
    refine setIntegral_mono_on j i₃ measurableSet_Ioo fun s hs => ?_
    have p := sub_pos.mpr hs.2
    have hr := weight_ratio_le (R := R) (R' := R') hw hw' hs
    have e₁ : (1-s)^(R-w-1) = (1-s)^(R-w)*(1-s)⁻¹ := by rw [Real.rpow_sub p,Real.rpow_one,div_eq_mul_inv]
    have hW : 0 ≤ weight w R s*q s := mul_nonneg (mul_nonneg (Real.rpow_nonneg p.le _) (ratio_nonneg hw.le hs)) (hq s hs)
    have h₃ : Real.exp (-c)*(1+c-shift w w' R R' s) ≤ Real.exp (-shift w w' R R' s) := by
      have h₄ := Real.add_one_le_exp (c-shift w w' R R' s)
      have h₅ : Real.exp (-shift w w' R R' s) = Real.exp (-c)*Real.exp (c-shift w w' R R' s) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [h₅]
      exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    have h₆ := mul_le_mul_of_nonneg_left h₃ (mul_nonneg hW (div_pos hw' hw).le)
    have h₇ := mul_le_mul_of_nonneg_right hr (hq s hs)
    simp only [pow_zero,one_mul,add_sub_cancel_right,failed,pow_one]
    rw [e₁]
    calc _ = weight w R s*q s*(w'/w)*(Real.exp (-c)*(1+c-shift w w' R R' s)) := by unfold weight shift; ring
      _ ≤ _ := h₆
      _ = weight w R s*(w'/w*Real.exp (-shift w w' R R' s))*q s := by ring
      _ ≤ _ := h₇
      _ = _ := by unfold weight; ring
  refine le_trans ?_ h₂
  rw [mul_comm (norming q w R)]
  exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (div_pos hw' hw).le (Real.exp_pos _).le)

/-- The logarithm of the norming constant is close to the logarithm of w/R up to a constant: a one-sided bound with an explicit error, uniformly over all functions q that satisfy the condition. -/
theorem exists_norming {l A W : ℝ} {w₀ : ℝ} (hl : 0 < l) (hA : 0 ≤ A) (hC : 0 ≤ C) (hα : 0 < α)
    (hα' : α ≤ 1) (hκ : 0 ≤ κ) (hw₀ : 0 < w₀) (hW : w₀ ≤ W) :
    ∃ D Y : ℝ, 0 ≤ D ∧ 1 ≤ Y ∧ ∀ q q₀, Near q q₀ C α κ → (∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ q s) → l ≤ q₀ → q₀ ≤ A → ∀ w ∈ Icc w₀ W, ∀ w' ∈ Icc w₀ W, ∀ R R', Y ≤ R → Y ≤ R' →
      0 < norming q w R ∧ norming q w R*(w'/w*Real.exp (-((R'-R)/R+D*(abs (R'-R)*(R^(-α)/R)+abs (w'-w)/R)))) ≤ norming q w' R' := by
  have hW₀ := hw₀.trans_le hW
  obtain ⟨C',hC'⟩ : ∃ C', C' = (1+W)*C+A*(W*(1+W)) := ⟨_,rfl⟩
  have hC₀ : 0 ≤ C' := by rw [hC']; positivity
  have hκ' : 0 ≤ κ+1 := by linarith
  obtain ⟨D₀,hD₀,h₀⟩ := exists_scaled_moment (a := w₀*l) (by positivity) hC₀ hα hα' hκ' 0
  obtain ⟨D₂,hD₂,h₂⟩ := exists_scaled_moment (a := w₀*l) (by positivity) hC₀ hα hα' hκ' 2
  obtain ⟨D₁,Y₁,hD₁,hY₁,h₁⟩ := exists_moment_ratio (a := w₀*l) (by positivity) hC₀ hα hα' hκ' 1
  have ht : Tendsto (fun y : ℝ => D₀*y^(-α)) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop hα).const_mul D₀
    rwa [mul_zero] at this
  obtain ⟨Y₂,hY₂⟩ := eventually_atTop.mp (ht.eventually (ge_mem_nhds (show (0 : ℝ) < 1/2 by norm_num)))
  refine ⟨1+(4*D₁+2*(1+W))+32*(2+D₂),max (max 1 (2*W)) (max (Y₁+W) (max (Y₂+W) (2*(κ+1+1)+W))),by positivity,(le_max_left _ _).trans (le_max_left _ _),fun q q₀ h hq hlq hqA w hw w' hw' R R' hR hR' => ?_⟩
  simp only [max_le_iff] at hR hR'
  obtain ⟨⟨r₁,r₂⟩,r₃,r₄,r₅⟩ := hR
  obtain ⟨⟨r₁',r₂'⟩,r₃',r₄',r₅'⟩ := hR'
  have hwp := hw₀.trans_le hw.1
  have hwp' := hw₀.trans_le hw'.1
  have hq₀ : |q₀| ≤ A := by rwa [abs_of_pos (hl.trans_le hlq)]
  have n₁ : Near (failed q w) (w*q₀) C' α (κ+1) := hC' ▸ failed_near h hq₀ hC hα' hκ hwp hw.2
  have n₂ : Near (failed q w') (w'*q₀) C' α (κ+1) := hC' ▸ failed_near h hq₀ hC hα' hκ hwp' hw'.2
  have ha : w₀*l ≤ w*q₀ := mul_le_mul hw.1 hlq hl.le hwp.le
  have hp₀ : 0 < w*q₀ := mul_pos hwp (hl.trans_le hlq)
  have hw₂ := hw.2
  have hw₂' := hw'.2
  obtain ⟨hm,m₁⟩ := h₁ (R-w+1) (by linarith) _ _ ha n₁
  have m₀ := h₀ (R-w+1) (by linarith) _ _ ha n₁
  have m₂ := h₂ (R-w) (by linarith) _ _ ha n₁
  have m₀' := m₀.trans (hY₂ (R-w+1) (by linarith))
  have hR₀ : 0 < R := by linarith
  have y₁ : R/2 ≤ R-w := by linarith
  have y₂ : 0 < R-w := by linarith
  have y₃ : 0 < R-w+1 := by linarith
  have e₀ : R⁻¹ ≤ R^(-α) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le r₁ (by linarith)
  have e₁ : (R-w+1)^(-α) ≤ 2*R^(-α) := by
    have t₁ : (R-w+1)^(-α) ≤ (R/2)^(-α) := Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have t₂ : (R/2)^(-α) = 2^α*R^(-α) := by rw [Real.div_rpow hR₀.le (by norm_num),Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) α,div_inv_eq_mul,mul_comm]
    have t₃ : (2 : ℝ)^α ≤ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) hα'
      rwa [Real.rpow_one] at this
    rw [t₂] at t₁
    exact t₁.trans (mul_le_mul_of_nonneg_right t₃ (Real.rpow_nonneg hR₀.le _))
  have hρ : 0 ≤ R^(-α) := Real.rpow_nonneg hR₀.le _
  refine ⟨hm,norming_compare_le n₁ n₂ hq hα hκ' hwp hwp' (by linarith) (by linarith) ?_⟩
  obtain ⟨Z,hZ⟩ : ∃ Z, Z = norming q w R := ⟨_,rfl⟩
  obtain ⟨M,hM⟩ : ∃ M, M = HazardMoments.moment (failed q w) 1 (R-w+1) := ⟨_,rfl⟩
  obtain ⟨V,hV⟩ : ∃ V, V = HazardMoments.moment (failed q w) 2 (R-w) := ⟨_,rfl⟩
  have hZ' : HazardMoments.moment (failed q w) 0 (R-w+1) = Z := hZ.symm
  rw [hZ'] at hm m₁ m₀'
  rw [← hM] at m₁ ⊢
  rw [← hV] at m₂ ⊢
  rw [← hZ]
  have b₁ : |M/Z-R⁻¹| ≤ (4*D₁+2*(1+W))*(R^(-α)/R) := by
    have t₁ : |M/Z-(R-w+1)⁻¹| ≤ 4*D₁*(R^(-α)/R) := by
      have t₂ : M/Z-(R-w+1)⁻¹ = ((R-w+1)^1*(M/Z)-(Nat.factorial 1 : ℝ))/(R-w+1) := by
        rw [Nat.factorial_one,Nat.cast_one,pow_one]
        field_simp
      rw [t₂,abs_div,abs_of_pos y₃,div_le_iff₀ y₃]
      refine (m₁.trans (mul_le_mul_of_nonneg_left e₁ hD₁)).trans ?_
      have t₃ : R^(-α)*(R/2) ≤ R^(-α)*(R-w+1) := mul_le_mul_of_nonneg_left (by linarith) hρ
      calc _ = 4*D₁*(R^(-α)*(R/2)/R) := by field_simp; ring
        _ ≤ 4*D₁*(R^(-α)*(R-w+1)/R) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right t₃ hR₀.le) (by positivity)
        _ = _ := by ring
    have t₄ : |(R-w+1)⁻¹-R⁻¹| ≤ 2*(1+W)*(R^(-α)/R) := by
      have t₅ : (R-w+1)⁻¹-R⁻¹ = (w-1)/(R-w+1)*R⁻¹ := by field_simp; ring
      rw [t₅,abs_mul,abs_of_pos (inv_pos.mpr hR₀),abs_div,abs_of_pos y₃]
      have t₆ : |w-1| ≤ 1+W := abs_le.mpr ⟨by linarith,by linarith⟩
      have t₇ : |w-1|/(R-w+1) ≤ 2*(1+W)*R^(-α) := by
        rw [div_le_iff₀ y₃]
        have t₈ : 1/2 ≤ R^(-α)*(R-w+1) := by
          calc (1 : ℝ)/2 = R⁻¹*(R/2) := by field_simp
            _ ≤ _ := mul_le_mul e₀ (by linarith) (by positivity) hρ
        have t₉ := mul_le_mul_of_nonneg_left t₈ (show 0 ≤ 2*(1+W) by positivity)
        linarith
      calc _ ≤ 2*(1+W)*R^(-α)*R⁻¹ := mul_le_mul_of_nonneg_right t₇ (inv_nonneg.mpr hR₀.le)
        _ = _ := by ring
    calc _ = |(M/Z-(R-w+1)⁻¹)+((R-w+1)⁻¹-R⁻¹)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add t₁ t₄)
      _ = _ := by ring
  have hV₀ : 0 ≤ V := by
    rw [hV]
    exact setIntegral_nonneg measurableSet_Ioo fun s hs => mul_nonneg (mul_nonneg (pow_nonneg hs.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)) (mul_nonneg (ratio_nonneg hwp.le hs) (hq s hs))
  have b₂ : V/Z ≤ 32*(2+D₂)*(R⁻¹*R⁻¹) := by
    have t₁ : (R-w)^3*V/(w*q₀) ≤ 2+D₂ := by
      have t₂ := (abs_le.mp m₂).2
      have t₃ : (R-w)^(-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
      have t₄ := mul_le_mul_of_nonneg_left t₃ hD₂
      norm_num [Nat.factorial] at t₂
      linarith
    have t₅ : 1/2 ≤ (R-w+1)*Z/(w*q₀) := by
      have := (abs_le.mp m₀').1
      norm_num at this
      linarith
    rw [div_le_iff₀ hp₀] at t₁
    rw [le_div_iff₀ hp₀] at t₅
    have t₆ : (R/2)^3*V ≤ (R-w)^3*V := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) y₁ 3) hV₀
    have t₇ : (R-w+1)*Z ≤ 2*R*Z := mul_le_mul_of_nonneg_right (by linarith) hm.le
    have t₈ : (R/2)^3*V ≤ (2+D₂)*(4*R*Z) := (t₆.trans t₁).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    rw [div_le_iff₀ hm]
    have t₉ : V = (R/2)^3*V*(8*(R⁻¹*R⁻¹*R⁻¹)) := by field_simp; ring
    rw [t₉]
    calc _ ≤ (2+D₂)*(4*R*Z)*(8*(R⁻¹*R⁻¹*R⁻¹)) := mul_le_mul_of_nonneg_right t₈ (by positivity)
      _ = _ := by field_simp; ring
  have b₃ : R⁻¹*R⁻¹ ≤ R^(-α)/R := by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right e₀ (inv_nonneg.mpr hR₀.le)
  have b₄ : R^(-α)/R ≤ R⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hR₀.le) (Real.rpow_le_one_of_one_le_of_nonpos r₁ (by linarith))
  rw [← div_le_iff₀ hm]
  obtain ⟨ξ,hξ⟩ : ∃ ξ, ξ = R^(-α)/R := ⟨_,rfl⟩
  rw [← hξ] at b₁ b₃ b₄ ⊢
  have hξ₀ : 0 ≤ ξ := by rw [hξ]; positivity
  have c₁ : (R'-R)*(M/Z) ≤ (R'-R)/R+abs (R'-R)*((4*D₁+2*(1+W))*ξ) := by
    have t₁ : (R'-R)*(M/Z-R⁻¹) ≤ abs (R'-R)*((4*D₁+2*(1+W))*ξ) := (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left b₁ (abs_nonneg _)))
    have t₂ : (R'-R)*(M/Z) = (R'-R)/R+(R'-R)*(M/Z-R⁻¹) := by ring
    linarith
  have c₂ : abs (w'-w)*(M/Z) ≤ abs (w'-w)*((1+(4*D₁+2*(1+W)))*R⁻¹) := by
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have t₁ := (abs_le.mp b₁).2
    have t₂ := mul_le_mul_of_nonneg_left b₄ (show 0 ≤ 4*D₁+2*(1+W) by positivity)
    linarith
  have c₃ : abs (R'-R)*(V/Z) ≤ abs (R'-R)*(32*(2+D₂)*ξ) := mul_le_mul_of_nonneg_left (b₂.trans (mul_le_mul_of_nonneg_left b₃ (by positivity))) (abs_nonneg _)
  have c₄ : abs (w'-w)*(V/Z) ≤ abs (w'-w)*(32*(2+D₂)*R⁻¹) := mul_le_mul_of_nonneg_left (b₂.trans (mul_le_mul_of_nonneg_left (b₃.trans b₄) (by positivity))) (abs_nonneg _)
  have c₅ : 0 ≤ abs (R'-R)*ξ := mul_nonneg (abs_nonneg _) hξ₀
  calc _ = (R'-R)*(M/Z)+abs (w'-w)*(M/Z)+(abs (R'-R)*(V/Z)+abs (w'-w)*(V/Z)) := by ring
    _ ≤ (R'-R)/R+abs (R'-R)*((4*D₁+2*(1+W))*ξ)+abs (w'-w)*((1+(4*D₁+2*(1+W)))*R⁻¹)+(abs (R'-R)*(32*(2+D₂)*ξ)+abs (w'-w)*(32*(2+D₂)*R⁻¹)) := add_le_add (add_le_add c₁ c₂) (add_le_add c₃ c₄)
    _ ≤ (R'-R)/R+abs (R'-R)*((4*D₁+2*(1+W))*ξ)+abs (w'-w)*((1+(4*D₁+2*(1+W)))*R⁻¹)+(abs (R'-R)*(32*(2+D₂)*ξ)+abs (w'-w)*(32*(2+D₂)*R⁻¹))+abs (R'-R)*ξ := le_add_of_nonneg_right c₅
    _ = _ := by ring

end NonparametricBayes.CoxNorming
end
