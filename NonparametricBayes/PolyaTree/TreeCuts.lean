/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.SpikeTreeLimit
public import NonparametricBayes.PolyaTree.SpikeWeights

/-! # Cutoff depths for spike-and-slab trees
Castillo and Mismer, arXiv:1911.12106v2, (11), p. 6, and Theorem 5, pp. 21–23 of the PDF. There are depths of logarithmic order beyond which all splits are fair with probability tending to one. At these depths the scaled Haar coefficients of the truth are at most of the order √(log n).
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal unitInterval Topology
namespace NonparametricBayes

variable {α C κ : ℝ} {w : ℕ → ℕ → I}

theorem exists_cuts (hα : 0 < α) (hC : 0 < C) (hκ : 2*log 2 < κ) (hw : DecayingWeights w κ) :
    ∃ J : ℕ → ℕ, ∃ δ > (0:ℝ), ∃ β < (1:ℝ), ∃ e : ℕ → ℝ≥0∞, Tendsto e atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => (2:ℝ)^J n*(log n/n)) atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop,
        δ*log n ≤ J n ∧ (2:ℝ)^J n ≤ (n:ℝ)^β ∧ n*(((2:ℝ)^(-α))^J n)^2/2^J n ≤ log n ∧
          deepTail (w n) α C n (J n) ≤ e n := by
  obtain ⟨W,hW,hw₁⟩ := hw.upper
  let γ := 1/(1+2*α)
  have hγ : 0 < γ := by positivity
  have hγ₁ : γ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let q := √(2*exp (-(κ/2)))
  have hq₀ : 0 < q := by positivity
  have hq : q < 1 := by
    have h : exp (-(κ/2)) < exp (-log 2) := exp_lt_exp.mpr (by linarith)
    rw [exp_neg (log 2),exp_log two_pos] at h
    rw [← sqrt_one]
    exact sqrt_lt_sqrt (by positivity) (by linarith)
  have hq₁ : 0 < 1-q := by linarith
  have hl : 0 < log 2 := log_pos one_lt_two
  let s := -log q/log 2
  have hs : 0 < s := div_pos (neg_pos.mpr (log_neg hq₀ hq)) hl
  have hqs : q = (2:ℝ)^(-s) := by
    rw [rpow_def_of_pos two_pos]
    have h : log 2*-s = log q := by simp only [s]; field_simp
    rw [h,exp_log hq₀]
  let G := max 1 (4*C^3/(γ*s))
  have hG : 1 ≤ G := le_max_left _ _
  have hG₀ : 0 < G := one_pos.trans_le hG
  have hG₁ : 2*C^3/G ≤ γ*s/2 := by
    have h := (div_le_iff₀ (by positivity : 0 < γ*s)).mp (le_max_right 1 (4*C^3/(γ*s)))
    rw [div_le_iff₀ hG₀]
    change 4*C^3 ≤ G*(γ*s) at h
    linarith
  let z := fun n : ℕ => log n/(n:ℝ)
  let V := √(2*W)*(1-q)⁻¹
  let f := fun n : ℕ => V*(log n/(n:ℝ)^(1/2:ℝ))^(γ*s)
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun n : ℕ => log n/(n:ℝ)^(1/2:ℝ)) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).tendsto_div_nhds_zero).comp hn
  have hf : Tendsto f atTop (𝓝 0) := by
    have h := (((continuous_rpow_const (by positivity : 0 ≤ γ*s)).tendsto 0).comp hr).const_mul V
    rw [zero_rpow (by positivity),mul_zero] at h
    exact h
  have hlog : Tendsto (fun n : ℕ => log n) atTop atTop := tendsto_log_atTop.comp hn
  let δ := γ/(2*log 2)
  have hδ : 0 < δ := by positivity
  have hκ₁ : 0 < κ := by linarith
  have e₆ : ∀ᶠ n : ℕ in atTop, W*exp (-(κ*(δ*log n))) < 1/2 := by
    have h := (tendsto_exp_neg_atTop_nhds_zero.comp ((hlog.const_mul_atTop hδ).const_mul_atTop hκ₁)).const_mul W
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds (by norm_num))
  have key : ∀ᶠ n : ℕ in atTop, ∃ J : ℕ, δ*log n ≤ J ∧ (2:ℝ)^J ≤ (n:ℝ)^γ ∧
      n*(((2:ℝ)^(-α))^J)^2/2^J ≤ log n ∧ deepTail (w n) α C n J ≤ ENNReal.ofReal (f n) := by
    filter_upwards [hlog.eventually_ge_atTop (2^(1+2*α)*G),hr.eventually (gt_mem_nhds one_pos),e₆,hw₁ δ hδ,
      eventually_ge_atTop 2,hlog.eventually_ge_atTop 1] with n h₄ h₅ h₆ h₇ hn₂ hl₁
    have hn₀ : (0:ℝ) < n := by positivity
    have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast (by lia : 1 ≤ n)
    have hl₀ : 0 < log n := one_pos.trans_le hl₁
    have hz₀ : 0 < z n := div_pos hl₀ hn₀
    let y := cutSize α G (z n)
    have hr₀ : (0:ℝ) < (n:ℝ)^(1/2:ℝ) := by positivity
    have hrr : (n:ℝ)^(1/2:ℝ)*(n:ℝ)^(1/2:ℝ) = n := by
      rw [← rpow_add hn₀]
      norm_num
    have hy₁ : (n:ℝ)^(1/2:ℝ) ≤ G/z n := by
      have h : log n ≤ (n:ℝ)^(1/2:ℝ) := ((div_lt_one hr₀).mp h₅).le
      rw [le_div_iff₀ hz₀]
      simp only [z]
      rw [mul_div_assoc',div_le_iff₀ hn₀]
      nlinarith
    have hy : 1 ≤ y := one_le_rpow ((one_le_rpow hn₁ (by norm_num)).trans hy₁) hγ.le
    have hy₃ : 2*y ≤ (n:ℝ)^γ := by
      have h : 2 = ((2:ℝ)^(1+2*α))^γ := by
        rw [← rpow_mul two_pos.le,mul_one_div_cancel (by positivity),rpow_one]
      have h' : 2*y = (2^(1+2*α)*(G/z n))^γ := by
        rw [mul_rpow (by positivity) (by positivity),← h]
        rfl
      rw [h']
      refine rpow_le_rpow (by positivity) ?_ hγ.le
      simp only [z]
      rw [div_div_eq_mul_div,mul_div_assoc',div_le_iff₀ hl₀]
      nlinarith
    obtain ⟨J,hJ₁,hJ₂⟩ := exists_cut hy
    have hJ₅ : δ*log n ≤ J := by
      have h : ((n:ℝ)^(1/2:ℝ))^γ ≤ 2^J := (rpow_le_rpow hr₀.le hy₁ hγ.le).trans hJ₁
      have h' := log_le_log (by positivity) h
      rw [log_pow,log_rpow hr₀,log_rpow hn₀] at h'
      simp only [δ]
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      linarith
    have b₁ (k : ℕ) (hk : J ≤ k) : (w n k:ℝ) ≤ W*exp (-(κ*k)) := h₇ k (hJ₅.trans (Nat.cast_le.mpr hk))
    have b₂ (k : ℕ) (hk : J ≤ k) : (w n k:ℝ) ≤ 1/2 := by
      refine (b₁ k hk).trans (le_trans ?_ h₆.le)
      have h := hJ₅.trans (Nat.cast_le.mpr hk)
      gcongr
    have b₃ : (n:ℝ)*(((2:ℝ)^(-α))^J)^2/2^J ≤ log n/G := by
      have h := mul_le_mul_of_nonneg_left (cut_signal_le hα hG₀ hz₀ hJ₁) hn₀.le
      rw [mul_div_assoc]
      refine h.trans_eq ?_
      simp only [z]
      field_simp
    refine ⟨J,hJ₅,hJ₂.trans hy₃,b₃.trans (div_le_self hl₀.le hG),
      (deep_tail_le hC.le hW.le hκ hα b₂ b₁ b₃).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have c₁ : exp (2*C^3*(log n/G)) ≤ ((n:ℝ)^(1/2:ℝ))^(γ*s) := by
      rw [← rpow_mul hn₀.le,rpow_def_of_pos hn₀]
      refine exp_le_exp.mpr ?_
      have h := mul_le_mul_of_nonneg_right hG₁ hl₀.le
      calc _ = 2*C^3/G*log n := by ring
        _ ≤ _ := h.trans_eq (by ring)
    have c₂ : q^J ≤ (z n)^(γ*s) := by
      rw [hqs]
      refine (cut_power_le hG₀ hz₀ hJ₁ hs.le).trans ?_
      rw [show s/(1+2*α) = γ*s by simp only [γ]; ring]
      exact rpow_le_rpow (by positivity) (div_le_self hz₀.le hG) (by positivity)
    have c₃ : (n:ℝ)^(1/2:ℝ)*z n = log n/(n:ℝ)^(1/2:ℝ) := by
      simp only [z]
      rw [eq_div_iff hr₀.ne',mul_right_comm,hrr]
      field_simp
    simp only [f]
    rw [← c₃,mul_rpow hr₀.le hz₀.le]
    calc _ ≤ √(2*W)*((n:ℝ)^(1/2:ℝ))^(γ*s)*(z n)^(γ*s)*(1-q)⁻¹ := by gcongr
      _ = _ := by simp only [V]; ring
  classical
  let J := fun n : ℕ => if h : ∃ J : ℕ, δ*log n ≤ J ∧ (2:ℝ)^J ≤ (n:ℝ)^γ ∧
      n*(((2:ℝ)^(-α))^J)^2/2^J ≤ log n ∧ deepTail (w n) α C n J ≤ ENNReal.ofReal (f n) then h.choose else 0
  have hJ : ∀ᶠ n : ℕ in atTop, δ*log n ≤ J n ∧ (2:ℝ)^J n ≤ (n:ℝ)^γ ∧
      n*(((2:ℝ)^(-α))^J n)^2/2^J n ≤ log n ∧ deepTail (w n) α C n (J n) ≤ ENNReal.ofReal (f n) := by
    filter_upwards [key] with n h
    simp only [J]
    rw [dite_eq_left h]
    exact h.choose_spec
  refine ⟨J,δ,hδ,γ,hγ₁,fun n => ENNReal.ofReal (f n),?_,?_,hJ⟩
  · have h := ENNReal.tendsto_ofReal hf
    rwa [ENNReal.ofReal_zero] at h
  · have h₁ : Tendsto (fun n : ℕ => log n/(n:ℝ)^(1-γ)) atTop (𝓝 0) :=
      ((isLittleO_log_rpow_atTop (by linarith : 0 < 1-γ)).tendsto_div_nhds_zero).comp hn
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁ ?_ ?_
    · exact Eventually.of_forall fun n => mul_nonneg (by positivity) (div_nonneg (log_natCast_nonneg n) n.cast_nonneg)
    · filter_upwards [hJ,eventually_ge_atTop 1] with n h h'
      have hn₀ : (0:ℝ) < n := by exact_mod_cast h'
      refine (mul_le_mul_of_nonneg_right h.2.1 (div_nonneg (log_natCast_nonneg n) hn₀.le)).trans_eq ?_
      rw [rpow_sub hn₀,rpow_one]
      field_simp

/-- The printed depth is small enough for uniform control of the counts. -/
theorem tendsto_two_pow_balancedDepth_mul_log :
    Tendsto (fun n : ℕ => (2:ℝ)^balancedDepth n*(log n/n)) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => log n) atTop atTop := tendsto_log_atTop.comp hn
  have h₁ : Tendsto (fun n : ℕ => 4*(log n)⁻¹) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp hlog).const_mul 4
    rwa [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁ ?_ ?_
  · exact Eventually.of_forall fun n => mul_nonneg (by positivity) (div_nonneg (log_natCast_nonneg n) n.cast_nonneg)
  · filter_upwards
      [deepEnough_balancedDepth (1/2) (by norm_num),hlog.eventually_ge_atTop 1,
        eventually_ge_atTop 1] with n h₂ h₃ h₄
    have hn₀ : (0:ℝ) < n := by exact_mod_cast h₄
    have hl : 0 < log n := one_pos.trans_le h₃
    have h₅ : 2^balancedDepth n*balancedDepth n^2 ≤ n :=
      Nat.findGreatest_spec (P := fun l => 2^l*l^2 ≤ n) (m := 0) (Nat.zero_le _) (by simp)
    have h₆ : (2:ℝ)^balancedDepth n*(balancedDepth n:ℝ)^2 ≤ n := by exact_mod_cast h₅
    have h₇ := log_le_log (by positivity) h₂.le
    rw [log_rpow hn₀,log_pow] at h₇
    have h₈ : log n/2 ≤ balancedDepth n := by
      have h : (balancedDepth n:ℝ)*log 2 ≤ balancedDepth n :=
        mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [log_two_lt_d9])
      linarith
    have h₉ : (2:ℝ)^balancedDepth n*(log n/2)^2 ≤ n := by
      refine le_trans ?_ h₆
      gcongr
    rw [mul_div_assoc',div_le_iff₀ hn₀,← sub_nonneg]
    have ha : 4*(log n)⁻¹*n-2^balancedDepth n*log n =
        4*(log n)⁻¹*(n-2^balancedDepth n*(log n/2)^2) := by
      field_simp
      ring
    rw [ha]
    exact mul_nonneg (by positivity) (by linarith)

end NonparametricBayes
