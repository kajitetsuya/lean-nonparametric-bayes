/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.SpikeTreeRate
public import NonparametricBayes.PolyaTree.TreeCutoff

/-! # Contraction rate of spike-and-slab trees
Castillo and Mismer, arXiv:1911.12106v2, Theorem 2, p. 9 of the PDF. The posterior contracts at the rate (log n/n)^(α/(1+2α)) in the uniform norm with a fixed constant, uniformly over the class of truths. The weights can depend on the sample size. At depths k ≥ δ log n they are at most a constant times e^(-κk) with κ > 2 log 2, for every δ > 0. At depths k with 2^k ≤ n^β and β < 1 they are at least a fixed negative power of n. The exponent α can exceed one. The class is then defined by the decay of the Haar coefficients, not by smoothness.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal unitInterval Topology
namespace NonparametricBayes

/-- Weights with exponential decay in the depth and a polynomial lower bound in the sample size. -/
structure DecayingWeights (w : ℕ → ℕ → I) (κ : ℝ) : Prop where
  upper : ∃ W : ℝ, 0 < W ∧ ∀ δ > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, δ*log n ≤ k → (w n k:ℝ) ≤ W*exp (-(κ*k))
  lower : ∃ B : ℝ, 0 < B ∧ ∀ β < (1:ℝ), ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (2:ℝ)^k ≤ (n:ℝ)^β → (n:ℝ)^(-B) ≤ w n k

section Deep

variable {w : ℕ → I} {α C W κ T : ℝ} {n J : ℕ}

theorem weight_ratio_le {v : I} (hv : (v:ℝ) ≤ 1/2) :
    (ENNReal.ofReal v/ENNReal.ofReal (1-v))^(1/2:ℝ) ≤ ENNReal.ofReal √(2*v) := by
  have h₀ : (0:ℝ) ≤ v := v.2.1
  have h₁ : ENNReal.ofReal v/ENNReal.ofReal (1-v) ≤ ENNReal.ofReal (2*v) := by
    rw [← ENNReal.ofReal_div_of_pos (by linarith)]
    refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by linarith)).mpr ?_)
    nlinarith
  refine (ENNReal.rpow_le_rpow h₁ (by norm_num)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),← sqrt_eq_rpow]

/-- The deep part of the error is geometric in the cutoff. -/
theorem deep_tail_le (hC : 0 ≤ C) (hW : 0 ≤ W) (hκ : 2*log 2 < κ) (hα : 0 < α) (h₁ : ∀ k, J ≤ k → (w k:ℝ) ≤ 1/2)
    (h₂ : ∀ k, J ≤ k → (w k:ℝ) ≤ W*exp (-(κ*k))) (hT : n*(((2:ℝ)^(-α))^J)^2/2^J ≤ T) :
    deepTail w α C n J ≤ ENNReal.ofReal (√(2*W)*exp (2*C^3*T)*√(2*exp (-(κ/2)))^J*(1-√(2*exp (-(κ/2))))⁻¹) := by
  let r := 2*exp (-(κ/2))
  let q := √r
  have hr : r < 1 := by
    have h : exp (-(κ/2)) < exp (-log 2) := exp_lt_exp.mpr (by linarith)
    rw [exp_neg (log 2),exp_log two_pos] at h
    simp only [r]
    linarith
  have hr₀ : 0 < r := by positivity
  have hq₀ : 0 ≤ q := sqrt_nonneg _
  have hq : q < 1 := by
    rw [← sqrt_one]
    exact sqrt_lt_sqrt hr₀.le hr
  let E := √(2*W)*exp (2*C^3*T)*q^J
  have hE : 0 ≤ E := by positivity
  have hs : Summable fun k : ℕ => E*q^k := (summable_geometric_of_lt_one hq₀ hq).mul_left E
  change _ ≤ ENNReal.ofReal (E*(1-q)⁻¹)
  rw [← tsum_geometric_of_lt_one hq₀ hq,← tsum_mul_left,ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs]
  refine tsum_le_tsum fun k => ?_
  split
  · exact zero_le
  rename_i hk
  have hk := not_lt.mp hk
  obtain ⟨hb₀,hb₁⟩ := dyadic_decay_mem_Ioo hα
  have h₃ : (n:ℝ)*(((2:ℝ)^(-α))^k)^2/2^k ≤ T := by
    refine le_trans ?_ hT
    have h₄ : ((2:ℝ)^(-α))^k ≤ ((2:ℝ)^(-α))^J := pow_le_pow_of_le_one hb₀.le hb₁.le hk
    have h₅ : (2:ℝ)^J ≤ 2^k := pow_le_pow_right₀ one_le_two hk
    gcongr
  have h₄ : √(2*(w k:ℝ)) ≤ √(2*W)*exp (-(κ/2))^k := by
    rw [← exp_natCast_mul]
    have h₅ : exp (k*-(κ/2)) = √(exp (-(κ*k))) := by
      rw [← exp_half]
      congr 1
      ring
    rw [h₅,← sqrt_mul (by positivity)]
    refine sqrt_le_sqrt ?_
    nlinarith [h₂ k hk]
  have h₅ : r^k ≤ q^J*q^k := by
    have h₆ : r = q*q := (mul_self_sqrt hr₀.le).symm
    rw [h₆,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq₀ hq.le hk) (by positivity)
  calc (2:ℝ≥0∞)^k*((ENNReal.ofReal (w k)/ENNReal.ofReal (1-w k))^(1/2:ℝ)*
        ENNReal.ofReal (exp (2*C^3*(n*(((2:ℝ)^(-α))^k)^2/2^k)))) ≤
      ENNReal.ofReal (2^k)*(ENNReal.ofReal (√(2*W)*exp (-(κ/2))^k)*ENNReal.ofReal (exp (2*C^3*T))) := by
        rw [ENNReal.ofReal_pow two_pos.le,ENNReal.ofReal_ofNat]
        refine mul_le_mul_right
            (mul_le_mul' ((weight_ratio_le (h₁ k hk)).trans (ENNReal.ofReal_le_ofReal h₄)) ?_) _
        exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h₃ (by positivity)))
    _ = ENNReal.ofReal (√(2*W)*exp (2*C^3*T)*r^k) := by
        rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
        congr 1
        simp only [r,mul_pow]
        ring
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [E]
        rw [mul_assoc _ (q^J)]
        exact mul_le_mul_of_nonneg_left h₅ (by positivity)

end Deep

section Cutoff

variable {α C K G z : ℝ} {J : ℕ}

/-- The balancing number of cells. -/
def cutSize (α G z : ℝ) : ℝ := (G/z)^(1/(1+2*α))

theorem exists_cut {y : ℝ} (hy : 1 ≤ y) : ∃ J : ℕ, y ≤ 2^J ∧ 2^J ≤ 2*y := by
  obtain ⟨m,h₁,h₂⟩ := exists_nat_pow_near hy one_lt_two
  exact ⟨m+1,h₂.le,by rw [pow_succ']; linarith⟩

theorem cut_power_le (hG : 0 < G) (hz : 0 < z) (h : cutSize α G z ≤ 2^J) {s : ℝ} (hs : 0 ≤ s) :
    ((2:ℝ)^(-s))^J ≤ (z/G)^(s/(1+2*α)) := by
  have hy : 0 < cutSize α G z := rpow_pos_of_pos (by positivity) _
  calc ((2:ℝ)^(-s))^J = ((2:ℝ)^J)^(-s) := by
        rw [← rpow_mul_natCast two_pos.le,mul_comm,rpow_natCast_mul two_pos.le]
    _ ≤ cutSize α G z^(-s) := rpow_le_rpow_of_nonpos hy h (by linarith)
    _ = _ := by
        rw [cutSize,← rpow_mul (by positivity),← inv_div z G,inv_rpow (by positivity),← rpow_neg (by positivity)]
        congr 1
        ring

theorem cut_signal_le (hα : 0 < α) (hG : 0 < G) (hz : 0 < z) (h : cutSize α G z ≤ 2^J) :
    (((2:ℝ)^(-α))^J)^2/2^J ≤ z/G := by
  have h₁ := cut_power_le hG hz h (s := 1+2*α) (by linarith)
  rw [div_self (by linarith),rpow_one] at h₁
  refine le_trans (le_of_eq ?_) h₁
  have h₂ : (2:ℝ)^(-(1+2*α)) = ((2:ℝ)^(-α))^2/2 := by
    rw [← rpow_mul_natCast two_pos.le,show -(1+2*α) = -α*(2:ℕ)-1 by push_cast; ring,rpow_sub_one two_pos.ne']
  rw [h₂,div_pow,← pow_mul,← pow_mul,mul_comm]

theorem cut_variance_le (hα : 0 < α) (hG : 0 < G) (hz : 0 < z) (h : 2^J ≤ 2*cutSize α G z) :
    √(2^J*z) ≤ √(2*G^(1/(1+2*α)))*z^(α/(1+2*α)) := by
  have h₁ : z^(α/(1+2*α)) = √(z^(2*α/(1+2*α))) := by
    rw [sqrt_eq_rpow,← rpow_mul hz.le]
    congr 1
    ring
  rw [h₁,← sqrt_mul (by positivity)]
  refine sqrt_le_sqrt ((mul_le_mul_of_nonneg_right h hz.le).trans_eq ?_)
  rw [cutSize,div_rpow hG.le hz.le]
  have h₂ : z^(2*α/(1+2*α)) = z/z^(1/(1+2*α)) := by
    rw [show 2*α/(1+2*α) = 1-1/(1+2*α) by field_simp; ring,rpow_sub hz,rpow_one]
  rw [h₂]
  ring

/-- The constant of the density error at the balancing cutoff. -/
def cutConstant (α C K G : ℝ) : ℝ := 3*K*√(2*G^(1/(1+2*α)))+C/(1-(2:ℝ)^(-α))

theorem tree_error_le (hα : 0 < α) (hC : 0 ≤ C) (hK : 0 ≤ K) (hG : 1 ≤ G) (hz : 0 < z) (h₁ : cutSize α G z ≤ 2^J)
    (h₂ : 2^J ≤ 2*cutSize α G z) (h₃ : cutConstant α C K G*z^(α/(1+2*α)) ≤ 1) :
    treeError α C K z J ≤ 2*C*cutConstant α C K G*exp (2*(C/(1-(2:ℝ)^(-α))+1))*z^(α/(1+2*α)) := by
  have hb : 0 < 1-(2:ℝ)^(-α) := by linarith [(dyadic_decay_mem_Ioo hα).2]
  have hG₀ : 0 < G := one_pos.trans_le hG
  have h₄ : ((2:ℝ)^(-α))^J ≤ z^(α/(1+2*α)) :=
    (cut_power_le hG₀ hz h₁ hα.le).trans
      (rpow_le_rpow (by positivity) (div_le_self hz.le hG) (by positivity))
  have h₅ : 3*K*√(2^J*z)+C*((2:ℝ)^(-α))^J/(1-(2:ℝ)^(-α)) ≤ cutConstant α C K G*z^(α/(1+2*α)) := by
    rw [cutConstant,add_mul]
    refine add_le_add ?_ ?_
    · rw [mul_assoc (3*K)]
      exact mul_le_mul_of_nonneg_left (cut_variance_le hα hG₀ hz h₂) (by positivity)
    · rw [div_mul_eq_mul_div]
      gcongr
  have h₆ : 0 ≤ cutConstant α C K G := by unfold cutConstant; positivity
  simp only [treeError]
  calc _ ≤ 2*C*(cutConstant α C K G*z^(α/(1+2*α)))*exp (2*(C/(1-(2:ℝ)^(-α))+1)) := by
        gcongr
        exact h₅.trans h₃
    _ = _ := by ring

end Cutoff

variable {ν : Measure (Bool → ℝ)} [IsProbabilityMeasure ν] {α c C κ κ₀ : ℝ} {w : ℕ → ℕ → I}

/-- The posterior contracts at the optimal rate in the uniform norm, uniformly over the class of truths. -/
theorem exists_spike_rate (hα : 0 < α) (hc : 0 < c) (hC : 0 < C)
    (hν : ∀ᵐ p ∂ν, (∀ i, 0 < p i) ∧ ∑ i, p i = 1)
    (hκ₀ : 0 < κ₀) (ht : ThickSlab ν (c/(4*C)) κ₀) (hκ : 2*log 2 < κ) (hw : DecayingWeights w κ) :
    ∃ M : ℝ, 0 < M ∧ ∃ e : ℕ → ℝ≥0∞, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (P : Measure (ℕ → Bool)) [IsProbabilityMeasure P], RegularPathTruth P α c C →
        (nodePosterior (spikeTree (w n) ν) n ∘ₘ sampleLaw P n)
          {u | ¬∀ l, |2^l.length*binaryMass (dirichletTree Bool u) l-2^l.length*binaryMass P l| ≤
            M*holderSupRate α n} ≤ e n := by
  obtain ⟨W,hW,hw₁⟩ := hw.upper
  obtain ⟨B,hB,hw₂⟩ := hw.lower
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
  let H := 4/√C
  have hH : 0 < H := by positivity
  have hH₁ : C*H^2/8 = 2 := by
    simp only [H,div_pow,sq_sqrt hC.le]
    field_simp
    norm_num
  let D := √((B+2)/c)
  have hD : 0 ≤ D := sqrt_nonneg _
  have hD₁ : c*D^2 = B+2 := by
    simp only [D]
    rw [sq_sqrt (by positivity)]
    field_simp
  let K := 4*C*H/c+D
  have hK : 0 ≤ K := by positivity
  let S := cutConstant α C K G
  have hb : 0 < 1-(2:ℝ)^(-α) := by linarith [(dyadic_decay_mem_Ioo hα).2]
  have hS : 0 < S := by simp only [S,cutConstant]; positivity
  let z := fun n : ℕ => log n/(n:ℝ)
  have hz : Tendsto z atTop (𝓝 0) := tendsto_log_sample_ratio_zero
  let E := 2/(κ₀*(c/(4*C)))*exp 1
  let V := √(2*W)*(1-q)⁻¹
  let f := fun n : ℕ => 4*(n:ℝ)^(-1:ℝ)+E*(n:ℝ)^(-(1/2):ℝ)+V*(log n/(n:ℝ)^(1/2:ℝ))^(γ*s)
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hf : Tendsto f atTop (𝓝 0) := by
    have h₁ := ((tendsto_rpow_neg_atTop one_pos).comp hn).const_mul 4
    have h₂ := ((tendsto_rpow_neg_atTop (y := 1/2) (by norm_num)).comp hn).const_mul E
    have h₃ : Tendsto (fun n : ℕ => log n/(n:ℝ)^(1/2:ℝ)) atTop (𝓝 0) :=
      ((isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).tendsto_div_nhds_zero).comp hn
    have h₄ := (((continuous_rpow_const (by positivity : 0 ≤ γ*s)).tendsto 0).comp h₃).const_mul V
    rw [zero_rpow (by positivity)] at h₄
    have h₅ := (h₁.add h₂).add h₄
    simp only [mul_zero,add_zero] at h₅
    exact h₅
  refine ⟨2*C*S*exp (2*(C/(1-(2:ℝ)^(-α))+1)),by positivity,fun n => ENNReal.ofReal (f n),?_,?_⟩
  · have h := ENNReal.tendsto_ofReal hf
    rwa [ENNReal.ofReal_zero] at h
  let R := √(2*G^γ)
  have hR : Tendsto (fun n => z n^(α/(1+2*α))) atTop (𝓝 0) := tendsto_holderSupRate hα
  have e₁ : ∀ᶠ n in atTop, S*z n^(α/(1+2*α)) < 1 := by
    have h := hR.const_mul S
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds one_pos)
  have e₂ : ∀ᶠ n in atTop, H*(R*z n^(α/(1+2*α))) < 1 := by
    have h := (hR.const_mul R).const_mul H
    simp only [mul_zero] at h
    exact h.eventually (gt_mem_nhds one_pos)
  have e₃ : ∀ᶠ n in atTop, 4*C*H/c*(R*z n^(α/(1+2*α))) < c/(4*C) := by
    have h := (hR.const_mul R).const_mul (4*C*H/c)
    simp only [mul_zero] at h
    exact h.eventually (gt_mem_nhds (by positivity))
  have hlog : Tendsto (fun n : ℕ => log n) atTop atTop := tendsto_log_atTop.comp hn
  have e₄ : ∀ᶠ n : ℕ in atTop, 2^(1+2*α)*G ≤ log n := hlog.eventually_ge_atTop _
  have e₅ : ∀ᶠ n : ℕ in atTop, log n/(n:ℝ)^(1/2:ℝ) < 1 :=
    (((isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).tendsto_div_nhds_zero).comp hn).eventually (gt_mem_nhds one_pos)
  let δ := γ/(2*log 2)
  have hδ : 0 < δ := by positivity
  have hκ₁ : 0 < κ := by linarith
  have e₆ : ∀ᶠ n : ℕ in atTop, W*exp (-(κ*(δ*log n))) < 1/2 := by
    have h := (tendsto_exp_neg_atTop_nhds_zero.comp ((hlog.const_mul_atTop hδ).const_mul_atTop hκ₁)).const_mul W
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [e₁,e₂,e₃,e₄,e₅,e₆,hw₁ δ hδ,hw₂ γ hγ₁,eventually_ge_atTop 2,hlog.eventually_ge_atTop 1]
    with n h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ hn₂ hl₁ P _ hP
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
  have hy₂ : 1 ≤ G/z n := (one_le_rpow hn₁ (by norm_num)).trans hy₁
  have hy : 1 ≤ y := one_le_rpow hy₂ hγ.le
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
  have hJ₃ : (2:ℝ)^J ≤ (n:ℝ)^γ := hJ₂.trans hy₃
  have hJ₄ : (2:ℝ)^J ≤ n := hJ₃.trans (by simpa using rpow_le_rpow_of_exponent_le hn₁ hγ₁.le)
  have hJ₅ : δ*log n ≤ J := by
    have h : ((n:ℝ)^(1/2:ℝ))^γ ≤ 2^J := (rpow_le_rpow hr₀.le hy₁ hγ.le).trans hJ₁
    have h' := log_le_log (by positivity) h
    rw [log_pow,log_rpow hr₀,log_rpow hn₀] at h'
    simp only [δ]
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  have hx : z n = log n/n := rfl
  have hv := cut_variance_le hα hG₀ hz₀ hJ₂
  have a₁ : H*√(2^J*(log n/n)) ≤ 1 := (mul_le_mul_of_nonneg_left hv hH.le).trans h₂.le
  have a₂ : 4*C*H/c*√(2^J*(log n/n)) ≤ c/(4*C) := (mul_le_mul_of_nonneg_left hv (by positivity)).trans h₃.le
  have a₃ (k : ℕ) (hk : k < J) : (n:ℝ)^(-B) ≤ w n k :=
    h₈ k ((pow_le_pow_right₀ one_le_two hk.le).trans hJ₃)
  have h₉ :=
      hP.spike_error_le (w := w n) hα hc hν hκ₀ ht (by lia : 0 < n) (rpow_pos_of_pos hn₀ (-B)) a₃
        hl₀ hH hD a₁ a₂
  have h₀ := tree_error_le hα hC.le hK hG hz₀ hJ₁ hJ₂ h₁.le
  refine le_trans (measure_mono ?_) (h₉.trans ?_)
  · intro u hu hu₁
    exact hu fun l => (hu₁ l).trans h₀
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
  have b₄ := deep_tail_le hC.le hW.le hκ hα b₂ b₁ b₃
  have b₅ : √(2*W)*exp (2*C^3*(log n/G))*q^J*(1-q)⁻¹ ≤ V*(log n/(n:ℝ)^(1/2:ℝ))^(γ*s) := by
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
    have c₄ : 0 < 1-q := by linarith
    rw [← c₃,mul_rpow hr₀.le hz₀.le]
    calc _ ≤ √(2*W)*((n:ℝ)^(1/2:ℝ))^(γ*s)*(z n)^(γ*s)*(1-q)⁻¹ := by gcongr
      _ = _ := by simp only [V]; ring
  have b₆ : (2:ℝ)^J*(4*exp (-(C*H^2*log n/8))+2*√(n:ℝ)/((n:ℝ)^(-B)*κ₀*(c/(4*C)))*exp (1-c*D^2*log n)) ≤
      4*(n:ℝ)^(-1:ℝ)+E*(n:ℝ)^(-(1/2):ℝ) := by
    have c₁ : exp (-(C*H^2*log n/8)) = (n:ℝ)^(-2:ℝ) := by
      rw [rpow_def_of_pos hn₀]
      congr 1
      rw [show C*H^2*log n/8 = C*H^2/8*log n by ring,hH₁]
      ring
    have c₂ : exp (1-c*D^2*log n) = exp 1*(n:ℝ)^(-(B+2)) := by
      rw [rpow_def_of_pos hn₀,← exp_add,hD₁]
      congr 1
      ring
    have c₃ : 2*√(n:ℝ)/((n:ℝ)^(-B)*κ₀*(c/(4*C)))*exp (1-c*D^2*log n) = E*(n:ℝ)^(-(3/2):ℝ) := by
      rw [c₂,sqrt_eq_rpow,show (n:ℝ)^(-(3/2):ℝ) = (n:ℝ)^(1/2:ℝ)*(n:ℝ)^(-(B+2))/(n:ℝ)^(-B) by
        rw [← rpow_add hn₀,← rpow_sub hn₀]; congr 1; ring]
      simp only [E]
      field_simp
    rw [c₁,c₃]
    have c₄ : (n:ℝ)*(n:ℝ)^(-2:ℝ) = (n:ℝ)^(-1:ℝ) := by
      nth_rw 1 [← rpow_one (n:ℝ)]
      rw [← rpow_add hn₀]
      norm_num
    have c₅ : (n:ℝ)*(n:ℝ)^(-(3/2):ℝ) = (n:ℝ)^(-(1/2):ℝ) := by
      nth_rw 1 [← rpow_one (n:ℝ)]
      rw [← rpow_add hn₀]
      norm_num
    calc _ ≤ (n:ℝ)*(4*(n:ℝ)^(-2:ℝ)+E*(n:ℝ)^(-(3/2):ℝ)) := mul_le_mul_of_nonneg_right hJ₄ (by positivity)
      _ = _ := by rw [← c₄,← c₅]; ring
  refine (add_le_add_right b₄ _).trans ?_
  have h2 : (2:ℝ≥0∞)^J = ENNReal.ofReal (2^J) := by rw [ENNReal.ofReal_pow two_pos.le,ENNReal.ofReal_ofNat]
  rw [h2,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by
    have : 0 < 1-q := by linarith
    change 0 ≤ √(2*W)*exp (2*C^3*(log n/G))*q^J*(1-q)⁻¹
    positivity)]
  exact ENNReal.ofReal_le_ofReal (add_le_add b₆ b₅)

end NonparametricBayes
