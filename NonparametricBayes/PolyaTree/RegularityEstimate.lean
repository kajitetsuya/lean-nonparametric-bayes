/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.SplitSelection
public import NonparametricBayes.PolyaTree.MedianTree
public import NonparametricBayes.PolyaTree.SelfSimilarity
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # The regularity estimate and the regularity constraint
Castillo and Mismer, arXiv:1911.12106v2, (36)–(39), pp. 14–15 of the PDF. The estimate is computed from the depth of the tree of medians. When that depth is within a constant of the optimal cutoff, the estimate is so accurate that both the truth and the laws with accurate splits satisfy the constraint with a constant bound.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes

/-- The estimated regularity for sample size `n` and median depth `D`. The denominator is at least one. -/
def regularityEstimate (n D : ℕ) : ℝ := (logb 2 (n/log n)/max 1 (D:ℝ)-1)/2

/-- The exponent of the constraint: the estimate up to depth `L/α₀`, and the minimal regularity beyond it. -/
def regularityIndex (α₀ : ℝ) (L : ℕ) (β : ℝ) (k : ℕ) : ℝ := if (k:ℝ) ≤ L/α₀ then β else α₀

/-- The weighted supremum of the Haar coefficients is at most `u`. -/
def HaarBounded (q : List Bool → ℝ) (α₀ : ℝ) (L : ℕ) (β u : ℝ) : Prop :=
  ∀ l : List Bool, (2:ℝ)^((l.length:ℝ)*(regularityIndex α₀ L β l.length+1/2))*|haarMass q l| ≤ u

variable {α α₀ c C G : ℝ} {J L : ℕ → ℕ}

theorem logb_le_and_one_le {z : ℝ} (hα : 0 < α) (hG : 0 < G) (hz : 0 < z) {j : ℕ}
    (h₁ : cutSize α G z ≤ 2^j) (h₂ : (2:ℝ)^j ≤ 2*cutSize α G z) :
    logb 2 G-logb 2 z ≤ (1+2*α)*j ∧ (1+2*α)*j ≤ 1+2*α+(logb 2 G-logb 2 z) := by
  have hs : 0 < 1+2*α := by linarith
  have hy : 0 < cutSize α G z := rpow_pos_of_pos (by positivity) _
  have e : logb 2 (cutSize α G z) = 1/(1+2*α)*(logb 2 G-logb 2 z) := by
    rw [cutSize,logb_rpow_eq_mul_logb_of_pos (div_pos hG hz),logb_div hG.ne' hz.ne']
  have e₂ : logb 2 ((2:ℝ)^j) = j := by rw [← rpow_natCast,logb_rpow two_pos (by norm_num)]
  have a₁ := logb_le_logb_of_le one_lt_two hy h₁
  have a₂ := logb_le_logb_of_le one_lt_two (by positivity) h₂
  rw [e₂,e] at a₁
  rw [e₂,logb_mul two_ne_zero hy.ne',logb_self_eq_one one_lt_two,e] at a₂
  constructor
  · have h := mul_le_mul_of_nonneg_left a₁ hs.le
    rwa [← mul_assoc,mul_one_div_cancel hs.ne',one_mul] at h
  · have h := mul_le_mul_of_nonneg_left a₂ hs.le
    rwa [mul_add,← mul_assoc,mul_one_div_cancel hs.ne',one_mul,mul_one] at h

/-- The estimate is accurate when the median depth is within a constant of the cutoff. -/
theorem regularity_estimate_error (hα : 0 < α) (hα₀ : 0 < α₀) (hG : 1 ≤ G)
    (hJ : ∀ᶠ n : ℕ in atTop, cutSize α G (log n/n) ≤ 2^J n ∧ (2:ℝ)^J n ≤ 2*cutSize α G (log n/n))
    (hL : Tendsto (fun n : ℕ => (2:ℝ)^L n*(log n/n)) atTop (𝓝 0)) (B : ℕ) :
    ∃ T > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ D : ℕ, J n ≤ D+B → D < J n → ∀ k : ℕ, (k:ℝ) ≤ L n/α₀ →
      k*|regularityEstimate n D-α| ≤ T := by
  let s := 1+2*α
  have hs : 0 < s := by simp only [s]; linarith
  let g := logb 2 G
  have hg : 0 ≤ g := logb_nonneg one_lt_two hG
  let A := s+g+s*B
  have hA : 0 < A := by positivity
  have hN : Tendsto (fun n : ℕ => -logb 2 (log n/(n:ℝ))) atTop atTop := by
    have h₁ : Tendsto (fun n : ℕ => log n/(n:ℝ)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_log_sample_ratio_zero,?_⟩
      filter_upwards [eventually_ge_atTop 2] with n hn
      have : (1:ℝ) < n := by exact_mod_cast hn
      exact div_pos (log_pos this) (by linarith)
    exact tendsto_neg_atBot_atTop.comp ((tendsto_logb_nhdsGT_zero one_lt_two).comp h₁)
  refine ⟨(s+A)*A/(2*α₀),by positivity,?_⟩
  filter_upwards [hJ,hL.eventually (gt_mem_nhds one_pos),hN.eventually_gt_atTop (s*(B+1)),eventually_ge_atTop 2] with n h₁ h₂ h₃ h₄ D h₅ h₆ k hk
  have hn₁ : (1:ℝ) < n := by exact_mod_cast h₄
  have hn₀ : (0:ℝ) < n := by linarith
  have hz : 0 < log n/(n:ℝ) := div_pos (log_pos hn₁) hn₀
  let N := -logb 2 (log n/(n:ℝ))
  have e₁ : logb 2 ((n:ℝ)/log n) = N := by simp only [N]; rw [← logb_inv,inv_div]
  obtain ⟨a₁,a₂⟩ := logb_le_and_one_le hα (one_pos.trans_le hG) hz h₁.1 h₁.2
  have a₃ : g+N ≤ s*J n := by simp only [g,N,s]; linarith
  have a₄ : s*J n ≤ s+(g+N) := by simp only [g,N,s]; linarith
  have b₁ : (J n:ℝ) ≤ D+B := by exact_mod_cast h₅
  have b₂ : (D:ℝ) ≤ J n := by exact_mod_cast h₆.le
  have b₃ : N-s*D ≤ A := by
    have := mul_le_mul_of_nonneg_left b₁ hs.le
    simp only [A]
    nlinarith
  have b₄ : -A ≤ N-s*D := by
    have := mul_le_mul_of_nonneg_left b₂ hs.le
    have : 0 ≤ s*B := by positivity
    simp only [A]
    linarith
  have hD : 1 ≤ D := by
    by_contra hn
    have : D = 0 := by lia
    subst this
    have h := mul_le_mul_of_nonneg_left b₁ hs.le
    change s*(B+1) < N at h₃
    push_cast at h
    nlinarith
  have hD₁ : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hD₀ : (0:ℝ) < D := by linarith
  have c₁ : (L n:ℝ) ≤ N := by
    have h := logb_le_logb_of_le one_lt_two (by positivity) h₂.le
    rw [logb_one,logb_mul (by positivity) hz.ne',← rpow_natCast,logb_rpow two_pos (by norm_num)] at h
    simp only [N]
    linarith
  have c₂ : (L n:ℝ) ≤ (s+A)*D := by nlinarith
  have e₂ : regularityEstimate n D-α = (N-s*D)/(2*D) := by
    rw [regularityEstimate,e₁,max_eq_right hD₁]
    simp only [s]
    field_simp
    ring
  rw [e₂,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2*D)]
  calc _ ≤ (s+A)*D/α₀*(A/(2*D)) := by
        refine mul_le_mul (hk.trans (div_le_div_of_nonneg_right c₂ hα₀.le)) ?_ (by positivity) (by positivity)
        exact div_le_div_of_nonneg_right (abs_le.mpr ⟨b₄,b₃⟩) (by positivity)
    _ = _ := by field_simp

theorem index_power_le {β T : ℝ} (hα₁ : α₀ ≤ α) (hT : 0 ≤ T) {m : ℕ}
    (h : ∀ k : ℕ, (k:ℝ) ≤ m/α₀ → k*|β-α| ≤ T) (k : ℕ) :
    (2:ℝ)^((k:ℝ)*(regularityIndex α₀ m β k+1/2)) ≤ 2^T*2^((k:ℝ)*(α+1/2)) := by
  rw [← rpow_add two_pos]
  refine rpow_le_rpow_of_exponent_le one_le_two ?_
  unfold regularityIndex
  split
  · next hk =>
    have h₁ := mul_le_mul_of_nonneg_left (le_abs_self (β-α)) k.cast_nonneg (a := (k:ℝ))
    linarith [h k hk]
  · have := mul_le_mul_of_nonneg_left hα₁ k.cast_nonneg (a := (k:ℝ))
    linarith

variable {P : Measure (ℕ → Bool)} [IsProbabilityMeasure P]

theorem RegularPathTruth.scaled_haar_le (h : RegularPathTruth P α c C) (hC : 0 ≤ C) (l : List Bool)
    :
    (2:ℝ)^((l.length:ℝ)*(α+1/2))*|haarMass (binaryMass P) l| ≤ 2*C^2 := by
  have e : ((2:ℝ)^(-α))^l.length/(√2)^l.length = ((2:ℝ)^((l.length:ℝ)*(α+1/2)))⁻¹ := by
    rw [sqrt_eq_rpow,← rpow_mul_natCast two_pos.le,← rpow_mul_natCast two_pos.le,← rpow_sub two_pos,← rpow_neg two_pos.le]
    congr 1
    ring
  have h₁ := h.haar_decay_le hC l
  rw [e] at h₁
  have hp : (0:ℝ) < 2^((l.length:ℝ)*(α+1/2)) := by positivity
  calc _ ≤ (2:ℝ)^((l.length:ℝ)*(α+1/2))*(2*C^2*((2:ℝ)^((l.length:ℝ)*(α+1/2)))⁻¹) := by gcongr
    _ = _ := by field_simp

/-- The truth satisfies the constraint with a constant bound. -/
theorem haarBounded_truth (h : RegularPathTruth P α c C) (hC : 0 ≤ C) {β T : ℝ} (hα₁ : α₀ ≤ α)
    (hT : 0 ≤ T) {m : ℕ}
    (hβ : ∀ k : ℕ, (k:ℝ) ≤ m/α₀ → k*|β-α| ≤ T) : HaarBounded (binaryMass P) α₀ m β (2^T*(2*C^2)) := fun l => by
  calc _ ≤ 2^T*2^((l.length:ℝ)*(α+1/2))*|haarMass (binaryMass P) l| := by
        have := index_power_le hα₁ hT hβ l.length
        gcongr
    _ = 2^T*(2^((l.length:ℝ)*(α+1/2))*|haarMass (binaryMass P) l|) := mul_assoc _ _ _
    _ ≤ _ := by
        have := h.scaled_haar_le hC l
        gcongr

/-- A law with accurate splits satisfies the constraint with a constant bound. -/
theorem haarBounded_near (h : RegularPathTruth P α c C) (hα : 0 < α) (hC : 0 ≤ C) {β T K : ℝ}
    (hK : 0 ≤ K) (hα₁ : α₀ ≤ α) (hT : 0 ≤ T)
    {m n j : ℕ} (hβ : ∀ k : ℕ, (k:ℝ) ≤ m/α₀ → k*|β-α| ≤ T) (hG : 0 < G) (hn : 1 < n)
    (h₂ : (2:ℝ)^j ≤ 2*cutSize α G (log n/n)) (h₃ : 3*√(2^j*(log n/n)) ≤ 1) {Q : Measure (ℕ → Bool)} [IsProbabilityMeasure Q]
    (hQ : NearSplits P K (log n) n j (binaryTransition Q)) :
    HaarBounded (binaryMass Q) α₀ m β (2^T*(2*C^2+haarConstant α C K*√(2^(1+2*α)*G))) := by
  intro l
  have hn₁ : (1:ℝ) < n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  have hl : 0 < log n := log_pos hn₁
  have hz : 0 < log n/(n:ℝ) := div_pos hl hn₀
  have hb : 0 < 1-(2:ℝ)^(-α) := by linarith [(dyadic_decay_mem_Ioo hα).2]
  have hH : 0 ≤ haarConstant α C K := by unfold haarConstant; positivity
  by_cases hj : l.length < j
  · have h₄ :=
      h.sqrt_le_haarConstant hα hC (binaryFlow_binaryMass Q) hK (by lia : 0 < n)
        (x := fun _ => log n) monotone_const hl.le l
      (fun i hi => by
        have h₅ := hQ i
        rwa [ite_eq_left (hi.trans_lt hj),mul_div_assoc,div_eq_mul_inv] at h₅)
      (by
        refine le_trans ?_ h₃
        rw [← div_eq_mul_inv]
        have := pow_le_pow_right₀ (one_le_two (α := ℝ)) hj.le
        gcongr)
    have hs : 0 < √(n:ℝ) := sqrt_pos.mpr hn₀
    have h₅ : |haarMass (binaryMass Q) l| ≤ |haarMass (binaryMass P) l|+haarConstant α C K*√(log n/n) := by
      have h₆ : |haarMass (binaryMass Q) l-haarMass (binaryMass P) l| ≤ haarConstant α C K*√(log n/n) := by
        rw [sqrt_div' _ hn₀.le,mul_div_assoc',le_div_iff₀ hs,mul_comm]
        exact h₄
      linarith [abs_sub_abs_le_abs_sub (haarMass (binaryMass Q) l) (haarMass (binaryMass P) l)]
    have h₆ : (2:ℝ)^((l.length:ℝ)*(α+1/2))*√(log n/n) ≤ √(2^(1+2*α)*G) := by
      refine le_sqrt_of_sq_le ?_
      rw [mul_pow,sq_sqrt hz.le,← rpow_mul_natCast two_pos.le]
      have e : cutSize α G (log n/n)^(1+2*α) = G/(log n/n) := by
        rw [cutSize,← rpow_mul (by positivity),one_div_mul_cancel (by linarith),rpow_one]
      have h₇ : (2:ℝ)^((l.length:ℝ)*(α+1/2)*(2:ℕ)) ≤ 2^(1+2*α)*(G/(log n/n)) := by
        have hy : 0 ≤ cutSize α G (log n/n) := rpow_nonneg (by positivity) _
        rw [← e,← mul_rpow two_pos.le hy]
        calc _ = ((2:ℝ)^l.length)^(1+2*α) := by
              rw [← rpow_natCast,← rpow_mul two_pos.le]
              congr 1
              push_cast
              ring
          _ ≤ _ := rpow_le_rpow (by positivity) ((pow_le_pow_right₀ one_le_two hj.le).trans h₂) (by linarith)
      calc _ ≤ 2^(1+2*α)*(G/(log n/n))*(log n/n) := by gcongr
        _ = _ := by field_simp
    have h₇ := h.scaled_haar_le hC l
    calc _ ≤ 2^T*2^((l.length:ℝ)*(α+1/2))*(|haarMass (binaryMass P) l|+haarConstant α C K*√(log n/n)) := by
          have := index_power_le hα₁ hT hβ l.length
          gcongr
      _ = 2^T*(2^((l.length:ℝ)*(α+1/2))*|haarMass (binaryMass P) l|+
            haarConstant α C K*(2^((l.length:ℝ)*(α+1/2))*√(log n/n))) := by ring
      _ ≤ _ := by gcongr
  · have h₄ := hQ l
    rw [ite_eq_right hj] at h₄
    rw [flow_haar_eq (binaryFlow_binaryMass Q),h₄]
    norm_num
    positivity

end NonparametricBayes
