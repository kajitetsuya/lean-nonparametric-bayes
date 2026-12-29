/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.CoxNorming
public import Mathlib.Analysis.Complex.Exponential

/-! # Smoothness of the factors of the posterior density
GV (2017), Theorem 13.36, p. 427. The norming constant of a jump divided by w/R changes by at most a constant times η R^(-α) if the logarithms of the relative risks change by at most η. The one-sided bound of `CoxNorming` has an error of the second order, which a division of the path into small steps removes.
-/
@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace NonparametricBayes.CoxLipschitz
open HazardMoments hiding moment
open CoxFactors CoxNorming

theorem le_segment {g : ℝ → ℝ} {A B : ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, g s-A*abs (t-s)-B*(t-s)^2 ≤ g t) : g 0-A ≤
      g 1 := by
  have h₁ (N : ℕ) (hN : 0 < N) : g 0-A-B*(N : ℝ)⁻¹ ≤ g 1 := by
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have h₂ (k : ℕ) (hk : k ∈ Finset.range N) : -(A*(N : ℝ)⁻¹)-B*((N : ℝ)⁻¹)^2 ≤ g (((k+1 : ℕ) : ℝ)/N)-g ((k : ℝ)/N) := by
      have hk' : (k : ℝ)+1 ≤ N := by exact_mod_cast Finset.mem_range.mp hk
      have hk₀ : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have h₃ := h ((k : ℝ)/N) ⟨by positivity,(div_le_one hN').mpr (by linarith)⟩ (((k+1 : ℕ) : ℝ)/N) ⟨by positivity,(div_le_one hN').mpr (by push_cast; exact hk')⟩
      have e : ((k+1 : ℕ) : ℝ)/N-(k : ℝ)/N = (N : ℝ)⁻¹ := by push_cast; field_simp; ring
      rw [e,abs_of_pos (inv_pos.mpr hN')] at h₃
      linarith
    have h₄ := Finset.sum_le_sum h₂
    rw [Finset.sum_range_sub (fun k : ℕ => g ((k : ℝ)/N)),Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_zero,zero_div,div_self hN'.ne'] at h₄
    have e : (N : ℝ)*(-(A*(N : ℝ)⁻¹)-B*((N : ℝ)⁻¹)^2) = -A-B*(N : ℝ)⁻¹ := by field_simp
    rw [e] at h₄
    linarith
  have h₂ : Tendsto (fun N : ℕ => g 0-A-B*(N : ℝ)⁻¹) atTop (𝓝 (g 0-A-B*0)) := tendsto_const_nhds.sub (tendsto_inv_atTop_nhds_zero_nat.const_mul B)
  rw [mul_zero,sub_zero] at h₂
  exact le_of_tendsto h₂ ((eventually_gt_atTop 0).mono fun N hN => h₁ N hN)

/-- A function on the unit interval with a one-sided Lipschitz bound up to an error of the second order is Lipschitz between the end points. -/
theorem segment_le {g : ℝ → ℝ} {A B : ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, g s-A*abs (t-s)-B*(t-s)^2 ≤ g t) : |g 1-g 0| ≤
      A := by
  have h₁ := le_segment h
  have h₂ := le_segment (g := fun t => g (1-t)) (A := A) (B := B) fun s hs t ht => by
    have := h (1-s) ⟨by linarith [hs.2],by linarith [hs.1]⟩ (1-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
    rwa [show 1-t-(1-s) = -(t-s) by ring,abs_neg,neg_sq] at this
  simp only [sub_zero,sub_self] at h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem exp_gap_le {z c : ℝ} (hz : |z| ≤ c) : Real.exp z-1-z ≤ (1+Real.exp c)*z^2 := by
  have h₀ : 0 ≤ Real.exp c*z^2 := by positivity
  rcases le_total |z| 1 with h | h
  · have := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le h)).2
    linarith
  · have h₁ : 1 ≤ z^2 := by
      rw [← sq_abs]
      exact one_le_pow₀ h
    have h₂ : Real.exp z ≤ Real.exp c := Real.exp_le_exp.mpr ((le_abs_self z).trans hz)
    have h₃ : Real.exp c ≤ Real.exp c*z^2 := le_mul_of_one_le_right (Real.exp_pos c).le h₁
    have h₄ : -z ≤ |z| := neg_le_abs z
    have h₅ : |z| ≤ z^2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg z]
    linarith

theorem ratio_bound {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 ≤ z) (h₁ : y ≤ Real.exp z*x) (h₂ : x ≤ Real.exp z*y) : |y-x| ≤ z*Real.exp z*x ∧ |Real.log (y/x)| ≤ z := by
  have e : 1 ≤ Real.exp z := Real.one_le_exp hz
  have h₃ : Real.exp z-1 ≤ z*Real.exp z := by
    have := Real.add_one_le_exp (-z)
    have h₄ := mul_le_mul_of_nonneg_right this (Real.exp_pos z).le
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h₄
    linarith
  have h₄ : Real.exp (-z)*x ≤ y := by
    have := mul_le_mul_of_nonneg_left h₂ (Real.exp_pos (-z)).le
    rwa [← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul] at this
  refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩
  · have h₅ := Real.add_one_le_exp (-z)
    have h₆ : (1-z)*x ≤ Real.exp (-z)*x := mul_le_mul_of_nonneg_right (by linarith) hx.le
    have h₇ : z*x ≤ z*Real.exp z*x := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hz e) hx.le
    linarith
  · have := mul_le_mul_of_nonneg_right h₃ hx.le
    linarith
  · rw [Real.le_log_iff_exp_le (by positivity),le_div_iff₀ hx]
    exact h₄
  · rw [Real.log_le_iff_le_exp (by positivity),div_le_iff₀ hx]
    exact h₁

/-- The logarithm of the factor of the posterior density in addition to the partial likelihood. -/
def logFactor (q : ℝ → ℝ) (w R : ℝ) : ℝ := Real.log (norming q w R)-Real.log (w/R)

/-- Along a path on which the logarithms of the relative risks change by at most η, the factor changes by at most a constant times η Y^(-α), where Y is a lower bound for the total relative risk. -/
theorem exists_factor {l A C α κ W w₀ η₀ : ℝ} (hl : 0 < l) (hA : 0 ≤ A) (hC : 0 ≤ C) (hα : 0 < α)
    (hα' : α ≤ 1) (hκ : 0 ≤ κ) (hw₀ : 0 < w₀) (hW : w₀ ≤ W) :
    ∃ D Y₀ : ℝ, 0 ≤ D ∧ 1 ≤ Y₀ ∧ ∀ q q₀, Near q q₀ C α κ → (∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ q s) → l ≤ q₀ → q₀ ≤ A → ∀ (w R : ℝ → ℝ) (η Y : ℝ), 0 ≤ η → η ≤ η₀ → Y₀ ≤ Y →
      (∀ t ∈ Icc (0 : ℝ) 1, w t ∈ Icc w₀ W) → (∀ t ∈ Icc (0 : ℝ) 1, Y ≤ R t) →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, w t ≤ Real.exp (η*abs (t-s))*w s) → (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, R t ≤ Real.exp (η*abs (t-s))*R s) →
      |logFactor q (w 1) (R 1)-logFactor q (w 0) (R 0)| ≤ D*(η*Y^(-α)) := by
  obtain ⟨D,Y₀,hD,hY₀,h⟩ := exists_norming hl hA hC hα hα' hκ hw₀ hW
  have hW₀ := hw₀.trans_le hW
  refine ⟨D*(Real.exp η₀*(1+W)),Y₀,by positivity,hY₀,fun q q₀ hn hq hlq hqA w R η Y hη hη' hY hw hR hw' hR' => ?_⟩
  refine segment_le (g := fun t => logFactor q (w t) (R t)) (B := (1+Real.exp η₀)*η^2) fun s hs t ht
      => ?_
  obtain ⟨hm,h₁⟩ := h q q₀ hn hq hlq hqA (w s) (hw s hs) (w t) (hw t ht) (R s) (R t) (hY.trans (hR s hs)) (hY.trans (hR t ht))
  have hm' := (h q q₀ hn hq hlq hqA (w t) (hw t ht) (w s) (hw s hs) (R t) (R s) (hY.trans (hR t ht)) (hY.trans (hR s hs))).1
  have hY' : 1 ≤ Y := hY₀.trans hY
  have hRs : 0 < R s := by linarith [hR s hs]
  have hRt : 0 < R t := by linarith [hR t ht]
  have hws := hw₀.trans_le (hw s hs).1
  have hwt := hw₀.trans_le (hw t ht).1
  obtain ⟨z,hz⟩ : ∃ z, z = η*abs (t-s) := ⟨_,rfl⟩
  have hz₀ : 0 ≤ z := by rw [hz]; positivity
  have hts : abs (t-s) ≤ 1 := abs_le.mpr ⟨by linarith [hs.2,ht.1],by linarith [hs.1,ht.2]⟩
  have hz₁ : z ≤ η₀ := by
    rw [hz]
    exact (mul_le_of_le_one_right hη hts).trans hη'
  have hez : Real.exp z ≤ Real.exp η₀ := Real.exp_le_exp.mpr hz₁
  have b₁ := ratio_bound hRs hRt hz₀ (by rw [hz]; exact hR' s hs t ht) (by rw [hz,abs_sub_comm]; exact hR' t ht s hs)
  have b₂ := ratio_bound hws hwt hz₀ (by rw [hz]; exact hw' s hs t ht) (by rw [hz,abs_sub_comm]; exact hw' t ht s hs)
  obtain ⟨ξ,hξ⟩ : ∃ ξ, ξ = Y^(-α) := ⟨_,rfl⟩
  have hξ₀ : 0 ≤ ξ := by rw [hξ]; exact Real.rpow_nonneg (by linarith) _
  have c₁ : (R s)^(-α) ≤ ξ := by rw [hξ]; exact Real.rpow_le_rpow_of_nonpos (by linarith) (hR s hs) (by linarith)
  have c₂ : (R s)⁻¹ ≤ ξ := by
    refine le_trans ?_ c₁
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [hR s hs]) (by linarith)
  have d₁ : abs (R t-R s)*((R s)^(-α)/R s) ≤ z*Real.exp η₀*ξ := by
    have t₁ : abs (R t-R s) ≤ z*Real.exp η₀*R s := b₁.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hez hz₀) hRs.le)
    calc _ ≤ z*Real.exp η₀*R s*((R s)^(-α)/R s) := mul_le_mul_of_nonneg_right t₁ (div_nonneg (Real.rpow_nonneg hRs.le _) hRs.le)
      _ = z*Real.exp η₀*(R s)^(-α) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left c₁ (by positivity)
  have d₂ : abs (w t-w s)/R s ≤ z*Real.exp η₀*W*ξ := by
    have t₁ : abs (w t-w s) ≤ z*Real.exp η₀*W := b₂.1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hez hz₀) (hw s hs).2 hws.le (by positivity))
    rw [div_eq_mul_inv]
    exact mul_le_mul t₁ c₂ (inv_nonneg.mpr hRs.le) (by positivity)
  have h₂ := Real.log_le_log (by positivity) h₁
  rw [Real.log_mul hm.ne' (by positivity),Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp,Real.log_div hwt.ne' hws.ne'] at h₂
  have h₃ := exp_gap_le (z := Real.log (R t/R s)) (c := η₀) (b₁.2.trans hz₁)
  rw [Real.exp_log (by positivity),Real.log_div hRt.ne' hRs.ne'] at h₃
  have h₄ : (Real.log (R t)-Real.log (R s))^2 ≤ z^2 := by
    rw [← Real.log_div hRt.ne' hRs.ne',← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) b₁.2 2
  have h₅ := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 1+Real.exp η₀ by positivity)
  have h₆ : (R t-R s)/R s = R t/R s-1 := by field_simp
  have h₇ := mul_le_mul_of_nonneg_left (add_le_add d₁ d₂) hD
  have e₁ : (1+Real.exp η₀)*η^2*(t-s)^2 = (1+Real.exp η₀)*z^2 := by rw [hz,mul_pow,sq_abs]; ring
  have e₂ : D*(Real.exp η₀*(1+W))*(η*ξ)*abs (t-s) = D*(z*Real.exp η₀*ξ+z*Real.exp η₀*W*ξ) := by rw [hz]; ring
  change logFactor q (w s) (R s)-D*(Real.exp η₀*(1+W))*(η*Y^(-α))*abs (t-s)-(1+Real.exp η₀)*η^2*(t-s)^2 ≤ logFactor q (w t) (R t)
  rw [← hξ,e₁,e₂,logFactor,logFactor,Real.log_div hwt.ne' hRt.ne',Real.log_div hws.ne' hRs.ne']
  rw [h₆] at h₂
  linarith

end NonparametricBayes.CoxLipschitz
end
