/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.WaveSynthesis
public import NonparametricBayes.Series.WaveConcentration

/-! # Pointwise bounds for the two-scale wavelet expansion
Agapiou and Castillo, arXiv:2308.04916v3, Theorem 3 and (B.3), PDF pp. 10 and 29. A localized basis
converts the low coordinate radius to a geometric sum and the high
coordinate cap to a summable sequence.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

theorem sum_range_le_sqrt_dyad (j : ℕ) : (∑ l ∈ Finset.range j, √(dyad l)) ≤ 3*√(dyad j) := by
  induction j with
  | zero => simp [dyad]
  | succ j ih =>
    have hp : 0 < dyad j := zero_lt_one.trans_le (dyad_ge _)
    have he : dyad (j+1) = dyad j * 2 := pow_succ _ _
    rw [Finset.sum_range_succ,he,sqrt_mul hp.le]
    have h : 4 ≤ 3*√2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sqrt_nonneg 2]
    linarith [mul_le_mul_of_nonneg_left h (sqrt_nonneg (dyad j))]

theorem sum_sqrt_head_le {x : ℝ} (hx : 1 ≤ x) :
    (∑ l ∈ Finset.range (firstAbove x), √(dyad l)) ≤ 6*√x := by
  refine (sum_range_le_sqrt_dyad _).trans ?_
  have hm : √(dyad (firstAbove x)) ≤ 2*√x := by
    rw [sqrt_le_iff]
    exact ⟨by positivity,by rw [mul_pow,sq_sqrt (by linarith)];linarith [dyad_le_two_mul hx]⟩
  linarith

variable {X : Type*} {ψ : Wave → X → ℝ} {f g : Wave → ℝ}
    {x t R C L β M : ℝ}

theorem low_rows_le (hψ : Localized ψ C) (hx : 1 ≤ x) (ht : 0 < t) (hr : 0 ≤ R)
    {V : Wave → ℝ} (hf : f ∈ waveBox g (firstAbove x) t R V) (z : X) :
    (∑ l ∈ Finset.range (firstAbove x), |row ψ (f-g) z l|) ≤
      R/t*C*(6*√x) := by
  have hc := hψ.1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_sqrt_head_le hx) (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => ?_
  rw [mul_assoc]
  apply hψ.abs_row_le_sqrt_dyad (by positivity)
  intro k
  have hi : (⟨l,k⟩:Wave) ∈ heads (firstAbove x) :=
      (mem_heads_iff_fst_lt _ _).mpr (Finset.mem_range.mp hl)
  have hh := hf ⟨l,k⟩
  rw [ite_eq_left hi,abs_mul,abs_of_pos ht] at hh
  rw [Pi.sub_apply,le_div_iff₀ ht,mul_comm]
  exact hh

theorem rpow_le_cap (hb : 0 < β) (hl : 1 ≤ L) (hm : M ≤ L^3)
    (hx : 0 < x) {k : ℝ} (hk : x ≤ k) :
    M*k^(-(1/2+β)) ≤ cap β L x k := by
  have hp := hx.trans_le hk
  have he : 1 ≤ (k/x)^(β/2) := one_le_rpow ((one_le_div hx).mpr hk) (by positivity)
  exact mul_le_mul_of_nonneg_right (hm.trans (le_mul_of_one_le_right
    (pow_nonneg (by linarith) _) he)) (by positivity)

theorem abs_row_le (hψ : Localized ψ C) (hx : 0 < x) (hb : 0 < β) (hl : 1 ≤ L)
    (hm : M ≤ L^3) (hg : RegularWave g β M)
    (hf : f ∈ waveBox g (firstAbove x) t R (fun i => cap β L x (waveFreq i)))
    (z : X) (r : ℕ) :
    |row ψ (f-g) z (r+firstAbove x)| ≤ (2*C*L^3*x^(-β))*dyad r^(-(β/2)) := by
  let j := firstAbove x
  let k := dyad (r+j)
  have hk : x ≤ k := (lt_dyad _).le.trans (dyad_mono (Nat.le_add_left _ _))
  have hp := hx.trans_le hk
  have hL : 0 < L := by linarith
  have he (i : Fin (2^(r+j))) : |(f-g) ⟨r+j,i⟩| ≤ 2 * cap β L x k := by
    have ha := hf ⟨r+j,i⟩
    rw [ite_eq_right (show (⟨r+j,i⟩:Wave) ∉ heads (firstAbove x) from
        fun h => (not_lt.mpr (Nat.le_add_left j r)) ((mem_heads_iff_fst_lt _ _).mp h))] at ha
    rw [Pi.sub_apply,two_mul]
    exact (abs_sub _ _).trans (add_le_add ha ((hg.2 _).trans (rpow_le_cap hb hl hm hx hk)))
  refine (hψ.abs_row_le_sqrt_dyad (mul_nonneg zero_le_two (cap_pos hL hx hp β).le) _ he z).trans ?_
  have hu : dyad r ≤ k/x := by
    rw [le_div_iff₀ hx]
    unfold k
    rw [dyad_mul]
    exact mul_le_mul_of_nonneg_left (lt_dyad x).le (zero_le_one.trans (dyad_ge _))
  have ha := rpow_le_rpow_of_nonpos (zero_lt_one.trans_le (dyad_ge _)) hu
    (by linarith : -(β/2) ≤ 0)
  have hc := hψ.1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 2*C*L^3*x^(-β)))
  change 2*cap β L x k*(C*√k) ≤ _
  exact le_of_eq (by linarith [congrArg (fun y : ℝ => 2*C*y) (sqrt_mul_cap_eq hx hp β L)])

end NonparametricBayes.HeavyTailedSeries
