/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.MMLELimits

/-! # Exponent allocation for marginal-likelihood selection
Rousseau and Szabó, arXiv:1504.04814v3, PDF pp. 6–10.
Write I for n times the squared oracle radius. The bad-set
budget is proportional to w² I. The good-set budget need
only be a sufficiently large constant times I.
-/
@[expose] public section
noncomputable section
open Real Filter Set
open scoped Topology ENNReal
namespace NonparametricBayes

theorem entropy_le_quarter {k : ℕ} (hk : 0 < k) {t : ℝ} (h : log k ≤ t/4) :
    (k:ℝ) ≤ exp (t/4) :=
  (log_le_iff_le_exp (by positivity)).mp h

theorem mmle_bad_scale {I w M H : ℕ → ℝ} {c B : ℝ}
    (hc : 0 < c) (hc' : c < 1) (hB : 0 < B)
    (hi : Tendsto I atTop atTop) (hw : Tendsto w atTop atTop)
    (hm : ∀ᶠ n in atTop, 0 < M n)
    (hslow : Tendsto (fun n => w n/M n) atTop (𝓝 0))
    (hh : Tendsto (fun n => H n / ((w n)^2*I n)) atTop (𝓝 0)) (C : ℝ) :
    let t := fun n => c/2*((w n)^2*I n)
    Tendsto t atTop atTop ∧ ∀ᶠ n in atTop,
      1 ≤ t n ∧ H n ≤ t n/4 ∧ 24*(C*I n) ≤ t n ∧
      t n ≤ (w n)^2*I n ∧ t n ≤ (M n)^2*I n/(2*B) := by
  intro t
  have hz := (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).comp hw
  have ht : Tendsto t atTop atTop := (hz.atTop_mul_atTop₀ hi).const_mul_atTop (half_pos hc)
  have he := hslow.pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at he
  refine ⟨ht,?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop 1),hi.eventually (eventually_gt_atTop 0),
    hw.eventually (eventually_gt_atTop 0),hm,
    (hz.const_mul_atTop (half_pos hc)).eventually (eventually_ge_atTop (24*C)),
    he.eventually (gt_mem_nhds (show 0 < 1/(B*c) by positivity)),
    hh.eventually (gt_mem_nhds (show 0 < c/8 by positivity))]
    with n hn hI hw' hm' hv h₁ h₂
  rw [div_pow,div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at h₁
  rw [div_lt_iff₀ (by positivity)] at h₂
  change 24*C ≤ c/2*(w n)^2 at hv
  refine ⟨hn,?_,?_,?_,?_⟩
  · unfold t;linarith
  · unfold t;linarith [mul_le_mul_of_nonneg_right hv hI.le]
  · exact mul_le_of_le_one_left (by positivity) (by linarith)
  unfold t
  rw [le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right h₁.le hI.le]

theorem exists_mmle_good_scale {I M H : ℕ → ℝ} {c d : ℝ}
    (hc : 0 < c) (hd : 0 < d)
    (hi : Tendsto I atTop atTop) (hm : Tendsto M atTop atTop)
    (C D : ℝ) (hh : ∀ᶠ n in atTop, H n ≤ D*I n) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun n => L*I n) atTop atTop ∧
      ∀ᶠ n in atTop, 1 ≤ L*I n ∧ H n ≤ L*I n/4 ∧ 24*(C*I n) ≤ L*I n ∧
        2*(L*I n) ≤ c*(d*M n)^2*I n := by
  let L := max 1 (max (4*D) (24*C))
  have h₀ : 1 ≤ L := le_max_left _ _
  have hl := zero_lt_one.trans_le h₀
  have hl' : 4*D ≤ L := le_max_of_le_right (le_max_left _ _)
  have hl'' : 24*C ≤ L := le_max_of_le_right (le_max_right _ _)
  have ht := hi.const_mul_atTop hl
  have hu := ((tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).comp
    (hm.const_mul_atTop hd)).const_mul_atTop hc
  refine ⟨L,hl,ht,?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop 1),hi.eventually (eventually_ge_atTop 0),
    hu.eventually (eventually_ge_atTop (2*L)),hh] with n hn hp hh' hh''
  change 2*L ≤ c*(d*M n)^2 at hh'
  exact ⟨hn,by linarith [mul_le_mul_of_nonneg_right hl' hp],
    by linarith [mul_le_mul_of_nonneg_right hl'' hp],
    by linarith [mul_le_mul_of_nonneg_right hh' hp]⟩

theorem inner_envelope_price_le {u B t : ℝ} (hB : 0 < B) (ht : t ≤ u/(2*B))
    {p : ℝ≥0∞} (hp : p ≤ layerDecay (u/B)) :
    t ≤ u/(2*B) ∧ p ≤ layerDecay (2*(u/(2*B))) := by
  exact ⟨ht,hp.trans_eq (congrArg layerDecay (by field_simp))⟩

end NonparametricBayes
