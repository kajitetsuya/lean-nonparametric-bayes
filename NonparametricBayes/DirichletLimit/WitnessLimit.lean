/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.TransformWitness

/-! # Domination on compact Laplace intervals
Ray and van der Vaart, EJS 15 (2021), Theorem 1, p. 2225. Arbitrary measurable error witnesses, including infinite values on exceptional rows.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LaplaceTransform

open scoped Topology

variable {M : ℕ → ℝ} {d e : ℕ → ℝ≥0∞} {T c u : ℝ}

theorem tendsto_cap_shift (hM : Tendsto (fun n => M n / √n) atTop (𝓝 0)) (y : ℝ) :
    Tendsto (fun n => (y+M n)/√n) atTop (𝓝 0) := by
  simpa only [add_div,zero_add,Function.comp_apply] using
    ((tendsto_const_nhds (x := y)).div_atTop
      (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).add hM

theorem ready_eventually (hM : Tendsto (fun n => M n / √n) atTop (𝓝 0))
    (hd : Tendsto d atTop (𝓝 0)) (he : Tendsto e atTop (𝓝 0)) (hu : c*T^2 < u) :
    ∀ᶠ n in atTop, ready n T (M n) c u (d n) (e n) := by
  have h₁ := ((tendsto_cap_shift hM (2*c)).const_mul T).const_add (c*T^2)
  rw [mul_zero,add_zero] at h₁
  have h₂ := hM.const_mul (2*T)
  rw [mul_zero] at h₂
  have h₃ := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he
  rw [ENNReal.toReal_zero] at h₃
  filter_upwards [hd.eventually (gt_mem_nhds ENNReal.zero_lt_top),
    he.eventually (gt_mem_nhds ENNReal.zero_lt_top),
    h₃.eventually (gt_mem_nhds zero_lt_one),h₁.eventually (gt_mem_nhds hu),
    h₂.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/6))] with n h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁.ne,h₂.ne,h₃.le,h₄.le,h₅.le⟩

theorem tendsto_witness (hM : Tendsto (fun n => M n / √n) atTop (𝓝 0))
    (hd : Tendsto d atTop (𝓝 0)) (he : Tendsto e atTop (𝓝 0)) (hu : c*T^2 < u)
    (m q a C δ : ℝ) :
    Tendsto (fun n => witness n T (M n) m q a C c u δ (d n) (e n)) atTop (𝓝 0) := by
  let b := ceiling q T
  have hr : Tendsto (fun n : ℕ => error n (2*T*(M n/√n)) b) atTop (𝓝 0) :=
    error_tendsto tendsto_natCast_atTop_atTop (by simpa using hM.const_mul (2*T)) b
  have hp : Tendsto (fun n => priorCost a C c (M n) T u δ n) atTop (𝓝 0) := by
    simpa [price,priorCost] using (((((tendsto_cap_shift hM 1).const_mul T).mul_const
      (C/a)).mul_const (exp c)).div_const δ).mul_const (exp (a*cumulant (u+δ)))
  have hd' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hd
  have he' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he
  have hs : Tendsto (fun n => spread m (d n).toReal (e n).toReal) atTop (𝓝 0) := by
    simpa [spread,Function.comp_def] using he'.add (hd'.mul (hd'.add_const (2*m)))
  have ht : Tendsto (fun n => totalError n T (M n) m q (d n).toReal (e n).toReal a C c u δ)
      atTop (𝓝 0) := by
    simpa [totalError,b] using ((hp.mul (hr.const_add (exp (b/2)))).add hr).add
      (((hs.const_mul (T^2)).div_const 2).mul_const (exp (b/2)))
  refine ht.congr' ?_
  filter_upwards [ready_eventually hM hd he hu] with n hn
  simp only [witness,hn,↓reduceIte]

end NonparametricBayes.LaplaceTransform
