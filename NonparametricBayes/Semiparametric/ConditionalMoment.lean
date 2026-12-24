/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.ShiftMass

/-! # The multiplicative error including renormalization
L’Huillier, Travis, Castillo, and Ray, arXiv:2301.08158v2, Theorem 2.2, PDF p. 8. A localized sandwich implies an exact exponential identity, including the correction from the mass of the retained set.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.FractionalPosterior

open scoped Topology

theorem between_exp {x y : ℝ≥0∞} {c d : ℝ} (hd : 0 ≤ d)
    (h : ENNReal.ofReal (exp (c-d))*y ≤ x ∧ x ≤ ENNReal.ofReal (exp (c+d))*y) :
    ∃ e : ℝ, |e| ≤ d ∧ x = ENNReal.ofReal (exp (c+e))*y := by
  by_cases hy : y = ⊤
  · subst y
    refine ⟨0,by simpa using hd,?_⟩
    have hh := h.1
    rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr (exp_pos _)).ne',top_le_iff] at hh
    rw [hh,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (exp_pos _)).ne']
  let F := fun e : ℝ => ENNReal.ofReal (exp (c+e))*y
  have hc : Continuous F :=
    (ENNReal.continuous_mul_const hy).comp (ENNReal.continuous_ofReal.comp (by fun_prop))
  obtain ⟨e,he,he'⟩ := intermediate_value_Icc (neg_le_self hd) hc.continuousOn
    (show x ∈ Icc (F (-d)) (F d) by simpa only [F,mem_Icc,← sub_eq_add_neg] using h)
  exact ⟨e,abs_le.mpr he,he'.symm⟩

theorem cond_exp_identity {x y p : ℝ≥0∞} {c e : ℝ}
    (hp : p ∈ Ioo (0:ℝ≥0∞) ∞) (he : x = ENNReal.ofReal (exp (c+e))*y) :
    x/p = ENNReal.ofReal (exp (c+(e-log p.toReal)))*y := by
  have hu := ENNReal.toReal_pos hp.1.ne' hp.2.ne
  rw [he,← add_sub_assoc,exp_sub,exp_log hu,ENNReal.ofReal_div_of_pos hu,
    ENNReal.ofReal_toReal hp.2.ne,div_eq_mul_inv,div_eq_mul_inv]
  ac_rfl

variable {I : Type*} {l : Filter I} {p x y : I → ℝ≥0∞} {d : I → ℝ} {c : ℝ}

theorem local_expansion (hp : Tendsto p l (𝓝 1)) (hd : Tendsto d l (𝓝 0))
    (h : ∀ᶠ i in l, 0 ≤ d i ∧ ENNReal.ofReal (exp (c-d i))*y i ≤ x i ∧
      x i ≤ ENNReal.ofReal (exp (c+d i))*y i) :
    ∃ e : I → ℝ, Tendsto e l (𝓝 0) ∧
      ∀ᶠ i in l, x i/p i = ENNReal.ofReal (exp (c+e i))*y i := by
  have hu (i) : ∃ e : ℝ, |e| ≤ |d i| ∧ (0 ≤ d i ∧
      ENNReal.ofReal (exp (c-d i))*y i ≤ x i ∧ x i ≤ ENNReal.ofReal (exp (c+d i))*y i →
      x i = ENNReal.ofReal (exp (c+e))*y i) := by
    by_cases hh : 0 ≤ d i ∧ ENNReal.ofReal (exp (c-d i))*y i ≤ x i ∧
        x i ≤ ENNReal.ofReal (exp (c+d i))*y i
    · obtain ⟨e,he,he'⟩ := between_exp hh.1 hh.2
      exact ⟨e,he.trans (le_abs_self _),fun _ => he'⟩
    exact ⟨0,by simp,fun h₀ => (hh h₀).elim⟩
  choose e he he' using hu
  have ht : Tendsto e l (𝓝 0) :=
    squeeze_zero_norm (show ∀ i, ‖e i‖ ≤ |d i| from fun i => by simpa using he i)
      (by simpa using hd.abs)
  have hh := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hp
  rw [ENNReal.toReal_one] at hh
  refine ⟨fun i => e i-log (p i).toReal,by simpa using ht.sub (hh.log one_ne_zero),?_⟩
  filter_upwards [h,hp.eventually (Ioo_mem_nhds zero_lt_one ENNReal.one_lt_top)]
    with i hi hi' using cond_exp_identity hi' (he' i hi)

end NonparametricBayes.FractionalPosterior
