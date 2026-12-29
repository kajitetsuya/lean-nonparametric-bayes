/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.VarianceDilation

/-! # Slow variation as a consequence of matching
GV (2017), Theorem 12.17(iv), pp. 386–387. Variance matching alone gives uniform stability under any bounded change in the ratio of precisions.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.WhiteNoise

open scoped Topology

def stable (A : ℕ → ℝ) := ∀ (m : ℕ → ℕ) (K : ℝ), 1 ≤ K →
  (∀ᶠ n in atTop, 0 < m n ∧ (n:ℝ) ≤ K*m n ∧ (m n:ℝ) ≤ K*n) →
    Tendsto (fun n => A (m n)/A n) atTop (𝓝 1)

def slow (A : ℕ → ℝ) := ∀ a : ℝ, 0 < a →
  Tendsto (fun n : ℕ => A ⌊a*n⌋₊/A n) atTop (𝓝 1)

theorem stable.slowly {A : ℕ → ℝ} (h : stable A) : slow A := by
  intro a ha
  let K := max 1 (max a (2/a))
  have hk : 1 ≤ K := le_max_left _ _
  have h₁ : a ≤ K := le_max_of_le_right (le_max_left _ _)
  have h₂ : 2/a ≤ K := le_max_of_le_right (le_max_right _ _)
  refine h (fun n => ⌊a*n⌋₊) K hk ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2/a))]
    with n hn
  have ht : 2 ≤ a*n := (div_le_iff₀' ha).mp hn
  have he := Nat.lt_floor_add_one (a*n)
  have hf : (0:ℝ) < ⌊a*n⌋₊ := by linarith
  refine ⟨by exact_mod_cast hf,?_,(Nat.floor_le (by positivity : 0 ≤ a*n)).trans
    (mul_le_mul_of_nonneg_right h₁ (by positivity))⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₂ hf.le)
  rw [div_mul_eq_mul_div,le_div_iff₀ ha]
  linarith

theorem stable.tendsto_half {A : ℕ → ℝ} (h : stable A) :
    Tendsto (fun n => A (n/2)/A n) atTop (𝓝 1) := by
  refine h (fun n => n/2) 3 (by norm_num) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  refine ⟨by omega,?_,?_⟩
  · exact_mod_cast (show n ≤ 3*(n/2) by omega)
  · exact_mod_cast (show n/2 ≤ 3*n by omega)

variable {c t : ℕ → ℝ} {v : ℕ → ℝ≥0}

theorem stable_variance (hv : ∀ i, 0 < v i) (hc : compatible c v)
    (h : c ≠ 0) (ht : Tendsto (fun n => gap c v (noise n) t) atTop (𝓝 0)) :
    stable (effective c v) := by
  intro m K hk hm
  have hh := ((tendsto_sampleVar_div_effective hv hc h ht).const_sub 1).const_mul K
  rw [sub_self,mul_zero] at hh
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [hm,eventually_gt_atTop 0] with n hn hn'
  have hp : 0 < effective c v n := (functional_positive hv hc h hn').2
  have hd := abs_effective_le_effective hc hn' hn.1 hk hn.2.1 hn.2.2
  rw [Real.dist_eq,div_sub_one hp.ne',abs_div,abs_of_pos hp]
  refine (div_le_div_of_nonneg_right hd hp.le).trans_eq ?_
  field_simp

end NonparametricBayes.WhiteNoise
