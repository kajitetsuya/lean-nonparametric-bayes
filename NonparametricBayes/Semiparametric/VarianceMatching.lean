/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.GaussianCriterion

/-! # Consequences of total variation convergence
GV (2017), Theorem 12.17, p. 386. Variance matching is necessary even for biased estimates. Convergence to a common positive variance and vanishing shift suffice.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.WhiteNoise

open scoped Topology
variable {A : Type*} {l : Filter A} {m u : A → ℝ} {v w : A → ℝ≥0}

theorem tendsto_tvDist_gaussianReal {b : ℝ} (hb : 0 < b)
    (hv : Tendsto (fun n => (v n:ℝ)) l (𝓝 b)) (hw : Tendsto (fun n => (w n:ℝ)) l (𝓝 b))
    (hm : Tendsto (fun n => m n-u n) l (𝓝 0)) :
    Tendsto (fun n => tvDist (gaussianReal (m n) (v n)) (gaussianReal (u n) (w n))) l (𝓝 0) := by
  have hp : ∀ᶠ n in l, 0 < v n ∧ 0 < w n := by
    filter_upwards [hv.eventually (lt_mem_nhds hb),hw.eventually (lt_mem_nhds hb)]
      with n hn hn' using ⟨hn,hn'⟩
  apply (tendsto_tvDist_gaussianReal_iff hp).mpr
  constructor
  · simpa using! ((hv.sub hw).div (hv.add hw) (by positivity)).abs
  simpa using! (hm.pow 2).div (hv.add hw) (by positivity)

theorem gaussian_necessary (hp : ∀ᶠ n in l, 0 < v n ∧ 0 < w n)
    (ht : Tendsto (fun n => tvDist (gaussianReal (m n) (v n)) (gaussianReal (u n) (w n)))
      l (𝓝 0)) :
    Tendsto (fun n => (v n:ℝ)/w n) l (𝓝 1) ∧
    Tendsto (fun n => (m n-u n)^2/(w n:ℝ)) l (𝓝 0) := by
  obtain ⟨ha,hb⟩ := (tendsto_tvDist_gaussianReal_iff hp).mp ht
  have hh : Tendsto (fun n => ((v n:ℝ)-w n)/((v n:ℝ)+w n)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Real.norm_eq_abs] using ha
  have h₀ : Tendsto (fun n => (v n:ℝ)/w n) l (𝓝 1) := by
    have hx := (hh.const_add 1).div (hh.const_sub 1) (by norm_num)
    rw [add_zero,sub_zero,div_one] at hx
    refine hx.congr' ?_
    filter_upwards [hp] with n hn
    have hv : 0 < (v n:ℝ) := hn.1
    have hw : 0 < (w n:ℝ) := hn.2
    simp only [Pi.div_apply]
    have hne : 0 < 1-((v n:ℝ)-w n)/((v n:ℝ)+w n) := by
      rw [sub_pos,div_lt_iff₀ (by positivity)]
      linarith
    rw [div_eq_div_iff hne.ne' hw.ne']
    field_simp
    ring
  refine ⟨h₀,?_⟩
  have hx := hb.mul (h₀.add_const 1)
  rw [zero_mul] at hx
  refine hx.congr' ?_
  filter_upwards [hp] with n hn
  have hv : 0 < (v n:ℝ) := hn.1
  have hw : 0 < (w n:ℝ) := hn.2
  field_simp

end NonparametricBayes.WhiteNoise
