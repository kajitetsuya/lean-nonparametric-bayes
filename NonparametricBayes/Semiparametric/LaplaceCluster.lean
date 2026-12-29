/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.LaplaceCut

/-! # Identifying the transform of a weak cluster point
L’Huillier, Travis, Castillo, and Ray, arXiv:2301.08158v2, Theorem 2.2, PDF p. 8. For each test at t it is enough to control one further exponential moment at twice t.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.FractionalPosterior

open scoped Topology
variable {A : Type*} {l : Filter A} {P : A → ProbabilityMeasure ℝ} {Q : ProbabilityMeasure ℝ}

theorem expo_cut_le (t x : ℝ) (N : ℕ) :
    expo t x ≤ min (expo t x) ((N+1:ℕ):ℝ≥0∞) +
      ENNReal.ofReal (1/((N:ℝ)+1))*expo (2*t) x := by
  rcases le_total (exp (t*x)) ((N:ℝ)+1) with h|h
  · have hx : expo t x ≤ ((N+1:ℕ):ℝ≥0∞) := by
      simpa [expo,ENNReal.ofReal_add] using ENNReal.ofReal_le_ofReal h
    rw [min_eq_left hx]
    exact le_self_add
  refine le_trans ?_ le_add_self
  unfold expo
  rw [← ENNReal.ofReal_mul (by positivity),show 2*t*x = t*x+t*x by ring,exp_add]
  apply ENNReal.ofReal_le_ofReal
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul]
  exact mul_le_mul_of_nonneg_left h (exp_pos _).le

theorem laplace_le_truncated (P : ProbabilityMeasure ℝ) (t : ℝ) (N : ℕ) :
    laplace P t ≤ truncated P t (N+1) + ENNReal.ofReal (1/((N:ℝ)+1))*laplace P (2*t) := by
  refine (lintegral_mono fun x => expo_cut_le t x N).trans_eq ?_
  rw [lintegral_add_left ((expo_measurable t).min measurable_const),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rfl

theorem cluster_laplace_eq [l.NeBot] (hw : Tendsto P l (𝓝 Q))
    {t : ℝ} {a b : ℝ≥0∞} (ha : Tendsto (fun i => laplace (P i) t) l (𝓝 a))
    (hb : Tendsto (fun i => laplace (P i) (2*t)) l (𝓝 b)) (hf : b ≠ ⊤) :
    laplace Q t = a := by
  refine le_antisymm (laplace_le fun N => le_of_tendsto_of_tendsto'
    (tendsto_truncated hw t N) ha (fun i => truncated_le _ _ _)) ?_
  have he := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [ENNReal.ofReal_zero] at he
  have ht := (tendsto_const_nhds (x := laplace Q t)).add
    (ENNReal.Tendsto.mul_const he (Or.inr hf))
  rw [zero_mul,add_zero] at ht
  refine ge_of_tendsto' ht (fun N => ?_)
  have hu := (tendsto_truncated hw t (N+1)).add (ENNReal.Tendsto.const_mul hb
    (Or.inr (show ENNReal.ofReal (1/((N:ℝ)+1)) ≠ ⊤ from ENNReal.ofReal_ne_top)))
  exact (le_of_tendsto_of_tendsto' ha hu (fun i => laplace_le_truncated _ _ _)).trans
    (add_le_add (truncated_le _ _ _) le_rfl)

end NonparametricBayes.FractionalPosterior
