/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.PowerCenter

/-! # Fractional contraction with row-dependent observations
L’Huillier, Travis, Castillo, and Ray, arXiv:2301.08158v2, Theorem 4.1, PDF p. 26. Use mₙ = n εₙ². The rate is the Rényi divergence threshold 4αₙmₙ/(1−αₙ) before dividing by n.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open Real (exp tendsto_exp_neg_atTop_nhds_zero)
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.FractionalPosterior

open scoped Topology

variable {A : Type*} {l : Filter A} {X Θ : A → Type*}
    [∀ n, MeasurableSpace (X n)] [∀ n, MeasurableSpace (Θ n)]

theorem tendsto_effective {P μ : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (P n)]
    [∀ n, SigmaFinite (μ n)] {π : ∀ n, Measure (Θ n)} [∀ n, IsProbabilityMeasure (π n)]
    {w : ∀ n, X n → Θ n → ℝ≥0∞} {r : ∀ n, X n → ℝ≥0∞} {a m : A → ℝ}
    {W : ∀ n, Set (Θ n)}
    (hw : ∀ n, Measurable (Function.uncurry (w n)))
    (F : ∀ n, Kernel (X n) (Θ n)) [∀ n, IsMarkovKernel (F n)]
    (ht : Tendsto (fun n => a n*m n) l atTop)
    (h : ∀ᶠ n in l, P n ≪ μ n ∧ (∀ᵐ θ ∂π n, (∫⁻ z, w n z θ ∂μ n) ≤ 1) ∧
      Measurable (r n) ∧ (∀ᵐ z ∂P n, r n z ∈ Ioo (0:ℝ≥0∞) ∞) ∧
      a n ∈ Ioo (0:ℝ) 1 ∧ MeasurableSet (W n) ∧
      ENNReal.ofReal (exp (-(a n*m n))) ≤ π n (W n) ∧
      ∀ θ ∈ W n, LogWeightBudget (P n) (fun z => w n z θ/r n z) (m n) (ENNReal.ofReal (m n)))
    {δ : ℝ≥0∞} (hd : 0 < δ) :
    Tendsto (fun n => P n {z | δ ≤
      updateKernel (π n) (poweredWeights (w n) (a n)) (measurable_poweredWeights (hw n) (a n))
        (F n) z (distant (P n) (w n) (r n) (a n) (m n))}) l (𝓝 0) := by
  have he := ENNReal.tendsto_ofReal (tendsto_exp_neg_atTop_nhds_zero.comp (ht.atTop_div_const (by norm_num : (0:ℝ) < 2)))
  rw [ENNReal.ofReal_zero] at he
  have hu := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (2:ℝ))).div_atTop ht)
  rw [ENNReal.ofReal_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [h,ht.eventually (eventually_ge_atTop 2),he.eventually (gt_mem_nhds hd)]
    with n hn hn' he'
  obtain ⟨hP,hq,hr,hz,ha,hW,hp,hg⟩ := hn
  refine le_trans (measure_mono ?_) (effective_tail_le hP (hw n) hq hr hz (F n) ha hW hn' hp hg)
  exact fun _ hx => le_trans he'.le hx

theorem logWeightBudget_ofReal {Y : Type*} [MeasurableSpace Y] {P : Measure Y}
    {w : Y → ℝ≥0∞} {g : Y → ℝ} {m : ℝ} (hg : Measurable g)
    (he : ∀ᵐ x ∂P, w x = ENNReal.ofReal (exp (-g x)))
    (hkl : (∫ x, g x ∂P) ≤ m)
    (hi : Integrable (fun x => (g x - ∫ y, g y ∂P)^2) P)
    (hv : (∫ x, (g x - ∫ y, g y ∂P)^2 ∂P) ≤ m) :
    LogWeightBudget P w m (ENNReal.ofReal m) := by
  refine ⟨g,_,hg,hkl,he,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hv

end NonparametricBayes.FractionalPosterior
