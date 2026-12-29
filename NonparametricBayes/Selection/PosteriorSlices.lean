/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.BandExponent
public import Mathlib.Analysis.Convex.Integral

/-! # Discrete tail integration and posterior means
Han, arXiv:1704.07513v3, Theorem 2.3(3), PDF p. 8. An arbitrary nonnegative loss is
integrated using its strict superlevel sets. Jensen is separate
and permits functions of the parameter in a Banach space.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    {P : Measure X} [IsProbabilityMeasure P] {R : Kernel X Θ} [IsMarkovKernel R]
    {D : Θ → ℝ} {u : ℝ}

def lossSlice (D : Θ → ℝ) (u : ℝ) (k : ℕ) := {θ | ((k:ℝ)+1)*u < D θ}

omit [MeasurableSpace Θ] in
theorem slice_count_le (hu : 0 < u) (D : Θ → ℝ) (θ : Θ) :
    ENNReal.ofReal (D θ) ≤ ENNReal.ofReal u *
      (1 + ∑' k : ℕ, (lossSlice D u k).indicator (1 : Θ → ℝ≥0∞) θ) := by
  let n := ⌈D θ / u⌉₊
  have he : D θ ≤ u*(1+((n-1:ℕ):ℝ)) := by
    have h : D θ / u ≤ (n:ℝ) := Nat.le_ceil _
    have hh : n ≤ 1+(n-1) := by omega
    have hi : (n:ℝ) ≤ 1+((n-1:ℕ):ℝ) := by exact_mod_cast hh
    rw [mul_comm]
    exact (div_le_iff₀ hu).mp (h.trans hi)
  have hk (k : ℕ) (h : k ∈ Finset.range (n-1)) : θ ∈ lossSlice D u k := by
    have hi : k+1 < n := by have := Finset.mem_range.mp h;omega
    have ht : ((k+1:ℕ):ℝ) < D θ/u := Nat.lt_ceil.mp hi
    exact (lt_div_iff₀ hu).mp (by simpa using ht)
  refine (ENNReal.ofReal_le_ofReal he).trans ?_
  rw [ENNReal.ofReal_mul hu.le,ENNReal.ofReal_add (by norm_num) (by positivity),
    ENNReal.ofReal_one,ENNReal.ofReal_natCast]
  refine mul_le_mul' le_rfl (add_le_add le_rfl ?_)
  have hs : (∑ k ∈ Finset.range (n-1), (lossSlice D u k).indicator (1 : Θ → ℝ≥0∞) θ) =
      ((n-1:ℕ):ℝ≥0∞) := by
    rw [Finset.sum_congr rfl (fun k h => indicator_of_mem (hk k h) (1 : Θ → ℝ≥0∞))]
    simp
  exact hs.ge.trans (sum_le_tsum _)

theorem posterior_slices_le (hu : 0 < u) (hd : Measurable D) :
    (∫⁻ x, ∫⁻ θ, ENNReal.ofReal (D θ) ∂R x ∂P) ≤
      ENNReal.ofReal u * (1 + ∑' k : ℕ, ∫⁻ x, R x (lossSlice D u k) ∂P) := by
  have hm (k) : MeasurableSet (lossSlice D u k) := measurableSet_lt measurable_const hd
  have he (x : X) : (∫⁻ θ, ENNReal.ofReal (D θ) ∂R x) ≤
      ENNReal.ofReal u * (1 + ∑' k : ℕ, R x (lossSlice D u k)) := by
    refine (lintegral_mono (slice_count_le hu D)).trans_eq ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left measurable_const,
      lintegral_one,measure_univ,lintegral_tsum (fun k => (show Measurable ((lossSlice D u k).indicator (1 : Θ → ℝ≥0∞)) from
        measurable_const.indicator (hm k)).aemeasurable)]
    simp_rw [lintegral_indicator_one (hm _)]
  refine (lintegral_mono he).trans_eq ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left measurable_const,
    lintegral_one,measure_univ,lintegral_tsum (fun k => (R.measurable_coe (hm k)).aemeasurable)]

theorem geometric_posterior_loss_le (hu : 0 < u) (hd : Measurable D) {T : ℝ} (ht : 1 ≤ T)
    {c : ℝ≥0∞} (h : ∀ k : ℕ, (∫⁻ x, R x (lossSlice D u k) ∂P) ≤ c*layerDecay T^(k+1)) :
    (∫⁻ x, ∫⁻ θ, ENNReal.ofReal (D θ) ∂R x ∂P) ≤
      ENNReal.ofReal u * (1 + c*(2*layerDecay T)) := by
  refine (posterior_slices_le hu hd).trans (mul_le_mul' le_rfl (add_le_add le_rfl ?_))
  refine (tsum_le_tsum h).trans ?_
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_add_one]
  exact mul_le_mul' le_rfl (layerSeries_le ht)

omit [IsProbabilityMeasure P] in
theorem posterior_mean_jensen_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {s : Set E} {g : E → ℝ} {f : Θ → E}
    (hg : ConvexOn ℝ s g) (hc : ContinuousOn g s) (hs : IsClosed s) (hn : ∀ y ∈ s, 0 ≤ g y)
    (hi : ∀ᵐ x ∂P, (∀ᵐ θ ∂R x, f θ ∈ s) ∧ Integrable f (R x) ∧ Integrable (g ∘ f) (R x)) :
    (∫⁻ x, ENNReal.ofReal (g (∫ θ, f θ ∂R x)) ∂P) ≤
      ∫⁻ x, ∫⁻ θ, ENNReal.ofReal (g (f θ)) ∂R x ∂P := by
  refine lintegral_mono_ae ?_
  filter_upwards [hi] with x hx
  exact (ENNReal.ofReal_le_ofReal (hg.map_integral_le hc hs hx.1 hx.2.1 hx.2.2)).trans_eq
    (ofReal_integral_eq_lintegral_ofReal hx.2.2 (hx.1.mono fun θ hθ => hn _ hθ))

end NonparametricBayes
