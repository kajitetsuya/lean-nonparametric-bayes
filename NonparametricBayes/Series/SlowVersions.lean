/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.WeakMoment

/-! # Lower bounds for all posterior versions under finite-energy support
Agapiou, Castillo, and Egels, arXiv:2505.15543v2, Theorem 2, PDF p. 8. A weak first-moment bound is enough
for the arbitrary-version result above prior regularity 1/2.
The lower bound itself uses only positive mass on a fixed interval.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

open scoped Topology
attribute [local instance] isProbabilityMeasure_scaleLaw isProbabilityMeasure_productPrior
    isMarkovKernel_directData isMarkovKernel_directUpdate

variable {H : Measure ℝ} [IsProbabilityMeasure H] {A α β q : ℝ} {g : ℕ → ℝ}

theorem poly_power_ne_top (_hp : 0 < q) (hs : 1 < (1/2+α)*q) (n : ℕ) :
    seriesPower q (polySequence α n) ≠ ∞ := by
  have he := (summable_nat_rpow.mpr (by linarith : -(1/2+α)*q < -1)).comp_injective
    (show Function.Injective (fun i : ℕ => i+1) from fun _ _ h => Nat.add_right_cancel h)
  have hh : Summable fun i => |polySequence α n i|^q := by
    refine he.congr fun i => ?_
    have hf := zero_lt_one.trans_le (freq_ge i)
    change ((↑(i+1) : ℝ)^_) = _
    rw [Nat.cast_add,Nat.cast_one,polySequence,powerScale,abs_of_pos (by positivity),
      ← rpow_mul hf.le]
    rfl
  exact hh.tsum_ofReal_ne_top

theorem polynomial_support (hp : 0 < q) (hu : q ≤ 2) (hs : 1 < (1/2+α)*q)
    (hh : moment H q ≠ ∞) (n : ℕ) :
    ∀ᵐ f ∂Measure.infinitePi (productPrior H (polySequence α n)), seriesPower 2 f ≠ ∞ := by
  have hm : Measurable (seriesPower (I := ℕ) q) := Measurable.tsum fun i => by fun_prop
  have he := ae_lt_top hm (μ := Measure.infinitePi (productPrior H (polySequence α n)))
    (by rw [prior_power_eq H _ hp.le];exact ENNReal.mul_ne_top (poly_power_ne_top hp hs _) hh)
  exact he.mono fun _ h => series_square_ne_top hp hu h.ne

theorem weak_polynomial_support (ha : 1/2 < α) (hh : WeakTail H A) (n : ℕ) :
    ∀ᵐ f ∂Measure.infinitePi (productPrior H (polySequence α n)), seriesPower 2 f ≠ ∞ := by
  have hp : 1 < 1/2+α := by linarith
  have hx : 0 < 1/2+α := by linarith
  obtain ⟨q,hq,hu⟩ := exists_between (inv_lt_one_of_one_lt₀ hp)
  have h := (inv_pos.mpr hx).trans hq
  exact polynomial_support h (by linarith) (by rw [mul_comm];exact (inv_lt_iff_one_lt_mul₀ hx).mp hq)
    (hh.moment_ne_top h hu) n

theorem slow_every_version (ha : 0 < α) (hb : α < β)
    (hg : Summable (fun i => frequencyWeight β i*(g i)^2))
    (h : 0 < H (remote (bandFloor α)))
    (hs : ∀ᶠ n in atTop, ∀ᵐ f ∂Measure.infinitePi (productPrior H (polySequence α n)),
      seriesPower 2 f ≠ ∞)
    (R : ℕ → Kernel (ℕ → ℝ) (ℕ → ℝ)) [∀ n, IsMarkovKernel (R n)]
    (hr : ∀ᶠ n in atTop, IsPosterior (Measure.infinitePi (productPrior H (polySequence α n)))
      (directData n) (R n)) :
    Tendsto (fun n => ∫⁻ y, R n y {f | sequenceLoss g f ≤ ENNReal.ofReal (lowerScale H α n)}
      ∂directData n g) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ENNReal.ofReal (lowerScale H α n/2) ≤
      ∫⁻ y, ∫⁻ f, sequenceLoss g f ∂R n y ∂directData n g := by
  have he (i) : 0 ≤ frequencyWeight β i*(g i)^2 := by unfold frequencyWeight;positivity
  have hh :=
      (seriesPower_ne_top_and_abs_le (ha.trans hb) (ENNReal.ofReal_tsum_of_nonneg he hg).symm.le).1
  have hv : ∀ᶠ n in atTop, R n =ᵐ[directData n g] directUpdate H (polySequence α) n := by
    filter_upwards [hs,hr] with n hn hi
    have hu (i : ℕ) : |(fun _ : ℕ => √(n:ℝ)) i| ≤ √(n:ℝ) :=
      (abs_of_nonneg (sqrt_nonneg _)).le
    exact product_versions_ae_eq _ _ hi (hn.mono fun _ h => energy_ne_top (by norm_num) le_rfl h hu)
      (energy_ne_top (by norm_num) le_rfl hh hu)
  constructor
  · refine (tendsto_polynomial ha hb hg h).congr' ?_
    filter_upwards [hv] with n hn
    exact lintegral_congr_ae (hn.mono fun _ hy => by simp only [hy])
  filter_upwards [hv,eventually_ofReal_lowerScale_le_lintegral_directData ha hb hg h] with n hn hi
  exact hi.trans_eq (lintegral_congr_ae (hn.mono fun _ hy => by simp only [hy]))

end NonparametricBayes.HeavyTailedSeries
