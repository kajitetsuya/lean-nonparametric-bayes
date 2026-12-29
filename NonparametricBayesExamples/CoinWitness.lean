/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayesExamples.CoinBands
public import NonparametricBayes.Contraction.LocalIID
public import NonparametricBayes.Divergence.IIDContraction

/-! # Bernoulli local information and prior ratios
An application of Kaji's Hellinger and tail-log comparison at the
parametric scale. See GV (2017), Theorem 8.11, pp. 200–202.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes.Examples
open Hellinger

/-- One unit of unscaled information. -/
def coinRadius (n : ℕ) := (Real.sqrt n)⁻¹

theorem coinRadius_pos {n : ℕ} (hn : 0 < n) : 0 < coinRadius n := by
  unfold coinRadius
  positivity

theorem coinRadius_information {n : ℕ} (hn : 0 < n) : n * coinRadius n ^ 2 = 1 := by
  unfold coinRadius
  rw [inv_pow, Real.sq_sqrt (by positivity), mul_inv_cancel₀ (by positivity)]

theorem coinRadius_tendsto : Tendsto coinRadius atTop (𝓝 0) :=
  (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop

theorem coin_witness_mass {p r : ℝ} (hp : 0 ≤ p) (h : p + r ≤ 1) :
    uniformPrior (Icc p (p+r)) = ENNReal.ofReal r := by
  rw [uniformPrior, Measure.restrict_apply measurableSet_Icc,
    inter_eq_self_of_subset_left (Icc_subset_Icc hp h), Real.volume_Icc, add_sub_cancel_left]

theorem coin_band_mass {p r : ℝ} (hp : 0 ≤ p) (h : p+r ≤ 1) (hr : 0 < r)
    (j : ℕ) (hj : 384 ≤ j) :
    uniformPrior (band (Icc 0 1) (fun x => |p-x|) (j*r)) ≤
      uniformPrior (Icc p (p+r)) * ENNReal.ofReal (Real.exp ((j:ℝ)^2/96)) := by
  let t := (j:ℝ)*r
  have hs : band (Icc 0 1) (fun x => |p-x|) (j*r) ⊆ Icc (p-2*t) (p+2*t) := by
    intro x hx
    have ht : |p-x| ≤ 2*t := hx.2.2
    exact ⟨by linarith [(abs_le.mp ht).2], by linarith [(abs_le.mp ht).1]⟩
  apply (measure_mono hs).trans
  apply (Measure.restrict_le_self (μ := (volume : Measure ℝ)) (s := Icc 0 1) _).trans
  rw [Real.volume_Icc, coin_witness_mass hp h, ← ENNReal.ofReal_mul hr.le]
  apply ENNReal.ofReal_le_ofReal
  have hj' : (384 : ℝ) ≤ j := by exact_mod_cast hj
  have he : 4*(j:ℝ) ≤ Real.exp ((j:ℝ)^2/96) :=
    le_trans (by nlinarith) (Real.add_one_le_exp _)
  unfold t
  linarith [mul_le_mul_of_nonneg_left he hr.le]

theorem coin_local_witness {p a v : ℝ} (ha : 0 < a) (hp : 2*a ≤ p) (hq : 2*a ≤ 1-p)
    (hk : klUpperCoeff a⁻¹ * (2/a) < v)
    (hv : variationUpperCoeff a⁻¹ 2 * (2/a) < v)
    {n : ℕ} (hn : 0 < n) (hr : coinRadius n ≤ a)
    {θ : ℝ} (hθ : θ ∈ Icc p (p + coinRadius n)) :
    ∃ hf : FiniteKL (flips n p) (flips n θ),
      (kl (flips n p) (flips n θ)).toReal ≤ v ∧
      centeredLogMoment (flips n p) (flips n θ) 2 hf ≤ ENNReal.ofReal v := by
  have hc : 1 < a⁻¹ := (one_lt_inv₀ ha).mpr (by linarith)
  have h₁ : a ≤ θ := by linarith [hθ.1]
  have h₂ : a ≤ 1-θ := by linarith [hθ.2]
  have hmem : θ ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hsq : (hellingerSq (coin p) (coin θ)).toReal ≤ 2/a * coinRadius n ^ 2 := by
    have he := coin_local_quadratic (x := p) ha (by linarith) (by linarith) hmem
    have hg : (p-θ)^2 ≤ coinRadius n ^ 2 := by
      rw [← neg_sq]
      exact pow_le_pow_left₀ (by linarith [hθ.1]) (by linarith [hθ.2]) _
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ ha).mpr (by nlinarith)
  have htail : tailLogMoment (coin p) (coin θ) a⁻¹ 2 = 0 := by
    apply tailLogMoment_eq_zero_of_atoms _ _ ha
    intro x
    cases x
    · rwa [coin_false hmem, ENNReal.toReal_ofReal (sub_nonneg.mpr hmem.2)]
    · rwa [coin_true hmem, ENNReal.toReal_ofReal hmem.1]
  have hv' : 0 < v := (mul_pos (klUpperCoeff_pos _) (by positivity)).trans hk
  have ht := inKLRegion_of_zero_tail (w := v * coinRadius n^2) hc hsq htail
    (by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right hk (sq_pos_of_pos (coinRadius_pos hn)))
    (by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right hv (sq_pos_of_pos (coinRadius_pos hn)))
  have hh := exists_iid_information (mul_nonneg hv'.le (sq_nonneg _)) n ht
  rw [mul_left_comm, coinRadius_information hn, mul_one] at hh
  exact hh

end NonparametricBayes.Examples
