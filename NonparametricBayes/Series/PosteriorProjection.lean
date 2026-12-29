/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.ProjectionRisk
public import NonparametricBayes.Series.SequenceTransfer
public import NonparametricBayes.Series.PowerContraction

/-! # A finite-sample risk bound for every sequence posterior version
GV (2017), Theorem 9.21, pp. 257–259. Weighted ellipsoids can
be centered at the prior mean. No upper bound on the prior
variances is imposed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes

variable {ι : Type*} [Countable ι] {m t : ι → ℝ} {b : ι → ℝ}

omit [Countable ι] in
theorem tsum_ofReal_sq_ne_top {E : ℝ} (h : ∀ i, 1 ≤ b i)
    (he : (∑' i, ENNReal.ofReal (b i*(m i-t i)^2)) ≤ ENNReal.ofReal E)
    {v : ℝ≥0} (hv : v ≠ 0) :
    (∑' i, ENNReal.ofReal ((t i-m i)^2/(2*(v:ℝ)))) ≠ ∞ := by
  have hp : 0 < 2*(v:ℝ) := by positivity
  have ht : (ENNReal.ofReal E * (ENNReal.ofReal (2*(v:ℝ)))⁻¹) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hp).ne')
  refine ne_top_of_le_ne_top ht (le_trans ?_ (mul_le_mul' he le_rfl))
  rw [← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun i => ?_
  rw [ENNReal.ofReal_div_of_pos hp,div_eq_mul_inv,sub_sq_comm]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (sq_nonneg _) (h i))) le_rfl

theorem posterior_projection_risk_le (I : Finset ι) {w : ι → ℝ≥0} {v : ℝ≥0} (hv : v ≠ 0)
    {E D r : ℝ} (hE : 0 ≤ E) (hD : 1 ≤ D) (hb : ∀ i, 1 ≤ b i)
    (he : (∑' i, ENNReal.ofReal (b i*(m i-t i)^2)) ≤ ENNReal.ofReal E)
    (hs : I.card * (v:ℝ) ≤ r^2)
    (ha : ∀ i ∈ I, 1 ≤ D*I.card*(w i:ℝ)*b i)
    (ho : ∀ i ∉ I, w i = 0 ∧ 1 ≤ r^2*b i)
    {R : Kernel (ι → ℝ) (ι → ℝ)} [IsMarkovKernel R]
    (hR : IsPosterior (sequenceLaw m w) (sequenceExperiment (fun _ => v)) R) :
    (∫⁻ y, ∫⁻ x, sequenceLoss t x ∂R y ∂sequenceLaw t (fun _ => v)) ≤
      ENNReal.ofReal (D*E+2) * ENNReal.ofReal (r^2) := by
  have hD' : 0 < D := by linarith
  have hr := sequencePosterior_ae I m t w (fun _ => v) (fun _ => hv)
    (fun i hi => (ho i hi).1) (tsum_ofReal_sq_ne_top hb he hv) hR
  have hl (i) (hi : i ∈ I) : (v:ℝ) ≤ (w i:ℝ)*(D*r^2*b i) := by
    have hp : 0 ≤ b i := le_trans zero_le_one (hb i)
    calc
      _ ≤ D*I.card*(w i:ℝ)*b i*v := le_mul_of_one_le_left (NNReal.coe_nonneg _) (ha i hi)
      _ = (w i:ℝ)*(D*(I.card*(v:ℝ))*b i) := by ring
      _ ≤ _ := by gcongr
  have hh (i) (hi : i ∉ I) : w i = 0 ∧ 1 ≤ D*r^2*b i := by
    refine ⟨(ho i hi).1,(ho i hi).2.trans ?_⟩
    rw [mul_assoc]
    exact le_mul_of_one_le_left (zero_le_one.trans (ho i hi).2) hD
  refine le_trans (le_of_eq (lintegral_congr_ae ?_))
    ((sequence_projection_le I m t w hv (by positivity : 0 ≤ D*r^2) hl hh).trans ?_)
  · filter_upwards [hr] with y hy
    rw [hy]
  apply (add_le_add (mul_le_mul' le_rfl he) (le_refl _)).trans
  rw [← ENNReal.ofReal_mul' hE,← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul' (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith

/-- The `ℓ²` distance between two sequences, possibly infinite. -/
def sequenceDistance (t x : ι → ℝ) := sequenceLoss t x ^ (1/2:ℝ)

omit [Countable ι] in
theorem sequenceDistance_sq (x : ι → ℝ) :
    sequenceDistance t x ^ 2 = sequenceLoss t x := by
  rw [sequenceDistance,← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
  norm_num

theorem measurable_sequenceDistance (t : ι → ℝ) : Measurable (sequenceDistance t) := by
  have h : Measurable (sequenceLoss t) := Measurable.tsum (fun i => by fun_prop)
  exact h.pow_const _

end NonparametricBayes
