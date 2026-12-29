/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.PathEvidence
public import NonparametricBayes.Contraction.StrongTesting

/-! # A corrected extended Schwartz theorem

GV (2017), pp. 138–140, Definition 6.15 and Theorem 6.17(a)–(b).
Require positive mass of comparison laws with sufficiently small KL cost.
A KL infimum over an otherwise unconstrained set would admit a null minimizer.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]

/-- Inner KL support. The parameter map need not make KL neighborhoods measurable. -/
def HasKLSupport (P : Measure X) (q : Θ → Measure X) (π : Measure Θ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ W : Set Θ, MeasurableSet W ∧ 0 < π W ∧
    ∀ θ ∈ W, kl P (q θ) < ENNReal.ofReal ε

private theorem summable_miss {c C : ℝ} (hc : c < C)
    {d : ℝ≥0∞} (hd : d ≠ 0) (f : ℕ → ℝ≥0∞)
    (h : ∀ n, f n ≤ ENNReal.ofReal (Real.exp (-(n*C)))) :
    (∑' n : ℕ, (ENNReal.ofReal (Real.exp (-(n*c))) * d)⁻¹ * f n) ≠ ∞ := by
  have hs := (Real.summable_exp_nat_mul_iff.mpr (sub_neg.mpr hc)).tsum_ofReal_lt_top.ne
  have ht := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hd) hs
  rw [← ENNReal.tsum_mul_left] at ht
  refine ne_top_of_le_ne_top ht (tsum_le_tsum fun n => ?_)
  apply (mul_le_mul' le_rfl (h n)).trans
  rw [ENNReal.mul_inv, mul_comm _ d⁻¹, mul_assoc, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
    ← ENNReal.ofReal_mul (by positivity), ← Real.exp_neg, ← Real.exp_add]
  · exact le_of_eq (by congr 3; ring)
  · exact Or.inl (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  · exact Or.inl ENNReal.ofReal_ne_top

variable [∀ n : ℕ, MeasurableSpace.CountableOrCountablyGenerated Θ (Fin n → X)]
  {P : Measure X} [IsProbabilityMeasure P] {π : Measure Θ} [IsProbabilityMeasure π]
  {K : ∀ n : ℕ, Kernel Θ (Fin n → X)} [∀ n, IsMarkovKernel (K n)]
  {R : ∀ n : ℕ, Kernel (Fin n → X) Θ} [∀ n, IsMarkovKernel (R n)]

/-- Positive-mass version of GV 6.17(a). No uniform convergence or common
domination over the parameter set is assumed. Only comparison laws on the
witness have to be products. The bad sets and tests may vary with n. -/
theorem extended_schwartz
    (hR : ∀ n, IsPosterior π (K n) (R n)) (q : Θ → Measure X)
    [∀ θ, IsProbabilityMeasure (q θ)] {W : Set Θ} (hW : MeasurableSet W)
    (hm : 0 < π W) (hK : ∀ n θ, θ ∈ W → K n θ = sampleLaw (q θ) n)
    {c C : ℝ} (hc : c < C) (hkl : ∀ θ ∈ W, kl P (q θ) < ENNReal.ofReal c)
    (A : ℕ → Set Θ) (ha : ∀ n, MeasurableSet (A n))
    (a b : ∀ n : ℕ, (Fin n → X) → ℝ≥0∞) (hb : ∀ n, Measurable (b n))
    (hab : ∀ n x, 1 ≤ a n x + b n x)
    (hsize : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P),
      Tendsto (fun n => a n (prefixSample n ω)) atTop (𝓝 0))
    (hmiss : ∀ n, (∫⁻ θ in A n, ∫⁻ x, b n x ∂K n θ ∂π) ≤
      ENNReal.ofReal (Real.exp (-(n*C)))) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P),
      Tendsto (fun n => R n (prefixSample n ω) (A n)) atTop (𝓝 0) := by
  obtain ⟨d, hd, hd'⟩ := exists_between hm
  have ht : d < ∞ := hd'.trans_le le_top
  let w := fun n ω => ratio (sampleLaw P n) (K n) (prefixSample n ω)
  have hw (n) : Measurable (Function.uncurry (w n)) := by
    have hy : Measurable (prefixSample (X := X) n) := (measurePreserving_prefix P n).measurable
    exact (measurable_ratio _ _).comp ((hy.comp measurable_fst).prodMk measurable_snd)
  let z := fun n : ℕ => ENNReal.ofReal (Real.exp (-(n*c))) * d
  have hz (n) : z n ∈ Ioo 0 ∞ :=
    ⟨ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hd.ne',
      lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht.ne)⟩
  refine ae_tendsto_rejection_of_evidence (Y := fun n => prefixSample n)
    (measurePreserving_prefix P) hR A ha (fun n x => ∫⁻ θ, ratio (sampleLaw P n) (K n) x θ ∂π)
    (fun n => (measurable_ratio _ _).lintegral_prod_right)
    (fun n => withDensity_lintegral_ratio_le_bind _ _ _) z hz ?_ a b hb hab hsize
    (summable_miss hc hd.ne' _ hmiss)
  apply ae_eventually_le_evidence hd' hw (fun n => ENNReal.ofReal (Real.exp (-(n*c))))
  filter_upwards [ae_restrict_mem hW] with θ hθ
  exact ae_eventually_ofReal_exp_neg_le_ratio θ (fun n => hK n θ hθ)
    ((hkl θ hθ).trans_le le_top) (ENNReal.toReal_lt_of_lt_ofReal (hkl θ hθ))

/-- GV 6.17(b) under inner KL support. Exponentially small prior sets receive
vanishing posterior mass almost surely. -/
theorem ae_tendsto_rejects_prior
    (hR : ∀ n, IsPosterior π (K n) (R n)) (q : Θ → Measure X)
    [∀ θ, IsProbabilityMeasure (q θ)] (hK : ∀ n θ, K n θ = sampleLaw (q θ) n)
    (hs : HasKLSupport P q π) (A : ℕ → Set Θ) (ha : ∀ n, MeasurableSet (A n))
    {C : ℝ} (hc : 0 < C) (hm : ∀ n, π (A n) ≤ ENNReal.ofReal (Real.exp (-(n*C)))) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P),
      Tendsto (fun n => R n (prefixSample n ω) (A n)) atTop (𝓝 0) := by
  obtain ⟨W, hW, hw, hk⟩ := hs (C/2) (half_pos hc)
  refine extended_schwartz hR q hW hw (fun n θ _ => hK n θ) (half_lt_self hc) hk A ha
    (fun _ _ => 0) (fun _ _ => 1) (fun _ => measurable_const) (fun _ _ => by simp)
    (.of_forall fun _ => tendsto_const_nhds) ?_
  intro n
  simpa using hm n

end NonparametricBayes
