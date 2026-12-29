/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Divergence.Affinity
public import NonparametricBayes.Contraction.Product

/-! # Product affinity and separation (GV 2017, Lemma B.8(ii)–(iv), p. 523) -/
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
namespace NonparametricBayes
open Hellinger

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (P Q : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)]

/-- Affinity tensorizes even for incomparable supports. Use the product of the
coordinate-wise half mixtures as a common reference probability law. -/
theorem affinity_pi_eq :
    affinity (Measure.pi P) (Measure.pi Q) = ∏ i, affinity (P i) (Q i) := by
  let R := fun i => (2 : ℝ≥0∞)⁻¹ • (P i + Q i)
  have : ∀ i, IsProbabilityMeasure (R i) := fun i => ⟨by
    simp only [R, smul_apply, add_apply, measure_univ, smul_eq_mul,
      one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  have hp : ∀ i, P i ≪ R i := fun i =>
    (Measure.AbsolutelyContinuous.rfl.add_right (Q i)).smul_right (by simp)
  have hq : ∀ i, Q i ≪ R i := fun i =>
    (Measure.AbsolutelyContinuous.rfl.add_right' (P i)).smul_right (by simp)
  let f := fun i => affinityDensity (P i) (Q i) (R i)
  have hprod : affinityDensity (Measure.pi P) (Measure.pi Q) (Measure.pi R)
      =ᵐ[Measure.pi R] fun x => ∏ i, f i (x i) := by
    filter_upwards [rnDeriv_pi_ae_eq hp, rnDeriv_pi_ae_eq hq] with x hx hy
    dsimp only [f, affinityDensity]
    rw [hx, hy, ENNReal.toReal_prod, ENNReal.toReal_prod,
      Real.sqrt_prod _ (fun i _ => ENNReal.toReal_nonneg),
      Real.sqrt_prod _ (fun i _ => ENNReal.toReal_nonneg), ← Finset.prod_mul_distrib,
      ENNReal.ofReal_prod_of_nonneg (fun i _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  rw [affinity_eq (absolutelyContinuous_pi hp) (absolutelyContinuous_pi hq),
      lintegral_congr_ae hprod,
    lintegral_pi_prod (f := f) (fun i => measurable_affinityDensity _ _ _), ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => (affinity_eq (hp i) (hq i)).symm

omit [Fintype ι] in
/-- Union bound for one minus a product of numbers in the unit interval. -/
theorem deficit_prod_le (f : ι → ℝ) (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) (s : Finset ι) :
    1 - ∏ i ∈ s, f i ≤ ∑ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hl : ∏ i ∈ s, f i ≤ 1 := by
      simpa using Finset.prod_le_prod₀ (s := s) (f := f) (g := fun _ => (1 : ℝ))
        (fun i _ => (hf i).1) (fun i _ => (hf i).2)
    nlinarith [mul_nonneg (sub_nonneg.mpr (hf a).2) (sub_nonneg.mpr hl)]

/-- GV B.8(iii). The right side is an unnormalized sum of squared distances. -/
theorem hellingerSq_pi_le :
    hellingerSq (Measure.pi P) (Measure.pi Q) ≤ ∑ i, hellingerSq (P i) (Q i) := by
  have hs (i : ι) : hellingerSq (P i) (Q i) ≠ ∞ :=
    ne_top_of_le_ne_top (by norm_num) (hellingerSq_le_two _ _)
  apply (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top (by norm_num)
    (hellingerSq_le_two _ _)) (ENNReal.sum_ne_top.mpr (fun i _ => hs i))).mp
  rw [ENNReal.toReal_sum (fun i _ => hs i)]
  have h := deficit_prod_le (fun i => affinity (P i) (Q i))
    (fun i => ⟨affinity_nonneg _ _, affinity_le_one _ _⟩) Finset.univ
  rw [← affinity_pi_eq] at h
  simp only [affinity, sub_sub_cancel, ← Finset.sum_div] at h
  linarith

/-- Exponential separation for heterogeneous products (GV Appendix D, pp. 539–540). -/
theorem affinity_pi_le_exp :
    affinity (Measure.pi P) (Measure.pi Q) ≤
      Real.exp (-(∑ i, (hellingerSq (P i) (Q i)).toReal) / 2) := by
  rw [affinity_pi_eq, ← Finset.sum_neg_distrib, Finset.sum_div, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ => affinity_nonneg _ _) fun i _ => ?_
  unfold affinity
  linarith [Real.add_one_le_exp (-(hellingerSq (P i) (Q i)).toReal / 2)]

end NonparametricBayes
