/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.FactorEvidence
public import NonparametricBayes.Selection.PrefixFactor
public import NonparametricBayes.Consistency.Schwartz
public import NonparametricBayes.Testing.SimpleTest
public import NonparametricBayes.Testing.ProductAffinity
public import NonparametricBayes.Divergence.Separation

/-! # Point-null factors at every alternative in KL support
GV (2017), Theorem 10.24(ii), p. 300. Distinguish the
point hypothesis from the actual law by product affinity.
An alternative witness supplies the denominator, independently
of the prior used to weight the competing hypotheses.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem exists_point_test_exponential (hne : P ≠ Q) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∃ s : Set (Fin n → X), MeasurableSet s ∧
      sampleLaw P n s ≤ ENNReal.ofReal (exp (-(n*C))) ∧
      sampleLaw Q n sᶜ ≤ ENNReal.ofReal (exp (-(n*C))) := by
  let D := (hellingerSq P Q).toReal
  have ht := (hellingerSq_le_two P Q).trans_lt (by norm_num : (2:ℝ≥0∞) < ∞)
  have hd : 0 < D := ENNReal.toReal_pos (fun h => hne (eq_of_hellingerSq_zero h)) ht.ne
  refine ⟨D/2,half_pos hd,fun n => ?_⟩
  obtain ⟨s,hs,h₁,h₂⟩ := exists_affinity_test (sampleLaw P n) (sampleLaw Q n)
  have he : affinity (sampleLaw P n) (sampleLaw Q n) ≤ exp (-(n*(D/2))) := by
    apply (affinity_pi_le_exp (fun _ : Fin n => P) (fun _ => Q)).trans_eq
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold D
    congr 1
    ring
  exact ⟨s,hs,h₁.trans (ENNReal.ofReal_le_ofReal he),h₂.trans (ENNReal.ofReal_le_ofReal he)⟩

theorem tsum_ne_top {c C : ℝ} (hc : c < C)
    {d : ℝ≥0∞} (hd : d ≠ 0) {f : ℕ → ℝ≥0∞}
    (h : ∀ n, f n ≤ ENNReal.ofReal (exp (-(n*C)))) :
    (∑' n : ℕ, (ENNReal.ofReal (exp (-(n*c))) * d)⁻¹ * f n) ≠ ∞ := by
  have hs := (Real.summable_exp_nat_mul_iff.mpr (sub_neg.mpr hc)).tsum_ofReal_lt_top.ne
  have ht := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hd) hs
  rw [← ENNReal.tsum_mul_left] at ht
  refine ne_top_of_le_ne_top ht (tsum_le_tsum fun n => ?_)
  apply (mul_le_mul' le_rfl (h n)).trans
  rw [ENNReal.mul_inv,mul_comm _ d⁻¹,mul_assoc,← ENNReal.ofReal_inv_of_pos (exp_pos _),
    ← ENNReal.ofReal_mul (inv_pos.mpr (exp_pos _)).le,← exp_neg,← exp_add]
  · exact le_of_eq (by congr 3;ring)
  · exact Or.inl (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
  exact Or.inl ENNReal.ofReal_ne_top

theorem ae_tendsto_pointFactor_alternative
    [∀ n : ℕ, MeasurableSpace.CountableOrCountablyGenerated Θ (Fin n → X)]
    {q : Kernel Θ X} [IsMarkovKernel q] {p : Measure Θ} [IsProbabilityMeasure p]
    (hne : P ≠ Q) (hk : HasKLSupport P q p) :
    ∀ᵐ z ∂Measure.infinitePi (fun _ : ℕ => P),
      Tendsto (fun n => pointFactor Q q p n (prefixSample n z)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hT⟩ := exists_point_test_exponential hne
  choose s hs ha hb using hT
  obtain ⟨W,hW,hp,hw⟩ := hk (C/2) (half_pos hC)
  obtain ⟨d,hd,hd'⟩ := exists_between hp
  let K := fun n : ℕ => finiteExperiment (fun _ : Fin n => q)
  let w := fun n => ratio (sampleLaw P n) (K n)
  let Z := fun n x => ∫⁻ θ, w n x θ ∂p
  let z := fun n : ℕ => ENNReal.ofReal (exp (-(n*(C/2)))) * d
  have hz (n) : z n ∈ Ioo 0 ∞ :=
    ⟨ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (exp_pos _)).ne' hd.ne',
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hd'.trans_le le_top)⟩
  have he : ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => P), ∀ᶠ n in atTop, z n ≤ Z n (prefixSample n x) := by
    let f := fun n x => w n (prefixSample n x)
    have hm (n) : Measurable (Function.uncurry (f n)) :=
      (measurable_ratio _ _).comp
        (((measurePreserving_prefix P n).measurable.comp measurable_fst).prodMk
        measurable_snd)
    refine ae_eventually_le_evidence hd' hm (fun n : ℕ => ENNReal.ofReal (exp (-(n*(C/2))))) ?_
    filter_upwards [ae_restrict_mem hW] with θ hθ
    exact ae_eventually_ofReal_exp_neg_le_ratio (K := K) (Q := q θ) θ (fun _ => rfl)
      ((hw θ hθ).trans_le le_top) (ENNReal.toReal_lt_of_lt_ofReal (hw θ hθ))
  have ht : ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => P), ∀ᶠ n in atTop, prefixSample n x ∈ (s n)ᶜ := by
    apply ae_eventually_notMem (s := fun n => prefixSample n ⁻¹' s n)
    have hsum := (Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hC)).tsum_ofReal_lt_top.ne
    refine ne_top_of_le_ne_top hsum (tsum_le_tsum fun n => ?_)
    refine ((measurePreserving_prefix P n).measure_preimage (hs n).nullMeasurableSet).trans_le ?_
    simpa only [mul_neg] using ha n
  exact ae_tendsto_bayesFactor (A := sampleLaw Q) (B := fun n => K n ∘ₘ p)
    (measurePreserving_prefix P) (fun n => (measurable_ratio _ _).lintegral_prod_right)
    (fun n => withDensity_lintegral_ratio_le_bind _ _ _) hz he (fun n => (s n)ᶜ)
      (fun n => (hs n).compl) ht
    (tsum_ne_top (half_lt_self hC) hd.ne' hb)

end NonparametricBayes
