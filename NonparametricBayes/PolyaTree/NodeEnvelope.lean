/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.VisitError
public import NonparametricBayes.PolyaTree.SplitConsistency

/-! # Summability of squared empirical split errors, uniformly in sample size
GV (2017), Theorem 7.16, pp. 175–176. The level weights are
the true probabilities of visiting nodes. No lower bound on
these probabilities or regularity of their distribution is needed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes

variable {Ω : Type*} [MeasurableSpace Ω]

theorem ae_level_summable {μ : Measure Ω}
    {p t : List Bool → ℝ} (hp : BinaryFlow p t)
    {e : Ω → List Bool → ℝ} (hm : ∀ l, Measurable (fun x => e x l))
    (hn : ∀ x l, 0 ≤ e x l) {b : ℕ → ℝ} (hb : Summable b)
    (he : ∀ l, (∫⁻ x, ENNReal.ofReal (e x l) ∂μ) ≤ ENNReal.ofReal (b l.length)) :
    ∀ᵐ x ∂μ, Summable (levelCharge univ p (e x)) := by
  let f := fun n x => ENNReal.ofReal (levelCharge univ p (e x) n)
  have hf (n x) : f n x =
      ∑ l ∈ binaryLevel n, ENNReal.ofReal (p l) * ENNReal.ofReal (e x l) := by
    simp only [f,levelCharge,indicator_univ]
    rw [ENNReal.ofReal_sum_of_nonneg (fun l _ => mul_nonneg (hp.2 l).1 (hn x l))]
    exact Finset.sum_congr rfl fun l _ => ENNReal.ofReal_mul (hp.2 l).1
  have hg (l) : Measurable (fun x => ENNReal.ofReal (p l) * ENNReal.ofReal (e x l)) :=
    measurable_const.mul (hm l).ennreal_ofReal
  have hmf (n) : Measurable (f n) := by
    rw [funext (hf n)]
    exact Finset.measurable_sum _ (fun l _ => hg l)
  have hi (n) : (∫⁻ x, f n x ∂μ) ≤ ENNReal.ofReal (b n) := by
    rw [funext (hf n),lintegral_finsetSum _ (fun l _ => hg l)]
    calc
      _ ≤ ∑ l ∈ binaryLevel n, ENNReal.ofReal (p l) * ENNReal.ofReal (b n) := by
        refine Finset.sum_le_sum fun l hl => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        have h := he l
        rw [mem_binaryLevel_iff_length_eq.mp hl] at h
        exact mul_le_mul' le_rfl h
      _ = _ := by
        rw [← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun l _ => (hp.2 l).1),
            hp.sum_binaryLevel_eq_one,
          ENNReal.ofReal_one,one_mul]
  have ht : (∫⁻ x, ∑' n, f n x ∂μ) ≠ ∞ := by
    rw [lintegral_tsum fun n => (hmf n).aemeasurable]
    exact ne_top_of_le_ne_top hb.tsum_ofReal_lt_top.ne (tsum_le_tsum hi)
  filter_upwards [ae_lt_top (Measurable.tsum hmf) ht] with x hx
  have hv (n) : 0 ≤ levelCharge univ p (e x) n := by
    simp only [levelCharge,indicator_univ]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (hp.2 l).1 (hn x l)
  simpa only [f,ENNReal.toReal_ofReal (hv _)] using ENNReal.summable_toReal hx.ne

variable (P : Measure (ℕ → Bool)) [IsProbabilityMeasure P]

def splitNoise (P : Measure (ℕ → Bool)) (l : List Bool) :=
  visitError (binaryCell l) (binaryCell (false::l)) (binaryTransition P l)

def nodeEnvelope (P : Measure (ℕ → Bool)) (a : ℕ → ℝ)
    (x : ℕ → ℕ → Bool) (l : List Bool) :=
  ratioEnvelope (splitNoise P l) ((binaryCell l).indicator 1) (a l.length) x

theorem nodeEnvelope_nonneg {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (x : ℕ → ℕ → Bool) (l) :
    0 ≤ nodeEnvelope P a x l :=
  ratioEnvelope_nonneg (visitError_le (by rw [binaryCell_cons];exact inter_subset_left)
    ((binaryFlow_binaryMass P).2 l).2.1) (ha _) x

theorem nodeEnvelope_summable {a : ℕ → ℝ} (ha : ∀ k, 0 < a k)
    (hs : Summable (fun k => (a k)⁻¹)) :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => P), Summable (levelCharge univ (binaryMass P) (nodeEnvelope P a x)) := by
  refine ae_level_summable (binaryFlow_binaryMass P) (e := nodeEnvelope P a) ?_
    (nodeEnvelope_nonneg P ha) (b := fun k => 2/a k) (by simpa [div_eq_mul_inv] using hs.mul_left 2) ?_
  · intro l
    exact ratioEnvelope_measurable
      ((measurable_const.indicator (measurableSet_binaryCell (false::l))).sub
        (measurable_const.mul (measurable_const.indicator (measurableSet_binaryCell l))))
      (measurable_const.indicator (measurableSet_binaryCell l)) _
  intro l
  obtain ⟨_,ht,h0,_⟩ := (binaryFlow_binaryMass P).2 l
  exact visitError_maximal_le (measurableSet_binaryCell _) (measurableSet_binaryCell (false::l))
    (by rw [binaryCell_cons];exact inter_subset_left) ht h0 (ha _)

end NonparametricBayes
