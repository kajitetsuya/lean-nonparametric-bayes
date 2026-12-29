/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.Rates
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Strong posterior contraction on a common observation space

GV (2017), Definition 8.1, pp. 192–193 and Theorem 8.9, pp. 197–198.
The probability space couples the samples. Summability here must concern the
actual evidence radius, even if the testing radius is much larger.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Θ X : ℕ → Type*} [∀ n, MeasurableSpace (Θ n)] [∀ n, MeasurableSpace (X n)]

/-- Pathwise contraction on a single event for all sequences of diverging multipliers.
No assumption of independence between rows of the experiment. -/
def StrongContracts (μ : Measure Ω) (Y : ∀ n, Ω → X n)
    (R : ∀ n, Kernel (X n) (Θ n)) (loss : ∀ n, Θ n → ℝ≥0∞) (rate : ℕ → ℝ≥0∞) : Prop :=
  ∀ᵐ ω ∂μ, ∀ M : ℕ → ℝ, Tendsto M atTop atTop →
    Tendsto (fun n => R n (Y n ω) {θ | ENNReal.ofReal (M n) * rate n ≤ loss n θ})
      atTop (𝓝 0)

variable {P : ∀ n, Measure (X n)} {Y : ∀ n, Ω → X n}
    {R : ∀ n, Kernel (X n) (Θ n)}
    {loss : ∀ n, Θ n → ℝ≥0∞} {rate : ℕ → ℝ≥0∞}

/-- A fixed-multiple summable envelope gives one exceptional null set, even
for nonmeasurable losses. The samples can be dependent across n. -/
theorem strongContracts_of_summable_bound
    (hy : ∀ n, MeasurePreserving (Y n) μ (P n))
    (hr : ∀ᶠ n in atTop, rate n ∈ Ioo 0 ∞)
    {C : ℝ} (A : ∀ n, Set (Θ n)) (ha : ∀ n, MeasurableSet (A n))
    (hsub : ∀ᶠ n in atTop, {θ | ENNReal.ofReal C * rate n < loss n θ} ⊆ A n)
    {u : ℕ → ℝ≥0∞} (hu : (∑' n, u n) ≠ ∞)
    (hbound : ∀ n, (∫⁻ x, R n x (A n) ∂P n) ≤ u n) :
    StrongContracts μ Y R loss rate := by
  let f := fun n ω => R n (Y n ω) (A n)
  have hf (n) : Measurable (f n) := ((R n).measurable_coe (ha n)).comp (hy n).measurable
  have hsum : (∑' n, ∫⁻ ω, f n ω ∂μ) ≠ ∞ := by
    refine ne_top_of_le_ne_top hu (tsum_le_tsum fun n => ?_)
    exact ((hy n).lintegral_comp ((R n).measurable_coe (ha n))).le.trans (hbound n)
  filter_upwards [ae_tendsto_rejects_of_summable (fun n => (hf n).aemeasurable) hsum] with ω hω
  intro M hM
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hω
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [hr, hsub, hM.eventually (eventually_gt_atTop (max C 0))] with n hn hs hmn
  have hlt := (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (le_max_right C 0) hmn)).mpr
    (lt_of_le_of_lt (le_max_left C 0) hmn)
  exact measure_mono fun θ hθ =>
    hs (lt_of_lt_of_le (ENNReal.mul_lt_mul_left hn.1.ne' hn.2.ne hlt) hθ)

/-- Strong contraction implies convergence in sampling probability for measurable
loss sections. Transfer each row from the common coupling separately. -/
theorem StrongContracts.contracts [IsFiniteMeasure μ] [∀ n, IsMarkovKernel (R n)]
    (h : StrongContracts μ Y R loss rate)
    (hy : ∀ n, MeasurePreserving (Y n) μ (P n)) (hl : ∀ n, Measurable (loss n)) :
    Contracts atTop P R loss rate := by
  intro M hM
  let A := fun n => {θ | ENNReal.ofReal (M n) * rate n ≤ loss n θ}
  have ha (n) : MeasurableSet (A n) := measurableSet_le measurable_const (hl n)
  let f := fun n ω => R n (Y n ω) (A n)
  have hf (n) : Measurable (f n) := ((R n).measurable_coe (ha n)).comp (hy n).measurable
  have ht := tendsto_lintegral_of_dominated_convergence (μ := μ) (F := f) (f := fun _ => 0)
    (fun _ => 1) hf (fun _ => .of_forall fun _ => prob_le_one)
    (by simp) (h.mono fun _ hω => hω M hM)
  rw [lintegral_zero] at ht
  refine rejects_of_mean ha (ht.congr' ?_)
  exact .of_forall fun n => (hy n).lintegral_comp ((R n).measurable_coe (ha n))

end NonparametricBayes
