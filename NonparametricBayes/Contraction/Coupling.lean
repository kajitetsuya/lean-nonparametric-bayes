/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.Strong
public import NonparametricBayes.Testing.IID
public import Mathlib.Probability.Independence.InfinitePi

/-! # Common-space transfer for posterior limits
GV (2017), Definition 8.1, pp. 192–193. -/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes

/-- Any finite list of distinct observations of an i.i.d. sequence has the
i.i.d. product law. There is no condition on overlaps *between* such lists. -/
theorem measurePreserving_sample {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] {n : ℕ} {g : Fin n → ℕ} (hg : Function.Injective g) :
    MeasurePreserving (fun ω : ℕ → X => fun i => ω (g i))
      (Measure.infinitePi fun _ => P) (sampleLaw P n) := by
  let μ := Measure.infinitePi (fun _ : ℕ => P)
  have hi : iIndepFun (fun i : ℕ => fun ω : ℕ → X => ω i) μ := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop), Measure.map_id']
    unfold μ
    congr 1
    funext i
    exact ((measurePreserving_eval_infinitePi (fun _ : ℕ => P) i).map_eq).symm
  refine ⟨by fun_prop, ?_⟩
  have hj := hi.precomp hg
  rw [hj.map_fun_eq_pi_map (fun i => (measurable_pi_apply (g i)).aemeasurable)]
  unfold sampleLaw
  congr 1
  funext i
  exact (measurePreserving_eval_infinitePi _ (g i)).map_eq

/-- The usual prefix coupling on the canonical infinite sequence space. -/
theorem measurePreserving_prefix {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] (n : ℕ) :
    MeasurePreserving (fun ω : ℕ → X => fun i : Fin n => ω i)
      (Measure.infinitePi fun _ => P) (sampleLaw P n) :=
  measurePreserving_sample P Fin.val_injective

/-- Eventual summability criterion. Finitely many uncontrolled rows can be
absorbed since each posterior has mass one. -/
theorem strongContracts_of_eventual {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Θ X : ℕ → Type*} [∀ n, MeasurableSpace (Θ n)] [∀ n, MeasurableSpace (X n)]
    {P : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (P n)]
    {Y : ∀ n, Ω → X n} {R : ∀ n, Kernel (X n) (Θ n)} [∀ n, IsMarkovKernel (R n)]
    {loss : ∀ n, Θ n → ℝ≥0∞} {rate : ℕ → ℝ≥0∞}
    (hy : ∀ n, MeasurePreserving (Y n) μ (P n))
    (hr : ∀ᶠ n in atTop, rate n ∈ Ioo 0 ∞)
    {C : ℝ} (A : ∀ n, Set (Θ n)) (ha : ∀ n, MeasurableSet (A n))
    (hsub : ∀ᶠ n in atTop, {θ | ENNReal.ofReal C * rate n < loss n θ} ⊆ A n)
    {u : ℕ → ℝ} (hu : Summable u) (hu₀ : ∀ᶠ n in atTop, 0 ≤ u n)
    (hbound : ∀ᶠ n in atTop, (∫⁻ x, R n x (A n) ∂P n) ≤ ENNReal.ofReal (u n)) :
    StrongContracts μ Y R loss rate := by
  let v := fun n => ∫⁻ x, R n x (A n) ∂P n
  have hf (n) : v n ≠ ∞ := by
    have h : v n ≤ ∫⁻ _x, (1 : ℝ≥0∞) ∂P n := lintegral_mono fun x => prob_le_one
    exact ne_top_of_le_ne_top (by simp) h
  have hs : Summable (fun n => (v n).toReal) := by
    apply hu.of_norm_bounded_eventually_nat
    filter_upwards [hu₀, hbound] with n hn hb
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans (ENNReal.toReal_ofReal hn).le
  refine strongContracts_of_summable_bound hy hr A ha hsub hs.tsum_ofReal_lt_top.ne ?_
  intro n
  exact (ENNReal.ofReal_toReal (hf n)).ge

end NonparametricBayes
