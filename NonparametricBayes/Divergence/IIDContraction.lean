/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.IIDTests
public import NonparametricBayes.Divergence.AtomicGeometry

/-! # Global i.i.d. contraction from geometric hypotheses

GV (2017), Theorem 8.9, p. 197, probability part. We use squared Hellinger
diameters, a one-coordinate prior witness, and the reciprocal tests. -/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

/-- A witness in a fixed log-tail regime. In particular, if the log tail is zero
only the larger of two explicit constants has to be paid. Kaji (2026), Thm 2. -/
theorem inKLRegion_of_zero_tail {X : Type*} [MeasurableSpace X] {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {c r w : ℝ}
    (hc : 1 < c) (hh : (hellingerSq P Q).toReal ≤ r)
    (ht : tailLogMoment P Q c 2 = 0)
    (hk : klUpperCoeff c * r < w) (hv : variationUpperCoeff c 2 * r < w) :
    InKLRegion P Q (ENNReal.ofReal w) (ENNReal.ofReal w) := by
  have he : hellingerSq P Q ≤ ENNReal.ofReal r := by
    have hfin : hellingerSq P Q ≠ ∞ :=
      ne_top_of_le_ne_top (by norm_num) (hellingerSq_le_two _ _)
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hh
  have hw := lt_of_le_of_lt
    (mul_nonneg (klUpperCoeff_pos c).le (ENNReal.toReal_nonneg.trans hh)) hk
  apply inKLRegion_of_tail hc he ht.le
  · rw [mul_zero, add_zero, ← ENNReal.ofReal_mul (klUpperCoeff_pos c).le]
    exact (ENNReal.ofReal_lt_ofReal_iff hw).mpr hk
  · rw [add_zero, ← ENNReal.ofReal_mul (variationUpperCoeff_pos hc (by norm_num)).le]
    exact (ENNReal.ofReal_lt_ofReal_iff hw).mpr hv

/-- Probability contraction for arbitrary dominated i.i.d. families, triangular
priors, and a measurable bad-set envelope. Neither a testing premise nor product
moment assumptions are needed. A diameter bound ε² corresponds to Hellinger
diameter ε. For Hellinger loss choose D² ≥ 6(C+4). The evidence uses only n*w,
where w is the possibly smaller squared prior radius. -/
theorem contracts_iid_of_geometry {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [∀ n : ℕ, MeasurableSpace.CountableOrCountablyGenerated Θ (Fin n → X)]
    {P M : Measure X} [IsProbabilityMeasure P] [SigmaFinite M]
    {π : ℕ → Measure Θ} [∀ n, IsProbabilityMeasure (π n)]
    {K : ∀ n : ℕ, Kernel Θ (Fin n → X)} [∀ n, IsMarkovKernel (K n)]
    {R : ∀ n : ℕ, Kernel (Fin n → X) Θ} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior (π n) (K n) (R n))
    (q : Θ → Measure X) [∀ θ, IsProbabilityMeasure (q θ)]
    (hK : ∀ n θ, K n θ = sampleLaw (q θ) n)
    (hp : P ≪ M) (hq : ∀ θ, q θ ≪ M)
    (loss : Θ → ℝ≥0∞) (A S W : ℕ → Set Θ) (ha : ∀ n, MeasurableSet (A n))
    {ε w : ℕ → ℝ} {C D : ℝ} (hc : 0 ≤ C)
    (hr : ∀ᶠ n in atTop, 0 < ε n ∧ 0 ≤ w n ∧ w n ≤ ε n ^ 2)
    (ht : Tendsto (fun n : ℕ => (n:ℝ) * w n) atTop atTop)
    (hA : ∀ᶠ n in atTop, {θ | ENNReal.ofReal D * ENNReal.ofReal (ε n) < loss θ} ⊆ A n)
    (hm : ∀ᶠ n in atTop, MeasurableSet (W n) ∧
      ENNReal.ofReal (Real.exp (-(C*(n*w n)))) ≤ π n (W n))
    {c : ℝ} (hcut : 1 < c) (r a : ℕ → ℝ≥0∞)
    (hlocal : ∀ᶠ n in atTop, ∀ θ ∈ W n,
      hellingerSq P (q θ) ≤ r n ∧ tailLogMoment P (q θ) c 2 ≤ a n)
    (hu : ∀ᶠ n in atTop, ENNReal.ofReal (klUpperCoeff c) * r n +
      ENNReal.ofReal (Real.log c)⁻¹ * a n < ENNReal.ofReal (w n))
    (hv : ∀ᶠ n in atTop, ENNReal.ofReal (variationUpperCoeff c 2) * r n + a n <
      ENNReal.ofReal (w n))
    (hs : ∀ᶠ n in atTop, π n ((S n)ᶜ) ≤ ENNReal.ofReal (Real.exp (-((C+3)*(n*w n)))))
    (hcov : ∀ᶠ n in atTop, HasCells (S n)
      (fun θ η => (hellingerSq (q θ) (q η)).toReal) (ε n ^ 2) (n * ε n ^ 2))
    (hd : ∀ᶠ n in atTop, ∀ θ ∈ A n ∩ S n,
      6 * (C+3+1) * ε n ^ 2 ≤ (hellingerSq P (q θ)).toReal) :
    Contracts atTop (fun n => sampleLaw P n) R (fun _ => loss)
      (fun n => ENNReal.ofReal (ε n)) := by
  refine contracts_iid hR q hK hp hq loss A S W ha hc hr ht hA hm ?_ hs hcov hd
  filter_upwards [hlocal, hu, hv] with n hl h₁ h₂
  exact fun θ hθ => inKLRegion_of_tail hcut (hl θ hθ).1 (hl θ hθ).2 h₁ h₂

end NonparametricBayes
