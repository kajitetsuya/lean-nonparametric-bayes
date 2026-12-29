/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.HellingerTests

/-!
# I.i.d. testing with two radii

GV (2017), Definition 8.1 and Theorem 8.9, pp. 192–198. The two squared radii
are separate throughout. Only the prior scale controls the evidence failure.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

variable {Θ X : Type*} [MeasurableSpace X]

/-- I.i.d. experiment with the empty product included. -/
noncomputable abbrev sampleLaw (P : Measure X) (n : ℕ) :=
  Measure.pi (fun _ : Fin n => P)

/-- A cover with a bound on the diameter of each cell inside the sieve.
Centers of a metric net, when used, may lie outside the model. -/
def HasCells (S : Set Θ) (d : Θ → Θ → ℝ) (diam entropy : ℝ) : Prop :=
  ∃ (N : ℕ) (U : Fin N → Set Θ), (N : ℝ) ≤ Real.exp entropy ∧
    (∀ θ ∈ S, ∃ j, θ ∈ U j) ∧ ∀ j, ∀ θ ∈ S ∩ U j, ∀ η ∈ S ∩ U j, d θ η ≤ diam

/-- The external net costs a factor two in diameter. GV C.1, p. 528. -/
theorem hasCells_of_net {Y : Type*} {S : Set Θ} {d : Θ → Θ → ℝ}
    (e : Θ → Y → ℝ) {N : ℕ} (center : Fin N → Y) {r H : ℝ}
    (hN : (N:ℝ) ≤ Real.exp H)
    (hc : ∀ θ ∈ S, ∃ j, e θ (center j) ≤ r)
    (htri : ∀ θ ∈ S, ∀ η ∈ S, ∀ j, d θ η ≤ e θ (center j) + e η (center j)) :
    HasCells S d (r+r) H := by
  exact ⟨N, fun j => {θ | e θ (center j) ≤ r}, hN, hc, fun j θ hθ η hη =>
    (htri θ hθ.1 η hη.1 j).trans (add_le_add hθ.2 hη.2)⟩

/-- Recenter in the tested part of each cell. In particular no test has to
be available at the center of a ball intersecting the null. GV (8.2), p. 196. -/
theorem HasCells.hasTestCover_min {S A : Set Θ} {d : Θ → Θ → ℝ} {r H E : ℝ}
    {P : Measure X} {Q : Θ → Measure X} (hc : HasCells S d r H)
    (ht : ∀ θ ∈ A ∩ S, Testable P Q {η | η ∈ A ∩ S ∧ d θ η ≤ r}
      (ENNReal.ofReal (Real.exp (-E))) (ENNReal.ofReal (Real.exp (-E)))) :
    HasTestCover P Q (A ∩ S) H E := by
  obtain ⟨N,U,hN,hcov,hdiam⟩ := hc
  refine ⟨N, U, hN, fun θ hθ => hcov θ hθ.2, fun j => ?_⟩
  by_cases h : ((A ∩ S) ∩ U j).Nonempty
  · obtain ⟨θ, hθ⟩ := h
    obtain ⟨φ, hm, hb, hsize, hmiss⟩ := ht θ hθ.1
    exact ⟨φ, hm, hb, hsize, fun η hη => hmiss η
      ⟨hη.1, hdiam j θ ⟨hθ.1.2,hθ.2⟩ η ⟨hη.1.2,hη.2⟩⟩⟩
  exact ⟨fun _ => 0, measurable_const, fun _ => bot_le, by simp,
    fun θ hθ => (h ⟨θ,hθ⟩).elim⟩

/-- The evidence input to the i.i.d. rate theorem only uses a single-coordinate
KL neighborhood. GV (8.3), (8.19), Lemma B.8(v)–(vi). -/
theorem exists_iid_information {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {w : ℝ} (hw : 0 ≤ w) (n : ℕ)
    (h : InKLRegion P Q (ENNReal.ofReal w) (ENNReal.ofReal w)) :
    ∃ hf : FiniteKL (sampleLaw P n) (sampleLaw Q n),
      (kl (sampleLaw P n) (sampleLaw Q n)).toReal ≤ n*w ∧
      centeredLogMoment (sampleLaw P n) (sampleLaw Q n) 2 hf ≤ ENNReal.ofReal (n*w) := by
  have he : ∑ _i : Fin n, ENNReal.ofReal w ≤ ENNReal.ofReal (n*w) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
  exact exists_product_information (P := fun _ : Fin n => P) (Q := fun _ => Q)
    (mul_nonneg (Nat.cast_nonneg n) hw) he he (fun _ => h)

variable [MeasurableSpace Θ]

/-- Finite version of the probability part of GV 8.9, with prior squared radius
w and testing squared radius s. Exponent E is supplied by local tests.
The prior outside the sieve need only meet the displayed C+3 bound. -/
theorem IsPosterior.risk_iid_le {n : ℕ}
    [MeasurableSpace.CountableOrCountablyGenerated Θ (Fin n → X)]
    {P : Measure X} [IsProbabilityMeasure P] {π : Measure Θ} [IsProbabilityMeasure π]
    {K : Kernel Θ (Fin n → X)} [IsMarkovKernel K] {R : Kernel (Fin n → X) Θ}
    [IsMarkovKernel R] (hr : IsPosterior π K R) (q : Θ → Measure X)
    [∀ θ, IsProbabilityMeasure (q θ)] {A S W : Set Θ}
    (ha : MeasurableSet A) (hw : MeasurableSet W)
    (hk : ∀ θ ∈ W, K θ = sampleLaw (q θ) n)
    {w s C E : ℝ} (hp : 0 ≤ w) (ht : 0 < n*w) (hle : w ≤ s) (hc : 0 ≤ C)
    (hm : ENNReal.ofReal (Real.exp (-(C * (n*w)))) ≤ π W)
    (hkl : ∀ θ ∈ W, InKLRegion P (q θ) (ENNReal.ofReal w) (ENNReal.ofReal w))
    (hs : π Sᶜ ≤ ENNReal.ofReal (Real.exp (-((C+3)*(n*w)))))
    (he : (C+3)*(n*s) ≤ E)
    (htest : HasTestCover (sampleLaw P n) K (A ∩ S) (n*s) E) :
    (∫⁻ x, R x A ∂sampleLaw P n) ≤ ENNReal.ofReal (Real.exp (-(n*w))) +
      ENNReal.ofReal (2/(n*w)) + ENNReal.ofReal (4 * Real.exp (-(n*w))) := by
  have hws := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg n)
  have h1 : (n:ℝ)*s + n*w ≤ E := by
    nlinarith [mul_nonneg hc (ht.le.trans hws)]
  have h2 : C*(n*w) + n*w + n*w + n*w ≤ E := by
    nlinarith [mul_le_mul_of_nonneg_left hws hc]
  rw [show (C+3)*((n:ℝ)*w) = C*(n*w)+n*w+n*w+n*w by ring] at hs
  refine hr.risk_le_of_budgets ha hw ht hm ?_ hs (htest.testable h1 h2)
  intro θ hθ
  have hi := exists_iid_information hp n (hkl θ hθ)
  unfold centeredLogMoment at hi ⊢
  rw [hk θ hθ]
  exact hi

end NonparametricBayes
