/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.ConvexBall
public import NonparametricBayes.Consistency.SieveConsistency

/-! # Strong consistency for convex-ball distances
GV (2017), Theorem 6.23, p. 142. Tests use only the
within-cell distance bound and the separated centers. The
cover and the sieve may vary with the required accuracy.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes
open Hellinger

variable {Θ X : Type*} [MeasurableSpace X]

/-- The set `S` is covered by at most `exp H` sets, and any two points of `S` in the same set are
at `d`-distance less than `2 * r`. -/
def HasOpenCells (S : Set Θ) (d : Θ → Θ → ℝ) (r H : ℝ) :=
  ∃ (N : ℕ) (U : Fin N → Set Θ), (N:ℝ) ≤ Real.exp H ∧
    (∀ θ ∈ S, ∃ j, θ ∈ U j) ∧ ∀ j, ∀ θ ∈ S ∩ U j, ∀ η ∈ S ∩ U j, d η θ < 2*r

theorem hasOpenCells_of_cover {Y : Type*} {S : Set Θ} {d : Θ → Θ → ℝ}
    (e : Θ → Y → ℝ) {N : ℕ} (center : Fin N → Y) {r H : ℝ}
    (hN : (N:ℝ) ≤ Real.exp H)
    (hc : ∀ θ ∈ S, ∃ j, e θ (center j) < r)
    (htri : ∀ θ ∈ S, ∀ η ∈ S, ∀ j, d η θ ≤ e η (center j) + e θ (center j)) :
    HasOpenCells S d r H := by
  refine ⟨N,fun j => {θ | e θ (center j) < r},hN,hc,?_⟩
  intro j θ hθ η hη
  rw [two_mul]
  exact (htri θ hθ.1 η hη.1 j).trans_lt (add_lt_add hη.2 hθ.2)

variable {P μ : Measure X} [IsProbabilityMeasure P] [SigmaFinite μ]
  {F : Set (Measure X)} (hp : P ≪ μ)
  (hf : ∀ R ∈ F, IsProbabilityMeasure R) (hq : ∀ R ∈ F, R ≪ μ)
  (q : Θ → Measure X) (hmem : ∀ θ, q θ ∈ F)
  (d : Measure X → Measure X → ℝ)
  (htri : ∀ θ, ∀ R ∈ F, d P (q θ) ≤ d P R + d R (q θ))
  (hdom : ∀ R ∈ F, d P R ≤ Real.sqrt (hellingerSq P R).toReal)
  (hconv : ∀ θ, ∀ r > 0, Convex ℝ≥0 {R ∈ F | d R (q θ) < r})

include hp hf hq hmem htri hdom hconv

theorem testable_convex_entropy_test {n : ℕ} {K : Θ → Measure (Fin n → X)}
    (hk : ∀ θ, K θ = sampleLaw (q θ) n) {s : ℝ} (hs : 0 < s)
    {S : Set Θ} (h : HasOpenCells S (fun θ η => d (q θ) (q η)) s (n*s^2)) :
    Testable (sampleLaw P n) K ({θ | 4*s ≤ d P (q θ)} ∩ S)
      (ENNReal.ofReal (Real.exp (-(n*s^2)))) (ENNReal.ofReal (Real.exp (-(n*s^2)))) := by
  let A := {θ | 4*s ≤ d P (q θ)} ∩ S
  have ht : HasTestCover (sampleLaw P n) K A (n*s^2) (2*(n*s^2)) := by
    obtain ⟨N,U,hN,hc,hdiam⟩ := h
    refine ⟨N,U,hN,fun θ hθ => hc θ hθ.2,?_⟩
    intro j
    by_cases hn : (A ∩ U j).Nonempty
    · obtain ⟨θ,hθ⟩ := hn
      have hb := testable_convex_ball_test n hp hf hq d (q θ) (ε := 4*s) (c := 1)
        (by positivity) zero_lt_one hθ.1.1 (htri θ) hdom (hconv θ _ (by positivity))
      rw [show -(n*(4*s)^2)/8 = -(2*(n*s^2)) by ring,inv_one,one_mul] at hb
      obtain ⟨φ,hm,hu,hsize,hmiss⟩ := hb
      refine ⟨φ,hm,hu,hsize,?_⟩
      intro η hη
      rw [hk η]
      apply hmiss (q η)
      refine ⟨hmem η,?_⟩
      rw [show 4*s/2 = 2*s by ring]
      exact hdiam j θ ⟨hθ.1.2,hθ.2⟩ η ⟨hη.1.2,hη.2⟩
    exact ⟨fun _ => 0,measurable_const,fun _ => bot_le, by simp,fun θ hθ => (hn ⟨θ,hθ⟩).elim⟩
  exact ht.testable (by linarith) (by linarith [show 0 ≤ n*s^2 by positivity])

variable [MeasurableSpace Θ] [∀ n : ℕ, MeasurableSpace.CountableOrCountablyGenerated Θ (Fin n → X)]
    [∀ θ, IsProbabilityMeasure (q θ)]
    {π : Measure Θ} [IsProbabilityMeasure π]
    {K : ∀ n : ℕ, Kernel Θ (Fin n → X)} [∀ n, IsMarkovKernel (K n)]
    {R : ∀ n : ℕ, Kernel (Fin n → X) Θ} [∀ n, IsMarkovKernel (R n)]

theorem ae_tendsto_posterior_of_convexEntropy (hR : ∀ n, IsPosterior π (K n) (R n))
    (hk : ∀ n θ, K n θ = sampleLaw (q θ) n) (hs : HasKLSupport P q π)
    (hd : Measurable fun θ => d P (q θ))
    (h : ∀ s > 0, ∃ (C : ℝ) (S : ℕ → Set Θ), 0 < C ∧ (∀ n, MeasurableSet (S n)) ∧
      ∀ᶠ n in atTop, HasOpenCells (S n) (fun θ η => d (q θ) (q η)) s (n*s^2) ∧
        π ((S n)ᶜ) ≤ ENNReal.ofReal (Real.exp (-(n*C)))) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P), ∀ ε > 0,
      Tendsto (fun n => R n (prefixSample n ω) {θ | ε ≤ d P (q θ)}) atTop (𝓝 0) := by
  have step (ε : ℝ) (he : 0 < ε) :
      ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P),
        Tendsto (fun n => R n (prefixSample n ω) {θ | ε ≤ d P (q θ)}) atTop (𝓝 0) := by
    let s := ε/4
    have hs' : 0 < s := by unfold s;positivity
    obtain ⟨C,S,hC,hS,hc⟩ := h s hs'
    refine ae_tendsto_rejects_sieve hR q hk hs (fun _ => {θ | ε ≤ d P (q θ)}) S
      (fun _ => measurableSet_le measurable_const hd) hS (sq_pos_of_pos hs') hC ?_ (hc.mono fun _ hn => hn.2)
    filter_upwards [hc] with n hn
    have hu := testable_convex_entropy_test hp hf hq q hmem d htri hdom hconv (hk n) hs' hn.1
    rwa [show 4*s = ε by unfold s;ring] at hu
  have hu := ae_all_iff.mpr (fun i : ℕ => step (1/((i:ℝ)+1)) (by positivity))
  filter_upwards [hu] with ω hω
  intro ε he
  obtain ⟨i,hi⟩ := exists_nat_one_div_lt he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hω i)
    (fun _ => bot_le) ?_
  exact fun n => measure_mono fun θ hθ => hi.le.trans hθ

end NonparametricBayes
