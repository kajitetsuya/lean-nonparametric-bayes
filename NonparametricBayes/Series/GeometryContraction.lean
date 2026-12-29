/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.LocalGeometry

/-! # Local contraction on a growing parameter space
GV (2017), Theorem 9.1, pp. 234–235. One scale for prior
growth controls both tests and the witness mass ratio. No
second log moment is required.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes

theorem contracts_local_geometry {ι : Type*} {l : Filter ι}
    {E X : ι → Type*} [∀ i, PseudoMetricSpace (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, OpensMeasurableSpace (E i)]
    [∀ i, MeasurableSpace (X i)] {n : ι → ℕ}
    [∀ i, MeasurableSpace.CountableOrCountablyGenerated (E i) (Fin (n i) → X i)]
    {P M : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)] [∀ i, SigmaFinite (M i)]
    {π : ∀ i, Measure (E i)} [∀ i, IsProbabilityMeasure (π i)]
    {K : ∀ i, Kernel (E i) (Fin (n i) → X i)} [∀ i, IsMarkovKernel (K i)]
    {R : ∀ i, Kernel (Fin (n i) → X i) (E i)} [∀ i, IsMarkovKernel (R i)]
    (hR : ∀ i, IsPosterior (π i) (K i) (R i))
    (q : ∀ i, E i → Measure (X i)) [∀ i θ, IsProbabilityMeasure (q i θ)]
    (loss : ∀ i, E i → ℝ) (hd : ∀ i, Measurable (loss i))
    (S : ∀ i, Set (E i)) (hS : ∀ i, MeasurableSet (S i))
    {A b : ℝ} (ha : 0 < A) (hb : 0 < b) {r : ι → ℝ}
    (hr : ∀ᶠ i in l, 0 < r i) (hv : ∀ᶠ i in l, b ≤ A*(n i*r i^2))
    (hp : ∀ i, P i ≪ M i)
    (h : ∀ᶠ i in l, π i (S i)ᶜ = 0 ∧
      (∀ θ ∈ S i, K i θ = sampleLaw (q i θ) (n i)) ∧
      (∀ θ ∈ S i, q i θ ≪ M i) ∧
      LocalGeometry (P i) (q i) (π i) (S i) (loss i) (r i) (A*(n i*r i^2)) (A*r i^2)) :
    Contracts l (fun i => sampleLaw (P i) (n i)) R (fun i θ => ENNReal.ofReal (loss i θ))
      (fun i => ENNReal.ofReal (r i)) := by
  let c := 1/(72*A)
  have hc : 0 < c := by unfold c;positivity
  obtain ⟨J,hJ⟩ := exists_nat_gt (max 1 (2/(3*c)))
  have hJ' : 1 ≤ J := by exact_mod_cast (le_max_left _ _).trans hJ.le
  have ht := (h.and hr).mono fun i hi =>
    hi.1.2.2.2.exists_iid_geometry (hS i) hi.1.1 hi.2 (le_of_eq (by ring))
      hi.1.2.1 (hp i) hi.1.2.2.1
  have hoff : Rejects l (fun i => sampleLaw (P i) (n i)) R (fun i => (S i)ᶜ) := by
    refine rejects_prior_null hR ?_
    filter_upwards [h,ht] with i hi hh
    obtain ⟨W,_,hw,hk,_⟩ := hh
    exact ⟨(hS i).compl,hi.1,(lt_of_lt_of_le hw (measure_mono
      (fun θ hθ => Hellinger.absolutelyContinuous_finiteKL (hk θ hθ).1))).ne'⟩
  refine contracts_of_kl_bands hR loss hd S hS hoff hc hb hr hv J ?_
  filter_upwards [ht,hv] with i hi hvi
  obtain ⟨W,hW,hw,hk,hcvr,hm⟩ := hi
  refine ⟨W,hW,hw,hk,?_,?_⟩
  · intro j hj
    rw [show 6*c*(A*(n i*r i^2))*(j:ℝ)^2 = n i*(j*r i)^2/12 by
      unfold c;field_simp;ring]
    exact hcvr j (hJ'.trans hj)
  intro j hj
  refine (hm j (hJ'.trans hj)).trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.mpr ?_)))
  have hj' : 2/(3*c) ≤ (j:ℝ) :=
    ((le_max_right _ _).trans hJ.le).trans (Nat.cast_le.mpr hj)
  have hu := (div_le_iff₀ (by positivity : 0 < 3*c)).mp hj'
  have hx := mul_le_mul_of_nonneg_right hu
    (mul_nonneg (hb.le.trans hvi) (Nat.cast_nonneg j))
  linarith

end NonparametricBayes
