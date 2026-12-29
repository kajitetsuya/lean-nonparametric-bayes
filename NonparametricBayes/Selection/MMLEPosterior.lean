/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.MMLELocalization
public import NonparametricBayes.Selection.SwitchFailure

/-! # Empirical Bayes selection at compatible radii
Rousseau and Szabó, arXiv:1504.04814v3, Corollary 2.1, PDF
p. 10. Use movement control through the actual source testing
cutoff. A direct bound on the transported norm suffices.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes

section
variable {X Θ Λ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]

def RetainedGrid (P : Measure X) (prior : Λ → Measure Θ) (w : X → Θ → ℝ≥0∞)
    (D : Set Λ) (d : Θ → ℝ) (c W H t v : ℝ) :=
  ∃ (k : ℕ) (a : Fin k → Λ) (S : Fin k → Set Θ) (g : Fin k → X → Θ → ℝ≥0∞)
      (e : Θ → Θ → ℝ) (ζ m : ℝ) (r : Fin k → ℝ),
    log k ≤ H ∧ 0 ≤ ζ ∧ 0 ≤ m ∧
    (∀ i, Measurable (Function.uncurry (g i))) ∧ (∀ i, MeasurableSet (S i)) ∧
    (∀ i, (∫⁻ θ in (S i)ᶜ, envelopeLaw P (g i) θ univ ∂prior (a i)) ≤ layerDecay t) ∧
    (∀ i, 0 < r i ∧ c*W ≤ m*(r i)^2) ∧
    (∀ i, TransportBands P (envelopeLaw P (g i)) (S i) d e ζ m (r i)) ∧
    ∀ b ∈ D, ∃ (i : Fin k) (ψ : Θ → Θ), Measurable ψ ∧
      prior b = (prior (a i)).map ψ ∧ (∀ x θ, w x (ψ θ) ≤ g i x θ) ∧
      ∀ θ ∈ S i, d θ ≤ r i → d (ψ θ) < v

theorem RetainedGrid.evidenceMesh_restrictedMarginal {P : Measure X} [IsProbabilityMeasure P]
    {prior : Λ → Measure Θ} [∀ i, IsProbabilityMeasure (prior i)]
    {w : X → Θ → ℝ≥0∞} {d : Θ → ℝ} {D : Set Λ} {c W H t v : ℝ}
    (h : RetainedGrid P prior w D d c W H t v)
    (hw : Measurable (Function.uncurry w)) (hd : Measurable d)
    (ht : 1 ≤ t) (hh : H ≤ t/4) (hc : 2*t ≤ c*W) :
    EvidenceMesh P (restrictedMarginal prior w {θ | v ≤ d θ}) D t := by
  obtain ⟨k,a,S,g,e,ζ,m,r,hk,hζ,hm,hg,hs,h₁,hr,htest,hmap⟩ := h
  have hcard : (k:ℝ) ≤ exp (t/4) := by
    rcases Nat.eq_zero_or_pos k with h₀|h₀
    · subst k;rw [Nat.cast_zero];exact (exp_pos _).le
    exact entropy_le_quarter h₀ (hk.trans hh)
  exact good_evidence_mesh hw hζ hm hd ht hcard a hg hs
    (fun i => ⟨(hr i).1,hc.trans (hr i).2⟩) htest h₁ hmap

end

/-- The retained sieves may depend on the requested leakage
exponent L. The data-dependent update uses a common likelihood
version and a fallback supported off the tail when normalization fails. -/
theorem tendsto_mmle_corrected_tail
    {X Θ Λ : ℕ → Type*} [∀ n, MeasurableSpace (X n)] [∀ n, MeasurableSpace (Θ n)]
    {P : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (P n)]
    {K : ∀ n, Kernel (Θ n) (X n)} [∀ n, IsMarkovKernel (K n)]
    {prior : ∀ n, Λ n → Measure (Θ n)} [∀ n a, IsProbabilityMeasure (prior n a)]
    {w : ∀ n, X n → Θ n → ℝ≥0∞} {D : ∀ n, Set (Λ n)} {best : ∀ n, X n → Λ n}
    {d : ∀ n, Θ n → ℝ} {I M H v : ℕ → ℝ} {c C B : ℝ}
    (hsel : IsMarginalMaximizer prior w best)
    (hw : ∀ᶠ n in atTop, Measurable (Function.uncurry (w n)))
    (hd : ∀ᶠ n in atTop, Measurable (d n))
    (hI : Tendsto I atTop atTop) (hm : Tendsto M atTop atTop) (hc : 0 < c)
    (hH : ∀ᶠ n in atTop, H n ≤ B*I n)
    (hl : Tendsto (fun n => P n {x | best n x ∉ D n}) atTop (𝓝 0))
    (ha : ∀ᶠ n in atTop, ∃ a, AnchorBudget (P n) (K n) (prior n a) (w n) (C*I n))
    (hg : ∀ L : ℝ, 0 < L → ∀ᶠ n in atTop, RetainedGrid (P n) (prior n) (w n)
      (D n) (d n) c ((M n)^2*I n) (H n) (L*I n) (v n))
    (F : ∀ n, X n → Measure (Θ n)) [∀ n x, IsProbabilityMeasure (F n x)]
    (hf : ∀ᶠ n in atTop, ∀ x, F n x {θ | v n ≤ d n θ} = 0) :
    Tendsto (fun n => ∫⁻ x, weightedUpdate (prior n (best n x)) (w n x) (F n x)
      {θ | v n ≤ d n θ} ∂P n) atTop (𝓝 0) := by
  obtain ⟨L,hL,ht,hp⟩ := exists_mmle_good_scale hc zero_lt_one hI hm C B hH
  refine tendsto_mmle_posterior (K := K) (B := fun n => {θ | v n ≤ d n θ})
    hsel ht hw ?_ hl (hd.mono fun _ h => measurableSet_le measurable_const h) ?_ F hf
  · filter_upwards [ha,hp] with n hn h
    obtain ⟨a,hs⟩ := hn
    exact ⟨a,_,h.2.2.1,hs⟩
  filter_upwards [hg L hL,hp,hw,hd] with n hn h hw' hd'
  exact hn.evidenceMesh_restrictedMarginal hw' hd' h.1 h.2.1 (by linarith [h.2.2.2])

end NonparametricBayes
