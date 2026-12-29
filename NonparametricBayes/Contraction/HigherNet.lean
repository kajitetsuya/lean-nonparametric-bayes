/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.HigherStrong
public import NonparametricBayes.Contraction.LocalKLIID

/-! # From external entropy and local tests to strong contraction
GV (2017), (8.2)–(8.6), pp. 196–198. The lower polynomial bound
is imposed at the evidence radius. Centers of the external net
need not be parameters. Tests are constructed only at bad points.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace NonparametricBayes

theorem strongContracts_iid_from_net {Ω Θ X B : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Θ] [MeasurableSpace X]
    [∀ n : ℕ, MeasurableSpace.CountableOrCountablyGenerated Θ (Fin n → X)]
    {P : Measure X} [IsProbabilityMeasure P]
    {π : ℕ → Measure Θ} [∀ n, IsProbabilityMeasure (π n)]
    {K : ∀ n : ℕ, Kernel Θ (Fin n → X)} [∀ n, IsMarkovKernel (K n)]
    {R : ∀ n : ℕ, Kernel (Fin n → X) Θ} [∀ n, IsMarkovKernel (R n)]
    {μ : Measure Ω} {Y : ∀ n : ℕ, Ω → Fin n → X}
    (hy : ∀ n, MeasurePreserving (Y n) μ (sampleLaw P n))
    (hR : ∀ n, IsPosterior (π n) (K n) (R n))
    (q : Θ → Measure X) [∀ θ, IsProbabilityMeasure (q θ)]
    (loss : Θ → ℝ≥0∞) (A S W : ℕ → Set Θ) (ha : ∀ n, MeasurableSet (A n))
    {ε r : ℕ → ℝ} {D C k : ℝ} (hk : 2 ≤ k) (hc : 0 ≤ C)
    (hr : ∀ᶠ n in atTop, 0 < r n ∧ r n ≤ ε n)
    (hA : ∀ᶠ n in atTop, {θ | ENNReal.ofReal D * ENNReal.ofReal (ε n) < loss θ} ⊆ A n)
    (hm : ∀ᶠ n : ℕ in atTop, MeasurableSet (W n) ∧
      ENNReal.ofReal (Real.exp (-(C*(n*(r n)^2)))) ≤ π n (W n))
    (hl : ∀ᶠ n in atTop, ∀ θ ∈ W n, K n θ = sampleLaw (q θ) n ∧
      InLogRegion P (q θ) k (ENNReal.ofReal ((r n)^2)) (ENNReal.ofReal ((r n)^k)))
    (hs : ∀ᶠ n : ℕ in atTop, π n (S n)ᶜ ≤ ENNReal.ofReal (Real.exp (-((C+3)*(n*(r n)^2)))))
    (d : Θ → Θ → ℝ) (e : B → Θ → ℝ)
    {ξ κ : ℝ} (hξ : 0 < ξ) (hD : 2 ≤ D) (hκ : C+3 ≤ κ*D^2)
    (htri : ∀ᶠ n in atTop, ∀ y, ∀ θ ∈ S n, ∀ η ∈ S n, d θ η ≤ e y θ + e y η)
    (hnet : ∀ᶠ n : ℕ in atTop, ∃ F : Finset B, (F.card:ℝ) ≤ Real.exp (n*(ε n)^2) ∧
      StrictNet (S n) e (ξ*ε n) F)
    (htest : ∀ᶠ n : ℕ in atTop, ∀ θ ∈ A n ∩ S n,
      Testable (sampleLaw P n) (K n) {η | η ∈ A n ∩ S n ∧ d θ η < ξ*(D*ε n)}
        (ENNReal.ofReal (Real.exp (-(κ*n*(D*ε n)^2))))
        (ENNReal.ofReal (Real.exp (-(κ*n*(D*ε n)^2)))))
    {α c : ℝ} (hpos : 0 < c) (hexp : 2 < k*(1-2*α))
    (hpoly : ∀ᶠ n : ℕ in atTop, c*(n:ℝ)^(-α) ≤ r n) :
    StrongContracts μ Y R (fun _ => loss) (fun n => ENNReal.ofReal (ε n)) := by
  refine strongContracts_iid_higher hy hR q loss A S W ha hk hc hr hA hm hl hs
    (E := fun n => κ*n*(D*ε n)^2) ?_
    (polynomial_evidence_summable hpos (by linarith) hexp hpoly)
  filter_upwards [hr,htri,hnet,htest] with n hn htri' he ht
  obtain ⟨F,hF,hcov⟩ := he
  constructor
  · linarith [mul_le_mul_of_nonneg_right hκ (show 0 ≤ (n:ℝ)*(ε n)^2 by positivity)]
  have he' : 0 < ε n := hn.1.trans_le hn.2
  have hu : ξ*ε n ≤ ξ*(D*ε n)/2 := by
    linarith [mul_le_mul_of_nonneg_right hD (show 0 ≤ ξ*ε n by positivity)]
  refine hasTestCover_of_external (d := d) (e := e) (r := ξ*(D*ε n)) hF ?_
    (fun y x hx z hz => htri' y x hx.2 z hz.2) ht
  intro x hx
  obtain ⟨y,hy',hyx⟩ := hcov x hx.2
  exact ⟨y,hy',hyx.trans_le hu⟩

end NonparametricBayes
