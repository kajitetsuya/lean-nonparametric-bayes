/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.CommonPenalty

/-! # Control both centerings on a single event
GV (2017), Theorem 12.2, pp. 364–365, Measurability of each coordinate and a common envelope on the good set suffice.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.OuterTest

open BridgeLimit
attribute [local instance] isProbabilityMeasure_exponentials
variable {X I : Type*} [MeasurableSpace X] {α : Measure X} [IsFiniteMeasure α]
    {D Q : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D] [IsProbabilityMeasure Q]
    {G : X → ℝ} {f : I → X → ℝ} {A : Set X} {n : ℕ} {x : Fin n → X}

theorem abs_posterior_le_correction (h : IsDirichletProcess α D)
    (ha : MeasurableSet A) (h₀ : α Aᶜ = 0) (hg : Measurable G)
    (hi : Integrable G α) (hp : ∀ z, 0 ≤ G z)
    (hf : ∀ j, Measurable (f j)) (hF : ∀ z ∈ A, ∀ j, |f j z| ≤ G z)
    (hx : ∀ i, x i ∈ A) (hq : IsDirichletProcess (α+∑ j, Measure.dirac (x j)) Q)
    (i : Fin n) (a : Bool) {z : Noise X n} (hz : Valid A G z) (j : I) :
    |BridgeLimit.posterior x i f Q a z j-bootstrap x i f z.1.2 j| ≤
      correction α D G x z := by
  let g := fun j => A.indicator (f j)
  have hs (t : X) : |g j t| ≤ G t := by
    by_cases ht : t ∈ A
    · rw [show g j t = f j t from indicator_of_mem ht _];exact hF t ht j
    rw [show g j t = 0 from indicator_of_notMem ht _,abs_zero];exact hp _
  have hm := (hf j).indicator ha
  have he : ∀ t ∈ A, ∀ j, f j t = g j t := fun _ ht _ => (indicator_of_mem ht _).symm
  have hc : |shifted Q x f a j-empirical (f j) x| ≤ charge α D G x := by
    cases a
    · simpa [shifted] using charge_nonneg α D x hp
    have hq' := ae_atMeasure_eq_atMeasure ha h₀ hx he hq
    have ht : center Q (f j) = center Q (g j) := integral_congr_ae (hq'.mono fun _ h => h j)
    simp only [shifted,↓reduceIte,ht,empirical_same_eq hx he]
    exact abs_center_le_charge h (Nat.zero_lt_of_lt i.isLt) hq hi hm hs
  obtain ⟨hb,hb',he'⟩ := weighted_good hx ha hg i hz.2.2.2.2
  have hv := hz.2.2.1
  have hu := abs_atMeasure_le_atMeasure hz.2.1 hb' hm hs hv
  rw [restrict_integral_eq _ (measure_convexDraw_compl_eq_zero hz.1 hb hv),
      restrict_integral_eq _ hb,he'] at hu
  unfold BridgeLimit.posterior bootstrap fluctuation correction
  rw [← mul_sub,abs_mul,abs_of_nonneg (sqrt_nonneg _),sub_sub_sub_comm]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hu hc)) (sqrt_nonneg _)

end NonparametricBayes.OuterTest
