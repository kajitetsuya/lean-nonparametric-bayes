/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Divergence.Affinity
public import NonparametricBayes.Testing.Cover

/-! # Likelihood comparisons without common support (GV (2017), Appendix D, pp. 533–535) -/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes

variable {X Θ : Type*} [MeasurableSpace X]
    {P Q R : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- Probability of a region where the first density is smaller is at most the
affinity. The two measures need not be comparable. -/
theorem measure_le_affinity [SigmaFinite R] (hp : P ≪ R) (hq : Q ≪ R)
    {s : Set X} (hs : MeasurableSet s)
    (h : ∀ x ∈ s, (P.rnDeriv R x).toReal ≤ (Q.rnDeriv R x).toReal) :
    P s ≤ ENNReal.ofReal (affinity P Q) := by
  have hfin : (∫⁻ x, affinityDensity P Q R x ∂R) ≠ ∞ := by
    intro htop
    have e := hellingerSq_add_affinity hp hq
    rw [htop, ENNReal.mul_top (by norm_num : (2:ℝ≥0∞) ≠ 0), add_top] at e
    norm_num at e
  rw [affinity_reference hp hq, ENNReal.ofReal_toReal hfin, ← Measure.setLIntegral_rnDeriv' hp hs]
  apply le_trans _ (setLIntegral_le_lintegral s _)
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem hs, ae_restrict_of_ae (Measure.rnDeriv_ne_top P R)]
    with x hx hn
  unfold affinityDensity
  nth_rw 1 [← ENNReal.ofReal_toReal hn]
  apply ENNReal.ofReal_le_ofReal
  have ha := Real.sqrt_le_sqrt (h x hx)
  exact (Real.sq_sqrt (P.rnDeriv R x).toReal_nonneg).symm.le.trans (by
    rw [sq]; exact mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg _))

/-- A deterministic test with *both* errors bounded by the affinity.
The rejection set compares densities relative to the sum of the laws. -/
theorem exists_affinity_test (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    ∃ s : Set X, MeasurableSet s ∧ P s ≤ ENNReal.ofReal (affinity P Q) ∧
      Q sᶜ ≤ ENNReal.ofReal (affinity P Q) := by
  let R := P + Q
  have hp : P ≪ R := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hq : Q ≪ R := Measure.AbsolutelyContinuous.rfl.add_right' P
  let s := {x | (P.rnDeriv R x).toReal ≤ (Q.rnDeriv R x).toReal}
  have hs : MeasurableSet s := measurableSet_le (Measure.measurable_rnDeriv _ _).ennreal_toReal
    (Measure.measurable_rnDeriv _ _).ennreal_toReal
  refine ⟨s, hs, measure_le_affinity hp hq hs (fun _ hx => hx), ?_⟩
  have he : affinity P Q = affinity Q P := by
    rw [affinity_reference hp hq, affinity_reference hq hp]
    congr 1
    exact lintegral_congr fun x => by simp only [affinityDensity, mul_comm]
  rw [he]
  exact measure_le_affinity hq hp hs.compl (fun _ hx => le_of_not_ge hx)

/-- A finite set of distinct candidate laws suffices even for an infinite
parameter space with observationally equivalent points. -/
theorem testable_of_finite_laws {I : Type*} [Fintype I] (P : Measure X)
    [IsProbabilityMeasure P] {K : Θ → Measure X} {A : Set Θ}
    (q : I → Measure X) [∀ i, IsProbabilityMeasure (q i)]
    (hcover : ∀ θ ∈ A, ∃ i, K θ = q i)
    {b : ℝ} (hb : ∀ i, affinity P (q i) ≤ b) :
    Testable P K A (Fintype.card I * ENNReal.ofReal b) (ENNReal.ofReal b) := by
  suffices Testable P K A (∑ _i : I, ENNReal.ofReal b) (ENNReal.ofReal b) by simpa using this
  apply testable_of_cover (fun i => {θ | K θ = q i}) hcover (fun _ => ENNReal.ofReal b)
  intro i
  obtain ⟨s, hs, hp, hq⟩ := exists_affinity_test P (q i)
  refine ⟨s.indicator 1, measurable_const.indicator hs, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ s <;> simp [hx]
  · rw [lintegral_indicator_one hs]
    exact hp.trans (ENNReal.ofReal_le_ofReal (hb i))
  · intro θ hθ
    have he : K θ = q i := hθ.2
    have hcompl : (fun x => 1 - s.indicator (1 : X → ℝ≥0∞) x) = sᶜ.indicator 1 := by
      funext x
      by_cases hx : x ∈ s <;> simp [hx]
    rw [he, hcompl, lintegral_indicator_one hs.compl]
    exact hq.trans (ENNReal.ofReal_le_ofReal (hb i))

end NonparametricBayes
