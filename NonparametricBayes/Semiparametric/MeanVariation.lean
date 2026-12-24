/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.KernelVariation

/-! # Convergence in expected total variation under varying experiments
GV (2017), Theorems 12.8–9, pp. 371–376. Only the failure probability of the local comparison enters the bound.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LocalAsymptoticNormality

open scoped Topology

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated X Y]

/-- The expected total variation distance between two kernels. -/
def meanTV (μ : Measure X) (P Q : Kernel X Y) := ∫ x, tvDist (P x) (Q x) ∂μ

omit [MeasurableSpace.CountableOrCountablyGenerated X Y] in
theorem meanTV_nonneg (μ : Measure X) (P Q : Kernel X Y) :
    0 ≤ meanTV μ P Q := integral_nonneg fun _ => tvDist_nonneg

theorem meanTV_event (μ : Measure X) [IsProbabilityMeasure μ]
    (P Q : Kernel X Y) [IsMarkovKernel P] [IsMarkovKernel Q]
    {E : Set X} {r : ℝ} (hr : 0 ≤ r) (h : ∀ x ∈ E, tvDist (P x) (Q x) ≤ r) :
    meanTV μ P Q ≤ r + 2*μ.real Eᶜ := by
  let B := {x | r < tvDist (P x) (Q x)}
  have hm : MeasurableSet B := measurableSet_lt measurable_const (measurable_variation P Q)
  have hb : B ⊆ Eᶜ := fun x hx hx' => (h x hx').not_gt hx
  let g := B.indicator (fun _ => (2:ℝ))
  have hi : Integrable g μ := (integrable_const _).indicator hm
  have hh (x) : tvDist (P x) (Q x) ≤ r+g x := by
    by_cases hx : x ∈ B
    · have ht : tvDist (P x) (Q x) ≤ 2 := by
        simpa [one_add_one_eq_two] using (tvDist_le_add (μ := P x) (ν := Q x))
      rw [show g x = 2 from indicator_of_mem hx _]
      linarith
    rw [show g x = 0 from indicator_of_notMem hx _,add_zero]
    exact le_of_not_gt hx
  have hv := integral_mono (variation_integrable P Q μ)
    ((integrable_const r).add hi) hh
  unfold meanTV
  refine hv.trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const r) hi,integral_const,probReal_univ,one_smul]
  unfold g
  rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_comm]
  linarith [measureReal_mono (μ := μ) hb]

theorem meanTV_limit {J : Type*} {l : Filter J}
    {A : J → Type*} [∀ j, MeasurableSpace (A j)]
    [∀ j, MeasurableSpace.CountableOrCountablyGenerated (A j) Y]
    (μ : ∀ j, Measure (A j)) [∀ j, IsProbabilityMeasure (μ j)]
    (P Q : ∀ j, Kernel (A j) Y) [∀ j, IsMarkovKernel (P j)] [∀ j, IsMarkovKernel (Q j)]
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, ∃ E : Set (A j),
      (μ j).real Eᶜ ≤ ε ∧ ∀ x ∈ E, tvDist (P j x) (Q j x) ≤ ε) :
    Tendsto (fun j => meanTV (μ j) (P j) (Q j)) l (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ ha => .of_forall fun j =>
    ha.trans_le (meanTV_nonneg _ _ _),?_⟩
  intro b hb
  filter_upwards [h (b/4) (by positivity)] with j hj
  obtain ⟨E,he,ht⟩ := hj
  exact (meanTV_event (μ j) (P j) (Q j) (by positivity : 0 ≤ b/4) ht).trans_lt
    (by linarith)

end NonparametricBayes.LocalAsymptoticNormality
