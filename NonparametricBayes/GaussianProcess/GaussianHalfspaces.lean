/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.RotationTail

/-! # Simultaneous Gaussian halfspace comparison
GV (2017), Theorem 11.20, pp. 319–320. The intersection of
constraints can be arbitrary. We shift the finite maximum by
a common constant to obtain nonnegative affine intercepts.
Only the finite subproblems need a bounded threshold.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set TopologicalSpace
open scoped ENNReal
namespace NonparametricBayes

theorem open_union_bound {X I : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] (μ : Measure X) (V : I → Set X) (hv : ∀ i, IsOpen (V i))
    {a b : ℝ≥0∞} (h : ∀ F : Finset I, a*μ (⋃ i ∈ F, V i) ≤ b) :
    a * μ (⋃ i, V i) ≤ b := by
  classical
  obtain ⟨S,hs,he⟩ := isOpen_iUnion_countable V hv
  let W (F : Finset S) := ⋃ i ∈ F, V i.val
  have hW : Monotone W := by
    intro F G hFG x hx
    obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨i,hFG hi,hx'⟩
  have heq : (⋃ F, W F) = ⋃ i, V i := by
    rw [← he]
    ext x
    simp only [W,mem_iUnion]
    constructor
    · rintro ⟨_,i,_,hi⟩
      exact ⟨i.val,i.property,hi⟩
    rintro ⟨i,hi,hx⟩
    let j : S := ⟨i,hi⟩
    exact ⟨{j},j,Finset.mem_singleton_self _,hx⟩
  have : Countable S := hs.to_subtype
  rw [← heq,hW.measure_iUnion,ENNReal.mul_iSup]
  apply iSup_le
  intro F
  refine le_trans (mul_le_mul' le_rfl (measure_mono ?_)) (h (F.image Subtype.val))
  intro x hx
  obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨i.val,Finset.mem_image_of_mem _ hi,hi'⟩

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {μ : Measure E} [IsGaussian μ]

theorem finite_halfspaces (hc : (∫ x, x ∂μ) = 0)
    (L : I → StrongDual ℝ E) (t : I → ℝ) (hl : ∀ i, dualSize μ (L i) ≤ 1)
    {A : Set E} (ha : ∀ x ∈ A, ∀ i, L i x ≤ t i) {M : ℝ} (hm : 0 < M) (F : Finset I) :
    μ A * μ (⋃ i ∈ F, {x | t i + M < L i x}) ≤ ENNReal.ofReal (exp (-(M^2/5))) := by
  classical
  rcases F.eq_empty_or_nonempty with hF|hF
  · simp [hF]
  let T := max 0 (F.sup' hF t)
  let g (x : E) := F.sup' hF fun i => L i x + (T - t i)
  have hg : Measurable g := by
    have he : g = F.sup' hF (fun i x => L i x + (T-t i)) :=
      funext fun x => (Finset.sup'_apply hF (fun i y => L i y + (T-t i)) x).symm
    rw [he]
    exact Finset.measurable_sup' hF fun i _ => (L i).measurable.add_const _
  have hs : HasGaussianSupports μ g := by
    intro x
    obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' hF (fun i => L i x + (T-t i))
    refine ⟨L i,hl i,T-t i,sub_nonneg.mpr ((Finset.le_sup' t hi).trans (le_max_right _ _)),
      he,fun y => ?_⟩
    exact Finset.le_sup' (fun j => L j y + (T-t j)) hi
  refine le_trans (mul_le_mul' (measure_mono ?_) (measure_mono ?_))
    (gaussian_level_separation hc hg hs hm (show 0 ≤ T from le_max_left _ _))
  · intro x hx
    change g x ≤ T
    exact Finset.sup'_le hF (fun i => L i x + (T-t i)) fun i _ => by linarith [ha x hx i]
  intro x hx
  obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp hx
  change t i + M < L i x at hi'
  change T+M < g x
  exact lt_of_lt_of_le (by linarith) (Finset.le_sup' (fun j => L j x + (T-t j)) hi)

theorem gaussian_halfspaces (hc : (∫ x, x ∂μ) = 0)
    (L : I → StrongDual ℝ E) (t : I → ℝ) (hl : ∀ i, dualSize μ (L i) ≤ 1)
    {A : Set E} (ha : ∀ x ∈ A, ∀ i, L i x ≤ t i) {M : ℝ} (hm : 0 < M) :
    μ A * μ (⋃ i, {x | t i + M < L i x}) ≤ ENNReal.ofReal (exp (-(M^2/5))) :=
  open_union_bound _ _ (fun i => isOpen_lt continuous_const (L i).continuous)
    (finite_halfspaces hc L t hl ha hm)

end NonparametricBayes
