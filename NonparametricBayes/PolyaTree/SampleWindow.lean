/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.TreeKernel

/-! # A common finite prefix for a sample of binary paths
GV (2017), Theorem 3.21, pp. 49–50. Equality of finite measures may
be checked at any sufficiently fine level. There is no lower
bound on the number of observations.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set MeasurableSpace
namespace NonparametricBayes

variable {n : ℕ}

def sampleWindow (k : ℕ) (x : Fin n → ℕ → Bool) (i : Fin n) (j : Fin k) := x i j

def windowCell (x : Fin n → ℕ → Bool) (k : ℕ) :=
  {y | sampleWindow k y = sampleWindow k x}

theorem measurable_sampleWindow (n k : ℕ) : Measurable (sampleWindow (n := n) k) :=
  Measurable.of_eval fun i => Measurable.of_eval fun j =>
    (measurable_pi_apply j.val).comp (measurable_pi_apply i)

theorem windowCell_eq (x : Fin n → ℕ → Bool) (k : ℕ) :
    windowCell x k = univ.pi fun i => pathCell (x i) k := by
  ext y
  constructor
  · intro h i _ j hj
    exact congrFun (congrFun (show sampleWindow k y = sampleWindow k x from h) i) ⟨j,hj⟩
  intro h
  change sampleWindow k y = sampleWindow k x
  exact funext fun i => funext fun j => h i (mem_univ _) j.val j.isLt

theorem measurableSet_windowCell (x : Fin n → ℕ → Bool) (k : ℕ) :
    MeasurableSet (windowCell x k) :=
  (measurable_sampleWindow _ _) (measurableSet_singleton _)

theorem windowCell_mono {j k : ℕ} (h : j ≤ k) (x : Fin n → ℕ → Bool) :
    windowCell x k ⊆ windowCell x j := by
  rw [windowCell_eq,windowCell_eq]
  exact fun _ hy i hi d hd => hy i hi d (hd.trans_le h)

theorem measurableSet_of_window {s : Set (Fin n → ℕ → Bool)} {k : ℕ}
    (h : ∀ x y, y ∈ windowCell x k → (y ∈ s ↔ x ∈ s)) :
    ∃ t, MeasurableSet t ∧ s = sampleWindow (n := n) k ⁻¹' t := by
  refine ⟨sampleWindow k '' s,Set.Finite.measurableSet (Set.toFinite _),?_⟩
  ext y
  refine ⟨fun hy => ⟨y,hy,rfl⟩,?_⟩
  rintro ⟨x,hx,he⟩
  exact (h x y he.symm).mpr hx

theorem measurable_of_window {Y : Type*} [MeasurableSpace Y] {f : (Fin n → ℕ → Bool) → Y}
    {k : ℕ} (h : ∀ x y, y ∈ windowCell x k → f y = f x) : Measurable f := by
  intro s _
  obtain ⟨t,ht,he⟩ := measurableSet_of_window (s := f ⁻¹' s) (k := k)
    (fun x y hy => by simp only [mem_preimage,h x y hy])
  rw [he]
  exact measurable_sampleWindow _ _ ht

def finiteWindows (n : ℕ) : Set (Set (Fin n → ℕ → Bool)) :=
  {s | ∃ k, ∀ x y, y ∈ windowCell x k → (y ∈ s ↔ x ∈ s)}

theorem isPiSystem_finiteWindows (n : ℕ) : IsPiSystem (finiteWindows n) := by
  rintro s ⟨k,hk⟩ t ⟨j,hj⟩ _
  refine ⟨max k j, fun x y h => ?_⟩
  exact and_congr (hk x y (windowCell_mono (le_max_left _ _) x h))
    (hj x y (windowCell_mono (le_max_right _ _) x h))

theorem generateFrom_finiteWindows_eq_pi (n : ℕ) :
    generateFrom (finiteWindows n) = MeasurableSpace.pi := by
  apply le_antisymm
  · refine generateFrom_le ?_
    rintro s ⟨k,h⟩
    obtain ⟨u,hu,rfl⟩ := measurableSet_of_window h
    exact measurable_sampleWindow _ _ hu
  refine le_trans pi_eq_generateFrom_projections.le (generateFrom_le ?_)
  rintro _ ⟨i,A,hA,rfl⟩
  have h : @Measurable (Fin n → ℕ → Bool) (ℕ → Bool) (generateFrom (finiteWindows n))
      MeasurableSpace.pi (Function.eval i) := by
    let _ : MeasurableSpace (Fin n → ℕ → Bool) := generateFrom (finiteWindows n)
    refine Measurable.of_eval fun j => ?_
    intro s _
    apply MeasurableSpace.measurableSet_generateFrom
    refine ⟨j+1,?_⟩
    intro x y hxy
    rw [windowCell_eq] at hxy
    change y i j ∈ s ↔ x i j ∈ s
    rw [hxy i (mem_univ _) j (by omega)]
  exact h hA

theorem window_measure_ext {P Q : Measure (Fin n → ℕ → Bool)} [IsFiniteMeasure P]
    (m : ℕ) (h : ∀ k ≥ m, ∀ x, P (windowCell x k) = Q (windowCell x k)) :
    P = Q := by
  have hh (s : Set (Fin n → ℕ → Bool)) (hs : s ∈ finiteWindows n) : P s = Q s := by
    obtain ⟨k,hk⟩ := hs
    let j := max k m
    have he : P.map (sampleWindow j) = Q.map (sampleWindow j) := by
      apply Measure.ext_of_singleton
      intro w
      rw [Measure.map_apply (measurable_sampleWindow _ _) (measurableSet_singleton _),
        Measure.map_apply (measurable_sampleWindow _ _) (measurableSet_singleton _)]
      by_cases hw : w ∈ Set.range (sampleWindow (n := n) j)
      · obtain ⟨x,rfl⟩ := hw
        exact h j (le_max_right _ _) x
      have hz : sampleWindow (n := n) j ⁻¹' {w} = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun x hx => hw ⟨x,hx⟩
      rw [hz,measure_empty,measure_empty]
    obtain ⟨t,ht,hs⟩ := measurableSet_of_window (s := s) (k := j) fun x y hy =>
      hk x y (windowCell_mono (le_max_left _ _) x hy)
    rw [hs,← Measure.map_apply (measurable_sampleWindow _ _) ht,he,
      Measure.map_apply (measurable_sampleWindow _ _) ht]
  exact ext_of_generate_finite _ (generateFrom_finiteWindows_eq_pi n).symm
      (isPiSystem_finiteWindows n)
    hh (hh univ ⟨0,fun _ _ _ => Iff.rfl⟩)

end NonparametricBayes
