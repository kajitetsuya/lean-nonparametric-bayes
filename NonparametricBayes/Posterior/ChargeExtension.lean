/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Posterior.RandomCharge
public import Mathlib.MeasureTheory.PiSystem

/-! # Extending eventwise agreements from a generating class
GV (2017), Theorem 3.1, p. 28. Work sequence by sequence for
countable disjoint unions. No simultaneous additivity event is used.
-/
@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
namespace NonparametricBayes

variable {X Ω Y : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace Y]
    {π : Measure Ω} {μ : Measure X} {Z : Set X → Ω → ℝ}

theorem IsRandomCharge.map (h : IsRandomCharge π Z μ) {e : X → Y} (he : Measurable e) :
    IsRandomCharge π (fun s => Z (e ⁻¹' s)) (μ.map e) where
  measurable s hs := h.measurable _ (he hs)
  nonneg s hs := h.nonneg _ (he hs)
  full := h.full
  add s t hs ht hd := h.add _ _ (he hs) (he ht) (hd.preimage e)
  mean s hs := by
    rw [h.mean _ (he hs),measureReal_def,measureReal_def,Measure.map_apply he hs]

variable [IsFiniteMeasure π] [IsFiniteMeasure μ]
    {R : Ω → Measure X} [∀ ω, IsProbabilityMeasure (R ω)]

theorem IsRandomCharge.extend_union (h : IsRandomCharge π Z μ) (f : ℕ → Set X)
    (hd : Pairwise (fun i j => Disjoint (f i) (f j))) (hf : ∀ i, MeasurableSet (f i))
    (he : ∀ i, ∀ᵐ ω ∂π, Z (f i) ω = (R ω).real (f i)) :
    ∀ᵐ ω ∂π, Z (⋃ i, f i) ω = (R ω).real (⋃ i, f i) := by
  let s := fun n : ℕ => ⋃ i < n, f i
  have hs (n) : MeasurableSet (s n) :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hf i
  have hm : Monotone s := by
    intro i j hij
    exact iUnion₂_mono' fun k hk => ⟨k,lt_of_lt_of_le hk hij,Subset.rfl⟩
  have hu : (⋃ n, s n) = ⋃ i, f i := by
    exact Subset.antisymm (iUnion_subset fun n => iUnion₂_subset fun i _ => subset_iUnion f i)
      (iUnion_subset fun i => subset_iUnion_of_subset (i+1)
        (subset_iUnion₂_of_subset i (Nat.lt_succ_self i) Subset.rfl))
  have hfin (n : ℕ) : ∀ᵐ ω ∂π, Z (s n) ω = (R ω).real (s n) := by
    induction n with
    | zero => simpa [s] using h.empty
    | succ n ih =>
      have heq : s (n+1) = s n ∪ f n := by
        ext x
        simp only [s, mem_iUnion,mem_union]
        constructor
        · rintro ⟨i,hi,hx⟩
          rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with e|hlt
          · exact Or.inr (e ▸ hx)
          exact Or.inl ⟨i,hlt,hx⟩
        rintro (⟨i,hi,hx⟩|hx)
        · exact ⟨i,by omega,hx⟩
        exact ⟨n,Nat.lt_succ_self _,hx⟩
      have hd' : Disjoint (s n) (f n) := by
        exact disjoint_iUnion_left.mpr fun i => disjoint_iUnion_left.mpr fun hi =>
          hd (show i ≠ n from Nat.ne_of_lt hi)
      rw [heq]
      filter_upwards [ih,he n,h.add _ _ (hs n) (hf n) hd'] with ω hi hn ha
      rw [ha,hi,hn,measureReal_union hd' (hf n) (measure_ne_top (R ω) _) (measure_ne_top (R ω) _)]
  rw [← hu]
  filter_upwards [h.ae_tendsto_from_below hs hm,ae_all_iff.mpr hfin] with ω hω hh
  have hl : Tendsto (fun n => (R ω).real (s n)) atTop (𝓝 ((R ω).real (⋃ n, s n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top (R ω) _)).comp (tendsto_measure_iUnion_atTop hm)
  exact tendsto_nhds_unique (hω.congr' (Eventually.of_forall hh)) hl

theorem IsRandomCharge.extend (h : IsRandomCharge π Z μ)
    {C : Set (Set X)} (hgen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom C)
    (hc : IsPiSystem C)
    (he : ∀ s ∈ C, ∀ᵐ ω ∂π, Z s ω = (R ω).real s) :
    ∀ s, MeasurableSet s → ∀ᵐ ω ∂π, Z s ω = (R ω).real s := by
  refine MeasurableSpace.induction_on_inter hgen hc ?_ he ?_ ?_
  · simpa using h.empty
  · intro s hs ih
    filter_upwards [ih,h.compl hs] with ω hw hm
    rw [hm,hw,measureReal_compl hs,probReal_univ]
  exact fun f hd hf ih => h.extend_union f hd hf ih

end NonparametricBayes
