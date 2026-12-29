/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.Coupling
public import NonparametricBayes.Contraction.Product

/-! # An anytime inequality for products of independent weights
Auxiliary result for GV (2017), Theorem 7.16, pp. 175–176.
Each factor is a likelihood ratio against the sampling law.
First crossings form disjoint measurable cylinders under both laws.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes

variable {X : Type*}

def weightCrossing (w : X → ℝ≥0∞) (c : ℝ≥0∞) (n : ℕ) : Set (Fin n → X) :=
  {y | c ≤ ∏ i, w (y i)} ∩
    {y | ∀ j : Fin n, (∏ i : Fin j.val, w (y (i.castLE j.isLt.le))) < c}

variable [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]

theorem measurableSet_weightCrossing {w : X → ℝ≥0∞} (hw : Measurable w) (c : ℝ≥0∞) (n : ℕ) :
    MeasurableSet (weightCrossing w c n) := by
  refine (measurableSet_le measurable_const (Finset.measurable_prod _ fun i _ =>
    hw.comp (measurable_pi_apply i))).inter ?_
  simp only [ofPred_forall]
  refine MeasurableSet.iInter fun j => measurableSet_lt ?_ measurable_const
  exact Finset.measurable_prod _ fun i _ => hw.comp (measurable_pi_apply _)

omit [MeasurableSpace X] in
theorem mem_weightCrossing_iff {w : X → ℝ≥0∞} {c : ℝ≥0∞} {n : ℕ} {x : ℕ → X} :
    (fun i : Fin n => x i) ∈ weightCrossing w c n ↔
      c ≤ (∏ i ∈ Finset.range n, w (x i)) ∧
        ∀ j < n, (∏ i ∈ Finset.range j, w (x i)) < c := by
  have he (j : ℕ) := Fin.prod_univ_eq_prod_range (fun i => w (x i)) j
  rw [← he]
  constructor
  · exact fun h => ⟨h.1,fun j hj => by rw [← he];exact h.2 ⟨j,hj⟩⟩
  exact fun h => ⟨h.1,fun j => (he _).trans_lt (h.2 _ j.isLt)⟩

theorem measure_infinitePi_le_one {w : X → ℝ≥0∞} (hw : Measurable w)
    (he : (∫⁻ x, w x ∂P) = 1) (c : ℝ≥0∞) :
    c * Measure.infinitePi (fun _ : ℕ => P) {x | ∃ n, c ≤ ∏ i ∈ Finset.range n, w (x i)} ≤ 1 := by
  let Q := P.withDensity w
  have hQ : IsProbabilityMeasure Q := ⟨by
    unfold Q
    rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,he]⟩
  let A := fun n => (fun x : ℕ → X => fun i : Fin n => x i) ⁻¹' weightCrossing w c n
  have ha (n) : MeasurableSet (A n) :=
    (measurePreserving_prefix P n).measurable (measurableSet_weightCrossing hw _ _)
  have hmem (x) (n) : x ∈ A n ↔ c ≤ (∏ i ∈ Finset.range n, w (x i)) ∧
      ∀ j < n, (∏ i ∈ Finset.range j, w (x i)) < c := mem_weightCrossing_iff
  have hd : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    intro i j hij
    refine disjoint_left.mpr fun x hx hy => ?_
    rw [hmem] at hx hy
    rcases lt_or_gt_of_ne hij with h|h
    · exact (hy.2 _ h).not_ge hx.1
    exact (hx.2 _ h).not_ge hy.1
  have hs : {x | ∃ n, c ≤ ∏ i ∈ Finset.range n, w (x i)} = ⋃ n, A n := by
    classical
    ext x
    rw [mem_iUnion]
    constructor
    · rintro (hx : ∃ n, c ≤ ∏ i ∈ Finset.range n, w (x i))
      exact ⟨Nat.find hx,(hmem _ _).mpr ⟨Nat.find_spec hx,
        fun _ h => lt_of_not_ge (Nat.find_min hx h)⟩⟩
    rintro ⟨n,hn⟩
    exact ⟨n,((hmem _ n).mp hn).1⟩
  rw [hs,measure_iUnion hd ha,← ENNReal.tsum_mul_left]
  refine le_trans (b := ∑' n, Measure.infinitePi (fun _ : ℕ => Q) (A n))
    (tsum_le_tsum ?_) (by rw [← measure_iUnion hd ha];exact prob_le_one)
  intro n
  have hm := measurableSet_weightCrossing hw c n
  unfold A
  beta_reduce
  rw [(measurePreserving_prefix P n).measure_preimage hm.nullMeasurableSet,
    (measurePreserving_prefix Q n).measure_preimage hm.nullMeasurableSet]
  unfold sampleLaw
  rw [
    ← pi_withDensity_eq_withDensity_prod (P := fun _ : Fin n => Q) (Q := fun _ => P)
      (f := fun _ => w) (fun _ => hw) (fun _ => rfl),withDensity_apply _ hm,← setLIntegral_const]
  exact setLIntegral_mono' hm fun _ h => h.1

end NonparametricBayes
