/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.SeriesCells
public import NonparametricBayes.Series.SmallBallRepair

/-! # Random truncation and nuisance priors as a pushforward mixture
GV (2017), pp. 289–292, especially Lemma 10.20. Control
the prior in parameter space without assuming unique series
representations. A component of zero weight may be skipped.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace NonparametricBayes

variable {Θ Z : Type*} [MeasurableSpace Θ] [MeasurableSpace Z]

def seriesMixture (p : ℕ → ℝ≥0∞) (Q : ∀ j, Measure (Fin j → ℝ)) (G : Measure Z)
    (f : ∀ j, (Fin j → ℝ) → Z → Θ) :=
  Measure.sum (fun j => p j • ((Q j).prod G).map (Function.uncurry (f j)))

def dimensionTail (p : ℕ → ℝ≥0∞) (J : ℕ) := ∑' j, if J < j then p j else 0

variable {p : ℕ → ℝ≥0∞} {Q : ∀ j, Measure (Fin j → ℝ)} {G : Measure Z}
    {f : ∀ j, (Fin j → ℝ) → Z → Θ}

theorem seriesMixture_apply (p : ℕ → ℝ≥0∞) (Q : ∀ j, Measure (Fin j → ℝ)) (G : Measure Z)
    (hf : ∀ j, Measurable (Function.uncurry (f j))) {S : Set Θ} (hS : MeasurableSet S) :
    seriesMixture p Q G f S = ∑' j, p j * ((Q j).prod G) (Function.uncurry (f j) ⁻¹' S) := by
  simp only [seriesMixture,Measure.sum_apply _ hS,smul_apply,smul_eq_mul]
  exact tsum_congr fun j => congrArg (fun r => p j*r) (Measure.map_apply (hf j) hS)

theorem measure_mul_measure_le_measure_seriesMixture [SFinite G]
    (hf : ∀ j, Measurable (Function.uncurry (f j)))
    {W : Set Θ} (hW : MeasurableSet W) {j : ℕ} {C : Set (Fin j → ℝ)} {V : Set Z}
    (hw : ∀ x ∈ C, ∀ z ∈ V, f j x z ∈ W) :
    p j * (Q j C * G V) ≤ seriesMixture p Q G f W := by
  rw [seriesMixture_apply p Q G hf hW,← Measure.prod_prod]
  refine le_trans ?_ (le_tsum _ j)
  exact mul_le_mul' le_rfl (measure_mono fun x hx => hw x.1 hx.1 x.2 hx.2)

variable [∀ j, IsProbabilityMeasure (Q j)] [IsProbabilityMeasure G]

theorem isProbabilityMeasure_seriesMixture (hp : ∑' j, p j = 1) (Q : ∀ j, Measure (Fin j → ℝ))
    [∀ j, IsProbabilityMeasure (Q j)] (G : Measure Z) [IsProbabilityMeasure G]
    (hf : ∀ j, Measurable (Function.uncurry (f j))) :
    IsProbabilityMeasure (seriesMixture p Q G f) := by
  constructor
  rw [seriesMixture_apply p Q G hf MeasurableSet.univ]
  simpa only [preimage_univ,measure_univ,mul_one] using hp

theorem measure_seriesMixture_compl_le_dimensionTail (hp : ∑' j, p j = 1)
    (hf : ∀ j, Measurable (Function.uncurry (f j))) {T : Set Z} {M : ℝ} {J : ℕ}
    {S : Set Θ} (hS : MeasurableSet S) (hsub : seriesSieve f J M T ⊆ S)
    {u : ℝ≥0∞}
    (hu : ∀ j ≤ J, Q j (seriesCube 0 M)ᶜ ≤ u) :
    seriesMixture p Q G f Sᶜ ≤ dimensionTail p J + (u + G Tᶜ) := by
  have he (j : ℕ) :
      p j * ((Q j).prod G) (Function.uncurry (f j) ⁻¹' Sᶜ) ≤
        (if J < j then p j else 0) + p j*(u+G Tᶜ) := by
    by_cases hj : J < j
    · rw [ite_eq_left hj]
      exact (mul_le_of_le_one_right' prob_le_one).trans le_self_add
    rw [ite_eq_right hj,zero_add]
    apply mul_le_mul' le_rfl
    have hv : Function.uncurry (f j) ⁻¹' Sᶜ ⊆
        ((seriesCube (0 : Fin j → ℝ) M)ᶜ ×ˢ (univ : Set Z)) ∪
        ((univ : Set (Fin j → ℝ)) ×ˢ Tᶜ) := by
      rintro ⟨x,z⟩ hx
      by_cases hh : x ∈ seriesCube 0 M
      · right
        refine ⟨mem_univ _,fun hz => hx (hsub ⟨j,not_lt.mp hj,x,z,?_,hz,rfl⟩)⟩
        exact fun i => by simpa only [Pi.zero_apply,sub_zero] using hh i
      exact Or.inl ⟨hh,mem_univ _⟩
    refine ((measure_mono hv).trans (measure_union_le _ _)).trans ?_
    rw [Measure.prod_prod,Measure.prod_prod,measure_univ,measure_univ,mul_one,one_mul]
    exact add_le_add (hu _ (not_lt.mp hj)) le_rfl
  rw [seriesMixture_apply p Q G hf hS.compl]
  refine (tsum_le_tsum he).trans_eq ?_
  rw [tsum_add,ENNReal.tsum_mul_right,hp,one_mul,dimensionTail]

end NonparametricBayes
