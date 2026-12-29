/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.RadialTests
public import NonparametricBayes.PolyaTree.TreeDensity

/-! # A family of conditionally biased coordinates
GV (2017), Theorem 10.3, pp. 272–274. Under the reference
law every coordinate is a fair independent bit. Each alternative
fixes just one coordinate to true. Every alternative has radial
distance one half from the reference law.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes.BitModel

abbrev Point := ℕ → Bool

abbrev base : Measure Point := uniformPaths Bool

def bit (i : ℕ) := {x : Point | x i = true}

theorem measurableSet_bit (i : ℕ) : MeasurableSet (bit i) :=
  (measurable_pi_apply i) (measurableSet_singleton _)

theorem measure_base_bit_eq_inv_two (i : ℕ) : base (bit i) = (2:ℝ≥0∞)⁻¹ := by
  change uniformPaths Bool (Function.eval i ⁻¹' {true}) = _
  rw [uniformPaths,(measurePreserving_eval_infinitePi _ i).measure_preimage
    (measurableSet_singleton _).nullMeasurableSet]
  rw [uniformOn_univ,Measure.count_singleton,Fintype.card_bool,Nat.cast_ofNat,one_div]

theorem measure_base_bit_eq {i j : ℕ} (h : i ≠ j) :
    base (bit i ∩ bit j) = (2:ℝ≥0∞)⁻¹ * 2⁻¹ := by
  have he : bit i ∩ bit j = Set.pi (↑({i,j} : Finset ℕ)) (fun _ => {true}) := by
    ext x
    simp [bit]
  rw [he,base,uniformPaths,Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  rw [Finset.prod_insert (by simpa using h),Finset.prod_singleton,uniformOn_univ,
    Measure.count_singleton,Fintype.card_bool,Nat.cast_ofNat,one_div]

def fixedBit (i : ℕ) := (2:ℝ≥0∞) • base.restrict (bit i)

theorem isProbabilityMeasure_fixedBit (i : ℕ) : IsProbabilityMeasure (fixedBit i) := by
  constructor
  rw [fixedBit,smul_apply,Measure.restrict_apply_univ,measure_base_bit_eq_inv_two,smul_eq_mul,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

theorem absolutelyContinuous_fixedBit (i : ℕ) : fixedBit i ≪ base :=
  (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left _

attribute [local instance] isProbabilityMeasure_fixedBit

theorem tvDist_fixedBit_eq_one (i : ℕ) : tvDist (fixedBit i) base = 1 := by
  have hs := measurableSet_bit i
  have hr : base.restrict (bit i) ≤ fixedBit i := by
    refine Measure.le_iff.mpr fun s _ => ?_
    rw [fixedBit,smul_apply,smul_eq_mul]
    exact le_mul_of_one_le_left' one_le_two
  have he : (fixedBit i).restrict (bit i) = fixedBit i := by
    rw [fixedBit,Measure.restrict_smul,Measure.restrict_restrict hs,inter_self]
  have hh : (fixedBit i).restrict (bit i)ᶜ = 0 := by
    rw [fixedBit,Measure.restrict_smul,Measure.restrict_restrict hs.compl,
      compl_inter_self,Measure.restrict_empty,smul_zero]
  rw [← tvDist_restrict_add_compl hs,he,hh,tvDist_of_ge hr,tvDist_zero_left,
    probReal_univ,measureReal_restrict_apply_univ,measureReal_restrict_apply_univ,
    measureReal_compl
      hs,probReal_univ,measureReal_def,measure_base_bit_eq_inv_two,ENNReal.toReal_inv]
  norm_num

def law (i : ℕ) : Measure Point := Nat.casesOn i base fixedBit

theorem law_zero : law 0 = base := rfl

theorem law_succ (i : ℕ) : law (i+1) = fixedBit i := rfl

theorem isProbabilityMeasure_law (i : ℕ) : IsProbabilityMeasure (law i) := by
  cases i
  · exact isProbabilityMeasure_uniformPaths
  exact isProbabilityMeasure_fixedBit _

theorem absolutelyContinuous_law (i : ℕ) : law i ≪ base := by
  cases i
  · exact Measure.AbsolutelyContinuous.rfl
  exact absolutelyContinuous_fixedBit _

def loss (i : ℕ) := radialVariation base (law i) base

theorem loss_zero : loss 0 =
    0 := by rw [loss,law_zero,radialVariation_eq_tvDist,tvDist_self,zero_div]

theorem loss_succ (i : ℕ) : loss (i+1) = 1/2 := by
  rw [loss,law_succ,radialVariation_eq_tvDist,tvDist_fixedBit_eq_one]

theorem radialVariation_le_one_div (i j : ℕ) :
    radialVariation base (law (i+1)) (law (j+1)) ≤ 1/32 := by
  rw [law_succ,law_succ]
  exact NonparametricBayes.radialVariation_le_one_div _ _ _
      (by rw [tvDist_fixedBit_eq_one,tvDist_fixedBit_eq_one])

end NonparametricBayes.BitModel
