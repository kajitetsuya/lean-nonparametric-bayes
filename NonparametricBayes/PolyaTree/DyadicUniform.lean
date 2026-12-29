/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.DyadicCode
public import NonparametricBayes.PolyaTree.BranchRatio
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! # Uniform paths from Lebesgue measure
Castillo (2017), pp. 2075–2076. The coded interval cells
are sandwiched between the usual half-open and closed dyadic
intervals. This also handles the last cell containing one.
-/
@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal unitInterval Topology
namespace NonparametricBayes

theorem wordIndex_lt (l : List Bool) : wordIndex l < 2^l.length := by
  induction l with
  | nil => simp [wordIndex]
  | cons b l ih =>
    rw [wordIndex,List.length_cons,pow_succ]
    cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

theorem dyadic_cell_volume_eq (l : List Bool) :
    volume (dyadicCode ⁻¹' binaryCell l) = ENNReal.ofReal (1/(2:ℝ)^l.length) := by
  let a := (wordIndex l:ℝ)/(2:ℝ)^l.length
  let b := ((wordIndex l:ℝ)+1)/(2:ℝ)^l.length
  have he : b-a = 1/(2:ℝ)^l.length := by unfold a b;ring
  have hb : b ≤ 1 := by
    unfold b
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast (show wordIndex l+1 ≤ 2^l.length from wordIndex_lt l)
  have ha : 0 ≤ a := by unfold a;positivity
  let T := Subtype.val '' (dyadicCode ⁻¹' binaryCell l)
  have hl : Ico a b ⊆ T := by
    intro x hx
    have hx' : x < 1 := hx.2.trans_le hb
    let y : I := ⟨x,ha.trans hx.1,hx'.le⟩
    refine ⟨y,(dyadicCode_mem_binaryCell_iff_binIndex_eq_wordIndex y l).mpr ?_,rfl⟩
    rw [binIndex,ite_eq_right (show (y:ℝ) ≠ 1 from hx'.ne),Nat.floor_eq_iff
      (mul_nonneg y.property.1 (by positivity))]
    exact ⟨(div_le_iff₀ (by positivity : (0:ℝ) < 2^l.length)).mp hx.1,
      (lt_div_iff₀ (by positivity : (0:ℝ) < 2^l.length)).mp hx.2⟩
  have hu : T ⊆ Icc a b := by
    rintro x ⟨y,hy,rfl⟩
    have ht := binIndex_range y l.length
    rw [(dyadicCode_mem_binaryCell_iff_binIndex_eq_wordIndex y l).mp hy] at ht
    exact ⟨(div_le_iff₀ (by positivity : (0:ℝ) < 2^l.length)).mpr ht.1,
      (le_div_iff₀ (by positivity : (0:ℝ) < 2^l.length)).mpr ht.2⟩
  rw [unitInterval.volume_apply,← he]
  exact le_antisymm ((measure_mono hu).trans_eq Real.volume_Icc)
    (Real.volume_Ico.symm.trans_le (measure_mono hl))

theorem eq_uniformPaths {Q : Measure (ℕ → Bool)} [IsProbabilityMeasure Q]
    (h : ∀ n x, pathScale Bool n*Q (pathCell x n) = 1) :
    Q = uniformPaths Bool := by
  have hc (n : ℕ) : pathScale Bool n ≠ ∞ := (pathScale_mem_Ioo_zero Bool n).2.ne
  have hi : cellEnergy Q (uniformPaths Bool) (pathScale Bool) = fun _ => 1 := by
    funext n
    simp [cellEnergy,h]
  have ha : Q ≪ uniformPaths Bool := by
    refine absolutelyContinuous_path_of_energy hc uniformPaths_cell_eq_one ?_
    rw [hi,liminf_const]
    exact ENNReal.one_lt_top
  have he : Q.rnDeriv (uniformPaths Bool) =ᵐ[uniformPaths Bool] 1 := by
    filter_upwards [tendsto_path_density ha hc uniformPaths_cell_eq_one] with x hx
    simp_rw [h] at hx
    exact tendsto_nhds_unique hx tendsto_const_nhds
  have hdec : Q.HaveLebesgueDecomposition (uniformPaths Bool) :=
    Measure.haveLebesgueDecomposition_of_finiteMeasure
  exact (Measure.withDensity_rnDeriv_eq Q (uniformPaths Bool) ha).symm.trans
    ((withDensity_congr_ae he).trans (by simp))

theorem map_dyadicCode_eq_uniformPaths : (volume : Measure I).map dyadicCode =
    uniformPaths Bool := by
  have hm := measurableEmbedding_dyadicCode.measurable
  have hi : IsProbabilityMeasure ((volume : Measure I).map dyadicCode) :=
    ⟨by rw [Measure.map_apply hm .univ,preimage_univ,measure_univ]⟩
  apply eq_uniformPaths
  intro n x
  rw [Measure.map_apply hm (measurableSet_pathCell x n),← binaryCell_eq_pathCell,
      dyadic_cell_volume_eq,
    length_pathNode_eq,pathScale,Fintype.card_bool,Nat.cast_ofNat]
  have he : (2:ℝ≥0∞)^n = ENNReal.ofReal ((2:ℝ)^n) := by
    rw [ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat]
  rw [he,← ENNReal.ofReal_mul (by positivity),mul_one_div_cancel (by positivity),
    ENNReal.ofReal_one]

end NonparametricBayes
