/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SegmentOracle

/-! # Tests and likelihood ratios in the two experiments
Rousseau and Szabó, arXiv:1609.05067v4, A1, A2(ii), and A4(i)–(ii), PDF pp. 8–9. All ordinary likelihood ratios are constant on the truth support. The test rejects precisely on its complement.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

variable {n b a : ℝ} {S : Finset ℕ} {j y : ℕ} {x z : ℝ}

theorem token_support (hS : S.Nonempty) : tokenPrior S (S : Set ℕ) = 1 :=
  uniformOn_self S.finite_toSet (by simpa using hS)

theorem binary_ratio_eq (hn : 1 ≤ n) (hj : j < firstOmitted n) (x : ℝ) :
    binaryRow hn (j,x) {true} / binaryRow hn origin {true} = signal n j x := by
  rw [binaryRow_origin_eq_dirac_true,show Measure.dirac true {true} = 1 by simp,div_one,binaryRow,
    measure_binary_singleton_eq,segmentWeight,ite_eq_right (not_le.mpr hj)]
  rfl

theorem measure_searchRow_singleton_eq_signal (hn : 1 ≤ n) (h : 0 ∉ S) (hy : y ∈ S)
    (hx : x ∈ ordinarySieve (reveal S a) j) :
    searchRow S hn a j x {y} / searchRow S hn a 0 0 {y} = signal n j x := by
  have hp : 0 < S.card := Finset.card_pos.mpr ⟨y,hy⟩
  rw [searchRow_zero_eq_tokenPrior h,measure_tokenPrior_singleton_eq_inv_card hy]
  change score S hn a j y x / _ = _
  rw [score_eq_signal hn h hy hx.2,ENNReal.mul_div_cancel_right
    (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
    (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hp.ne'))]

theorem signal_le {E : Set Point} (h : origin ∉ E) (hn : 1 ≤ n)
    (hx : x ∈ ordinarySieve E j) (hz : z ∈ ordinarySieve E j)
    (hd : separation E n b (j,x) (j,z) ≤ separation E n b origin (j,x)/2) :
    signal n j z ≤ ENNReal.ofReal (exp (-(n*separation E n b origin (j,x)^2/4))) := by
  rw [separation_eq h hx] at hd ⊢
  rw [separation,project_eq_stretch_mul hx,project_eq_stretch_mul hz] at hd
  exact ordinary_neighbor_le (zero_le_one.trans hn) hd

theorem measure_searchRow_coe_eq_signal (hn : 1 ≤ n) (hS : S.Nonempty) (h : 0 ∉ S)
    (hx : x ∈ ordinarySieve (reveal S a) j) :
    searchRow S hn a j x (S : Set ℕ) = signal n j x := by
  rw [searchRow_eq,ite_eq_right hx.2,add_apply,smul_apply,smul_apply,
    token_support hS,Measure.dirac_apply' _ S.measurableSet,indicator_of_notMem h]
  simp

theorem binary_accept_eq (hn : 1 ≤ n) (hj : j < firstOmitted n) (x : ℝ) :
    binaryRow hn (j,x) {true} = signal n j x := by
  rw [binaryRow,measure_binary_singleton_eq,segmentWeight,ite_eq_right (not_le.mpr hj)]
  rfl

theorem constant_moments_eq {Y : Type*} [MeasurableSpace Y] {P : Measure Y}
    [IsProbabilityMeasure P] {f : Y → ℝ} {c : ℝ} (hf : ∀ᵐ y ∂P, f y = c) :
    (∫ y, f y ∂P) = c ∧ (∫ y, (f y - ∫ t, f t ∂P)^2 ∂P) = 0 := by
  have he : (∫ y, f y ∂P) = c :=
    (integral_congr_ae (show f =ᵐ[P] fun _ => c from hf)).trans (by simp)
  refine ⟨he,?_⟩
  rw [he]
  exact integral_eq_zero_of_ae (hf.mono fun y hy => by simp [hy])

end NonparametricBayes.SieveCoverage
