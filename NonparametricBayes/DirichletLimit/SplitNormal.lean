/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.GaussianHalf
public import NonparametricBayes.Dirichlet.GammaRestore

/-! # A symmetric beta share coupled to a standard normal
Ray and van der Vaart, EJS 15 (2021), Theorems 2–3, pp. 2228–2229. The independent radius has one more degree of freedom than the block size.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

theorem map_fst_eq_gammaCell {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) :
    ((betaMeasure a b).prod (gammaCell (a+b))).map (fun z => z.1*z.2) = gammaCell a := by
  let s : Fin 2 → ℝ≥0 := ![a,b]
  have hh : ∑ i, s i = a+b := by simp [s,Fin.sum_univ_two]
  have h := map_dirichletLaw_eq_betaMeasure s 0 ha hb hh
  change (dirichletLaw s).map (fun p => p 0) = betaMeasure a b at h
  have hq := (measurePreserving_eval (fun i => gammaCell (s i)) 0).map_eq
  rw [← map_restoreMass_eq_pi_gammaCell,hh,
      Measure.map_map (measurable_pi_apply _) measurable_restoreMass] at hq
  let f := fun x : Fin 2 → ℝ => x 0
  have hm : Measurable f := measurable_pi_apply 0
  have he := Measure.map_prod_map (dirichletLaw s) (gammaCell (a+b)) hm measurable_id
  rw [Measure.map_id] at he
  rw [← h,he,Measure.map_map (by fun_prop) (hm.prodMap measurable_id)]
  exact hq

def splitLaw (a : ℝ≥0) := (betaMeasure a a).prod (gammaCell (half+a))
def normal (z : ℝ × ℝ) := splitSign z.1 * radius z.2

theorem normal_measurable : Measurable normal := by unfold normal splitSign radius;fun_prop

theorem map_sq_normal_eq_gammaCell {a : ℝ≥0} (ha : 0 < a) :
    (splitLaw a).map (fun z => normal z ^ 2/2) = gammaCell half := by
  have := isProbabilityMeasureBeta (show 0 < (a:ℝ) from ha) (show 0 < (a:ℝ) from ha)
  let f := fun x => splitSign x ^ 2
  have hm : Measurable f := by unfold f splitSign;fun_prop
  have he := Measure.map_prod_map (betaMeasure a a) (gammaCell (half+a)) hm measurable_id
  rw [Measure.map_id,show (betaMeasure a a).map f = _ from map_sq_splitSign_eq_betaMeasure_half ha]
      at he
  rw [← map_fst_eq_gammaCell half_pos ha,he,
      Measure.map_map (by fun_prop) (hm.prodMap measurable_id)]
  refine Measure.map_congr ?_
  unfold splitLaw
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (gammaCell_support (half+a))] with z hz
  change (splitSign z.1 * √(2*z.2))^2 / 2 = splitSign z.1^2*z.2
  rw [mul_pow,sq_sqrt (mul_nonneg (by norm_num) hz.1)]
  ring

theorem map_normal_eq_gaussianReal_zero {a : ℝ≥0} (ha : 0 < a) :
    (splitLaw a).map normal = gaussianReal 0 1 := by
  apply symmetric_normal_eq
  · let f := fun x : ℝ => 1-x
    have hm : Measurable f := by unfold f;fun_prop
    have he := Measure.map_prod_map (betaMeasure a a) (gammaCell (half+a)) hm measurable_id
    rw [Measure.map_id,show (betaMeasure a a).map f = _ from map_one_sub_eq_betaMeasure ha ha] at he
    have hh := congrArg (fun μ : Measure (ℝ × ℝ) => μ.map normal) he
    rw [Measure.map_map normal_measurable (hm.prodMap measurable_id)] at hh
    rw [Measure.map_map (by fun_prop) normal_measurable]
    refine Eq.trans ?_ hh.symm
    apply congrArg (fun F => (splitLaw a).map F)
    funext z
    simp only [normal,splitSign,Function.comp_apply,Prod.map_fst,Prod.map_snd,id_eq,f]
    ring
  rw [Measure.map_map (by fun_prop) normal_measurable]
  exact map_sq_normal_eq_gammaCell ha

end NonparametricBayes.KieferCoupling
