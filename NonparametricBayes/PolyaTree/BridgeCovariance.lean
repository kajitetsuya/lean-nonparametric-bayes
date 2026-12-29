/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.ContinuousBridge
public import NonparametricBayes.PolyaTree.IntervalCdf

/-! # Brownian bridge covariance on the interval
Castillo (2017), Theorem 2, p. 2079. The characteristic
function at every finite evaluation contrast has quadratic
form with entries F(min(s,t)) − F(s)F(t).
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped unitInterval NNReal
namespace NonparametricBayes

variable {J : Type*} [Fintype J] {P : Measure I} [IsProbabilityMeasure P]

def haarBridgeKernel (P : Measure I) (x y : I) :=
  intervalCdf P (min x y) - intervalCdf P x*intervalCdf P y

theorem bridgeQuadratic_eq_sum (P : Measure I) [IsProbabilityMeasure P]
    (x : J → I) (w : J → ℝ) :
    bridgeQuadratic P x w =
      ∑ i, ∑ j, w i*w j*haarBridgeKernel P (x i) (x j) := by
  let F := fun i => (Iic (x i)).indicator (1 : I → ℝ)
  have hi (i) : Integrable (fun y => w i*F i y) P :=
    ((integrable_const _).indicator measurableSet_Iic).const_mul _
  have he : (∫ y, stepContrast x w y ∂P) = ∑ i, w i*intervalCdf P (x i) := by
    unfold stepContrast
    rw [integral_finsetSum _ (fun i _ => hi i)]
    exact sum_congr rfl fun i _ => by
      rw [integral_const_mul,integral_indicator_one measurableSet_Iic,intervalCdf]
  let H := fun i j => (Iic (min (x i) (x j))).indicator (1 : I → ℝ)
  have hh (i j) : Integrable (fun y => w i*w j*H i j y) P :=
    ((integrable_const _).indicator measurableSet_Iic).const_mul _
  have hm (y : I) : (stepContrast x w y)^2 = ∑ i, ∑ j, w i*w j*H i j y := by
    rw [sq,stepContrast,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : y ≤ x i <;> by_cases h' : y ≤ x j <;>
      simp [H,indicator,Set.mem_Iic,h,h']
  have hs : (∫ y, (stepContrast x w y)^2 ∂P) =
      ∑ i, ∑ j, w i*w j*intervalCdf P (min (x i) (x j)) := by
    simp_rw [hm]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hh i j))]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => hh i j)]
    exact sum_congr rfl fun j _ => by
      rw [integral_const_mul]
      exact congrArg _ (integral_indicator_one measurableSet_Iic)
  rw [bridgeQuadratic,he,hs,sq,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by rw [haarBridgeKernel];ring

theorem bridgeSupported_of_regular {a : ℕ → ℝ≥0} {b d c C : ℝ}
    (h : ProcessRegular (P.map dyadicCode) a b d c C)
    (hb : b ∈ Ioo (0:ℝ) 1) (hd : d ∈ Ioo (0:ℝ) 1) (hc : 0 < c) (hC : 0 ≤ C) :
    BridgeSupported P := by
  have := isProbabilityMeasure_map_dyadicCode P
  exact (h.support_laws hb hd hc hC primitiveWeight_pos weightedNull_primitiveWeight
    (n := 1) zero_lt_one).2

theorem BridgeSupported.brownian_eq (h : BridgeSupported P) (hp : P ≪ volume)
    (x : J → I) (w : J → ℝ) (t : ℝ) :
    charFun ((normalRows (List Bool)).map (fun z => ∑ i, w i*bridgeCdf P z (x i))) t =
      Complex.exp (-((↑(∑ i, ∑ j, w i*w j*haarBridgeKernel P (x i) (x j)) : ℂ)*t^2/2)) := by
  rw [h.contrast_eq hp,bridgeQuadratic_eq_sum]

end NonparametricBayes
