/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.RampLaw
public import NonparametricBayes.PolyaTree.PrimitiveTests

/-! # Continuous primitives of centered distribution functions
Castillo (2017), Theorem 2, p. 2079. The identity is pointwise
including both endpoints. Only absence of atoms at the point
of evaluation and the weighted support condition enter.
-/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Finset
open scoped unitInterval Topology
namespace NonparametricBayes

def intervalCdf (Q : Measure I) (x : I) := Q.real (Iic x)

def signedCells (r : ℝ) (Q R : Measure I) (l : List Bool) :=
  r*(binaryMass (Q.map dyadicCode) l-binaryMass (R.map dyadicCode) l)

def cdfFluctuation (r : ℝ) (Q R : Measure I) (x : I) :=
  r*(intervalCdf Q x-intervalCdf R x)

theorem signedCells_haar (r : ℝ) (Q R : Measure I) (l : List Bool) :
    haarMass (signedCells r Q R) l =
      r*(haarMass (binaryMass (Q.map dyadicCode)) l -
        haarMass (binaryMass (R.map dyadicCode)) l) := by
  unfold haarMass signedCells
  ring

theorem signedCells_level (r : ℝ) (Q R : Measure I) (j : ℕ) (x : I) :
    levelIntegral (signedCells r Q R) j x =
      r*(levelIntegral (binaryMass (Q.map dyadicCode)) j x -
        levelIntegral (binaryMass (R.map dyadicCode)) j x) := by
  unfold levelIntegral signedCells
  rw [← sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem map_dyadic_probability (Q : Measure I) [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (Q.map dyadicCode) :=
  ⟨by rw [Measure.map_apply dyadicCode_embedding.measurable .univ,preimage_univ,measure_univ]⟩

attribute [local instance] map_dyadic_probability

variable {r : ℝ} {Q R : Measure I} [IsProbabilityMeasure Q] [IsProbabilityMeasure R]

theorem signedCells_add (r : ℝ) (Q R : Measure I) [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (l : List Bool) :
    signedCells r Q R (false::l)+signedCells r Q R (true::l) = signedCells r Q R l := by
  unfold signedCells
  rw [← mul_add,sub_add_sub_comm,binaryMass_add,binaryMass_add]

theorem cdfFluctuation_eq (h : WeightedNull primitiveWeight (haarMass (signedCells r Q R)))
    (x : I) (hq : Q {x} = 0) (hr : R {x} = 0) :
    cdfFluctuation r Q R x = haarPrimitive (haarMass (signedCells r Q R)) x := by
  have ht := h.primitive_limit (signedCells_add r Q R) x
  have he : signedCells r Q R [] = 0 := by
    rw [signedCells,(binaryMass_flow _).1,(binaryMass_flow _).1,sub_self,mul_zero]
  simp_rw [signedCells_level,he,zero_mul,zero_add] at ht
  exact tendsto_nhds_unique
    (((levelIntegral_cdf Q x hq).sub (levelIntegral_cdf R x hr)).const_mul r) ht

theorem cdfFluctuation_primitive (h : WeightedNull primitiveWeight (haarMass (signedCells r Q R)))
    (hq : Q ≪ volume) (hr : R ≪ volume) :
    cdfFluctuation r Q R = haarPrimitive (haarMass (signedCells r Q R)) :=
  funext fun x => cdfFluctuation_eq h x (hq (measure_singleton x)) (hr (measure_singleton x))

end NonparametricBayes
