/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.BridgeCovariance

/-! # Continuous realization of the P-Brownian bridge
Castillo (2017), Theorem 2, p. 2079. Use a single probability
space for all evaluations. The law is specified through every
finite contrast and has integrable continuous-path tests.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped unitInterval Topology
namespace NonparametricBayes

attribute [local instance] isProbabilityMeasure_normalRows

/-- The process `bridgeCdf P` is a Brownian bridge of `P`: it is almost surely continuous, and its
finite linear combinations are centered normal with the bridge covariance. -/
def IntervalBridgeLaw (P : Measure I) :=
  (∀ᵐ z ∂normalRows (List Bool), Continuous (bridgeCdf P z)) ∧
  (∀ x : I, AEMeasurable (fun z => bridgeCdf P z x) (normalRows (List Bool))) ∧
  (∀ T, ContinuousTest T →
    Integrable (fun z => T (bridgeCdf P z)) (normalRows (List Bool))) ∧
  ∀ (m : ℕ) (x : Fin m → I) (w : Fin m → ℝ) (t : ℝ),
    charFun ((normalRows (List Bool)).map (fun z => ∑ i, w i*bridgeCdf P z (x i))) t =
      Complex.exp (-((↑(∑ i, ∑ j, w i*w j*haarBridgeKernel P (x i) (x j)) : ℂ)*t^2/2))

variable {P : Measure I}

theorem BridgeSupported.test_integrable (hs : BridgeSupported P)
    {T : (I → ℝ) → ℝ} (ht : ContinuousTest T) :
    Integrable (fun z => T (bridgeCdf P z)) (normalRows (List Bool)) := by
  have hi := (ht.weightedTest_primitiveWeight.integrable primitiveWeight_pos
    (measurable_bridgeHaar (P.map dyadicCode)) hs).mul_const primitiveConstant
  refine hi.congr (ae_of_all _ fun z => ?_)
  change T (bridgeCdf P z) / primitiveConstant * primitiveConstant = _
  exact div_mul_cancel₀ _ primitiveConstant_pos.ne'

theorem BridgeSupported.aemeasurable_bridgeCdf (hs : BridgeSupported P) (x : I) :
    AEMeasurable (fun z => bridgeCdf P z x) (normalRows (List Bool)) := by
  let Q := P.map dyadicCode
  let F := fun j z => levelIntegral (bridgeMass Q z) j x
  have hm (j : ℕ) : Measurable (F j) := Finset.measurable_sum _ fun l _ =>
    (measurable_bridgeMass Q l).mul measurable_const
  refine (aestronglyMeasurable_of_tendsto_ae atTop
    (fun j => (hm j).aestronglyMeasurable) ?_).aemeasurable
  filter_upwards [hs] with z hz
  have ht := WeightedNull.tendsto_levelIntegral (q := bridgeMass Q z) hz (bridgeMass_add Q z) x
  rw [bridgeMass,zero_mul,zero_add] at ht
  exact ht

theorem BridgeSupported.intervalBridgeLaw_law [IsProbabilityMeasure P] (hs : BridgeSupported P)
    (hp : P ≪ volume) : IntervalBridgeLaw P :=
  ⟨hs.continuous,hs.aemeasurable_bridgeCdf,fun _ => hs.test_integrable,fun _ => hs.brownian_eq hp⟩

end NonparametricBayes
