/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.RampContrasts
public import NonparametricBayes.PolyaTree.CdfComparison

/-! # Characteristic functions of integrated bridge evaluations
Castillo (2017), Theorem 2, p. 2079. Every linear combination
of finitely many evaluations is centered Gaussian with variance
given by the corresponding combination of indicators under P.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped unitInterval Topology
namespace NonparametricBayes

theorem tendsto_charFun_map {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (hm : ∀ j, Measurable (X j))
    (ht : ∀ᵐ z ∂μ, Tendsto (fun j => X j z) atTop (𝓝 (Y z))) (t : ℝ) :
    Tendsto (fun j => charFun (μ.map (X j)) t) atTop (𝓝 (charFun (μ.map Y) t)) := by
  let F := fun r : ℝ => Complex.exp (t*r*Complex.I)
  have hc : Continuous F := by unfold F; fun_prop
  have hy := aestronglyMeasurable_of_tendsto_ae atTop
    (fun j => (hm j).aestronglyMeasurable) ht
  have he (f : Ω → ℝ) (hf : AEMeasurable f μ) :
      charFun (μ.map f) t = ∫ z, F (f z) ∂μ := by
    rw [charFun_apply_real]
    exact integral_map hf hc.measurable.aestronglyMeasurable
  simp_rw [fun j => he _ (hm j).aemeasurable,he _ hy.aemeasurable]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun j => (hc.measurable.comp (hm j)).aestronglyMeasurable) (integrable_const _) ?_
    (ht.mono fun z hz => (hc.tendsto _).comp hz)
  intro j
  refine ae_of_all _ fun z => ?_
  unfold F
  rw [← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I]

variable {J : Type*} [Fintype J]

theorem sum_eq_sum_binaryLevel (x : J → I) (w : J → ℝ) (q : List Bool → ℝ) (j : ℕ) :
    (∑ i, w i*levelIntegral q j (x i)) =
      ∑ l ∈ binaryLevel j, rampContrast x w l*q l := by
  unfold levelIntegral rampContrast
  simp_rw [mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

attribute [local instance] isProbabilityMeasure_normalRows

variable {P : Measure I} [IsProbabilityMeasure P]

def BridgeSupported (P : Measure I) :=
  ∀ᵐ z ∂normalRows (List Bool), WeightedNull primitiveWeight (bridgeHaar (P.map dyadicCode) z)

omit [IsProbabilityMeasure P] in
theorem BridgeSupported.continuous (h : BridgeSupported P) :
    ∀ᵐ z ∂normalRows (List Bool), Continuous (bridgeCdf P z) :=
  h.mono fun _ hz => hz.continuous_primitive

theorem BridgeSupported.contrast_eq (h : BridgeSupported P) (hp : P ≪ volume)
    (x : J → I) (w : J → ℝ) (t : ℝ) :
    charFun ((normalRows (List Bool)).map (fun z => ∑ i, w i*bridgeCdf P z (x i))) t =
      Complex.exp (-((bridgeQuadratic P x w : ℂ)*t^2/2)) := by
  let Q := P.map dyadicCode
  have hQ := isProbabilityMeasure_map_dyadicCode P
  let X := fun j z => ∑ l ∈ binaryLevel j, rampContrast x w l * bridgeMass Q z l
  have hm (j) : Measurable (X j) :=
    Finset.measurable_sum _ fun l _ => measurable_const.mul (measurable_bridgeMass Q l)
  have ht : ∀ᵐ z ∂normalRows (List Bool),
      Tendsto (fun j => X j z) atTop (𝓝 (∑ i, w i*bridgeCdf P z (x i))) := by
    filter_upwards [h] with z hz
    have hv (i) : Tendsto (fun j => levelIntegral (bridgeMass Q z) j (x i)) atTop
        (𝓝 (bridgeCdf P z (x i))) := by
      have hv' :=
          WeightedNull.tendsto_levelIntegral (q := bridgeMass Q z) hz (bridgeMass_add Q z) (x i)
      rw [bridgeMass,zero_mul,zero_add] at hv'
      exact hv'
    exact (tendsto_finsetSum univ fun i _ => (hv i).const_mul (w i)).congr
      (fun j => sum_eq_sum_binaryLevel x w (bridgeMass Q z) j)
  let F := fun v : ℝ => Complex.exp (-((v : ℂ)*t^2/2))
  have hc : Continuous F := by unfold F; fun_prop
  refine tendsto_nhds_unique (tendsto_charFun_map hm ht t)
    (((hc.tendsto _).comp (tendsto_levelVariance hp x w)).congr fun j => ?_)
  exact (bridge_contrasts_charFun_eq Q j (rampContrast x w) t).symm

end NonparametricBayes
