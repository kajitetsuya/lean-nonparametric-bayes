/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.SupersmoothFailure
public import NonparametricBayes.GaussianProcess.FieldGaussian

/-! # A missing support qualification for the Hölder statement
GV (2017), Example 11.8, p. 313, Lemma 11.56, p. 343 and
Theorem 11.57(i), p. 345. The spectral measure is finite.
Raywise monotonicity and exponential integrability alone
permit the zero spectrum. Use the constant one target.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Metric
open scoped ENNReal Topology
namespace NonparametricBayes

theorem eventually_unsupported_mixture_lt {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → E} (hx : Measurable X) {w : E} {d : ℝ} (hd : 0 < d)
    [OpensMeasurableSpace E] (h : ∀ᵐ ω ∂P, d ≤ dist (X ω) w)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (t : ℕ → ℝ) :
    ∀ᶠ n in atTop, P.map X (closedBall w (r n)) < ENNReal.ofReal (exp (-(t n))) := by
  filter_upwards [hr.eventually (gt_mem_nhds hd)] with n hn
  rw [Measure.map_apply hx measurableSet_closedBall]
  have he : P (X ⁻¹' closedBall w (r n)) = 0 := by
    have hnull : ∀ᵐ ω ∂P, ω ∉ X ⁻¹' closedBall w (r n) :=
      h.mono fun ω hω hm => hn.not_ge (hω.trans (mem_closedBall.mp hm))
    refine measure_mono_null ?_ (ae_iff.mp hnull)
    intro x hx
    exact not_not_intro hx
  rw [he]
  exact ENNReal.ofReal_pos.mpr (exp_pos _)

theorem zero_spectrum :
    (0 : Measure ℝ) = volume.withDensity (fun _ => ENNReal.ofReal (0:ℝ)) ∧
    (∀ x : ℝ, AntitoneOn (fun a : ℝ => (fun _ : ℝ => (0:ℝ)) (a*x)) (Ioi 0)) ∧
    (∀ c : ℝ, Integrable (fun x : ℝ => exp (c*|x|)) (0 : Measure ℝ)) ∧
    (∀ x y : ℝ, charFun (0 : Measure ℝ) (x-y) = 0) := by
  refine ⟨?_,fun _ _ _ _ _ _ => le_rfl,fun _ => integrable_zero_measure,?_⟩
  · simp
  intro x y
  simp

theorem isGaussianProcess_zero_stationary_field {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    IsGaussianProcess (fun _ : ℝ => fun _ : Ω => (0:ℝ)) P := by
  constructor
  intro I
  constructor
  · exact measurable_const.aemeasurable
  · change IsGaussian (P.map (fun _ => (0 : I → ℝ)))
    rw [Measure.map_const,measure_univ,one_smul]
    infer_instance

def unitTruth : C(Icc (0:ℝ) 1,ℝ) := ContinuousMap.const _ 1

theorem abs_unitTruth_le_dist_rpow (β : ℝ) (x y : Icc (0:ℝ) 1) :
    |unitTruth x-unitTruth y| ≤ dist x y ^ β := by
  simp only [unitTruth,ContinuousMap.const_apply,sub_self,abs_zero]
  exact rpow_nonneg dist_nonneg _

theorem eventually_holder_scale_failure_lt {w : ℕ → ℝ} {B : ℝ}
    (hw : ∀ᶠ n in atTop, 0 ≤ w n ∧ w n ≤ B*powerLogRate (1/4) (1/2) n) :
    ∀ᶠ n in atTop,
      ((expMeasure 1).prod featureLaw).map
        (fun _ => (0 : C(Icc (0:ℝ) 1,ℝ))) (closedBall unitTruth (w n)) <
        ENNReal.ofReal (exp (-(n*(w n)^2))) := by
  have hz := (tendsto_powerLogRate (by norm_num : (1:ℝ)/1024 < 1/4) (1/2)).const_mul B
  rw [mul_zero] at hz
  have ht : Tendsto w atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
      (hw.mono fun _ h => h.1) (hw.mono fun _ h => h.2)
  refine eventually_unsupported_mixture_lt measurable_const zero_lt_one (ae_of_all _ fun _ => ?_) ht
      _
  let x : Icc (0:ℝ) 1 := ⟨0,le_rfl,zero_le_one⟩
  refine le_trans ?_ (ContinuousMap.dist_apply_le_dist x)
  simp [unitTruth]

end NonparametricBayes
