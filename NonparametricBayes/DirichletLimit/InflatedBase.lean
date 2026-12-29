/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.NestedObstruction
public import Mathlib.Probability.Moments.Variance

/-! # An extra factor in the updated base destroys the bridge scale
GV (2017), Theorem 12.5, p. 366. Even for different posterior draws on
each row the square-root fluctuations vanish when the updated
base has mass at least n squared.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.BridgeLimit

open scoped Topology
variable {X Y Ω : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : Measure Y} [IsFiniteMeasure α]
    {Q : Measure (ProbabilityMeasure Y)} [IsProbabilityMeasure Q]
    {S : Set Y} {n : ℕ} {ε : ℝ}

def evaluate (S : Set Y) (q : ProbabilityMeasure Y) := (q : Measure Y).real S

theorem measurable_evaluate (hs : MeasurableSet S) : Measurable (evaluate S) :=
  ((Measure.measurable_coe hs).comp measurable_subtypeVal).ennreal_toReal

theorem inflated_tail_le (hq : IsDirichletProcess α Q) (hs : MeasurableSet S) (hn : 0 < n)
    (hm : (n:ℝ)^2 ≤ α.real univ) (hε : 0 < ε) :
    Q {p | ε ≤ |√(n:ℝ)*(evaluate S p-α.real S/α.real univ)|} ≤
      ENNReal.ofReal (1/(n*ε^2)) := by
  have hv := hq.covariance_measureReal_eq hs hs
  rw [inter_self,covariance_self (X := fun p : ProbabilityMeasure Y => (p : Measure Y).real S)
    (measurable_evaluate hs).aemeasurable] at hv
  have hi : MemLp (evaluate S) 2 Q := memLp_eval_real _ hs _
  have h := meas_ge_le_variance_div_sq hi (show 0 < ε/√(n:ℝ) by positivity)
  have he : (∫ p, evaluate S p ∂Q) = α.real S/α.real univ := hq.mean_real_eq hs
  rw [he] at h
  refine (measure_mono ?_).trans (h.trans (ENNReal.ofReal_le_ofReal ?_))
  · intro p hp
    change ε ≤ |√(n:ℝ)*(evaluate S p-α.real S/α.real univ)| at hp
    rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)] at hp
    exact (div_le_iff₀ (by positivity : 0 < √(n:ℝ))).mpr (by linarith)
  have h₁ : variance (evaluate S) Q ≤ 1/(n:ℝ)^2 := by
    have ht : 0 < α.real univ+1 := by linarith [sq_nonneg (n:ℝ)]
    unfold evaluate
    rw [hv,div_le_div_iff₀ ht (by positivity)]
    let t := α.real S/α.real univ
    have hh : t-t*t ≤ 1 := by nlinarith [sq_nonneg (t-1/2)]
    linarith [mul_le_mul_of_nonneg_right hh (sq_nonneg (n:ℝ))]
  refine (div_le_div_of_nonneg_right h₁ (sq_nonneg _)).trans_eq ?_
  rw [div_pow,sq_sqrt (by positivity)]
  field_simp

theorem inflated_joint_le {Z : Ω → X} {F : Ω → ProbabilityMeasure Y}
    {R : Kernel X (ProbabilityMeasure Y)} [IsMarkovKernel R]
    {a : X → Measure Y} [∀ x, IsFiniteMeasure (a x)]
    (h : Conditional P Z F R) (hz : Measurable Z) (hf : Measurable F)
    (hs : MeasurableSet S) {m : X → ℝ} (he : Measurable m)
    (hQ : ∀ x, IsDirichletProcess (a x) (R x))
    (hm : ∀ x, (n:ℝ)^2 ≤ (a x).real univ) (hb : ∀ x, m x = (a x).real S/(a x).real univ)
    (hn : 0 < n) (hε : 0 < ε) :
    P {ω | ε ≤ |√(n:ℝ)*(evaluate S (F ω)-m (Z ω))|} ≤ ENNReal.ofReal (1/(n*ε^2)) := by
  let E := {z : X × ProbabilityMeasure Y | ε ≤ |√(n:ℝ)*(evaluate S z.2-m z.1)|}
  have hE : MeasurableSet E := by
    have hg := measurable_evaluate hs
    unfold E;exact measurableSet_le measurable_const (by fun_prop)
  have hx : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hz.aemeasurable).mpr inferInstance
  change P ((fun ω => (Z ω,F ω)) ⁻¹' E) ≤ _
  unfold Conditional at h
  rw [← Measure.map_apply (hz.prodMk hf) hE,h,Measure.compProd_apply hE]
  refine le_trans (b := ∫⁻ _x, ENNReal.ofReal (1/(n*ε^2)) ∂P.map Z)
    (lintegral_mono fun x => ?_) (by simp)
  change R x {q | ε ≤ |√(n:ℝ)*(evaluate S q-m x)|} ≤ _
  rw [hb]
  exact inflated_tail_le (hQ x) hs hn (hm x) hε

end NonparametricBayes.BridgeLimit
