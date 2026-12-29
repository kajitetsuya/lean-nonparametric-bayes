/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.IntervalCdf
public import NonparametricBayes.PolyaTree.CdfSampling

/-! # Translation of continuous CDF laws by a discontinuous center
Castillo (2017), Theorem 2, p. 2079, second conclusion. Tests
act on functions with the uniform metric. A bounded Lipschitz
test on bounded paths extends by zero on unbounded paths,
since a finite uniform shift preserves boundedness.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped unitInterval Real Topology
namespace NonparametricBayes

def UniformTest (T : (I → ℝ) → ℝ) :=
  (∀ f, |T f| ≤ 1) ∧ ∀ f g, ∀ ε : ℝ, 0 < ε →
    (∀ x, |f x-g x| ≤ ε) → |T f-T g| ≤ ε

theorem UniformTest.restrict {T : (I → ℝ) → ℝ} (ht : UniformTest T) : ContinuousTest T :=
  ⟨fun f _ => ht.1 f,fun f g _ _ => ht.2 f g⟩

theorem UniformTest.continuousTest_shift {T : (I → ℝ) → ℝ} (ht : UniformTest T) (g : I → ℝ) :
    ContinuousTest (fun f => T (f+g)) := by
  refine ⟨fun _ _ => ht.1 _,?_⟩
  intro f h _ _ ε he hh
  exact ht.2 _ _ ε he fun x => by simpa only [Pi.add_apply,add_sub_add_right_eq_sub] using hh x

variable {D : Measure IntervalLaw} [IsProbabilityMeasure D] {n : ℕ} {T : (I → ℝ) → ℝ}

theorem CdfSupported.test_integrable (h : CdfSupported n D) (ht : ContinuousTest T) :
    Integrable (fun q => T (cdfDraw n D q)) D := by
  let Y := fun q => posteriorField n (D.map toPaths) (toPaths q)
  have hm (l) : Measurable (fun q => Y q l) :=
    (measurable_posteriorField n (D.map toPaths) l).comp measurable_toPaths
  have hy : ∀ᵐ q ∂D, WeightedNull primitiveWeight (Y q) :=
    ae_of_ae_map measurable_toPaths.aemeasurable h.2
  have hi :=
      (ht.weightedTest_primitiveWeight.integrable primitiveWeight_pos hm hy).mul_const
        primitiveConstant
  refine hi.congr ?_
  filter_upwards [h.ae_cdfDraw_eq_haarPrimitive] with q hq
  change T (haarPrimitive (Y q))/primitiveConstant*primitiveConstant = T (cdfDraw n D q)
  rw [hq,div_mul_cancel₀ _ primitiveConstant_pos.ne']

def empiricalCdfDraw (x : Fin n → I) (q : IntervalLaw) (t : I) :=
  √(n:ℝ)*(intervalCdf (q : Measure I) t-empiricalCdf x t)

theorem empiricalCdfDraw_eq (x : Fin n → I) (D : Measure IntervalLaw) (q : IntervalLaw) :
    empiricalCdfDraw x q = cdfDraw n D q +
      (fun t => √(n:ℝ)*(intervalCdf (intervalPredictive D) t-empiricalCdf x t)) := by
  funext t
  rw [empiricalCdfDraw,Pi.add_apply,cdfDraw,cdfFluctuation]
  ring

theorem CdfSupported.shift_le (h : CdfSupported n D) (ht : UniformTest T)
    {x : Fin n → I} {ε : ℝ} (he : 0 < ε) (hc : CdfCenterClose x D ε) :
    |(∫ q, T (empiricalCdfDraw x q) ∂D) - ∫ q, T (cdfDraw n D q) ∂D| ≤ ε := by
  let g := fun t => √(n:ℝ)*(intervalCdf (intervalPredictive D) t-empiricalCdf x t)
  have hi : Integrable (fun q => T (empiricalCdfDraw x q)) D := by
    simp_rw [fun q => empiricalCdfDraw_eq x D q]
    exact h.test_integrable (ht.continuousTest_shift g)
  have hj := h.test_integrable ht.restrict
  rw [← integral_sub hi hj]
  refine abs_integral_le_integral_abs.trans
    ((integral_mono (hi.sub hj).abs (integrable_const ε) ?_).trans_eq ?_)
  · intro q
    apply ht.2 _ _ ε he
    intro t
    rw [empiricalCdfDraw_eq x D,Pi.add_apply,add_sub_cancel_left,abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hc t
  rw [integral_const,probReal_univ,one_smul]

def empiricalCdfSeparated (P : Measure I) (x : Fin n → I) (D : Measure IntervalLaw) (ε : ℝ) :=
  ∃ T, UniformTest T ∧ ε <
    |(∫ q, T (empiricalCdfDraw x q) ∂D) - ∫ z, T (bridgeCdf P z) ∂normalRows (List Bool)|

theorem CdfSupported.cdfSeparated_shift_separation (h : CdfSupported n D) {P : Measure I}
    {x : Fin n → I} {ε : ℝ} (he : 0 < ε) (hc : CdfCenterClose x D (ε/2))
    (hs : empiricalCdfSeparated P x D ε) : cdfSeparated P n D (ε/2) := by
  obtain ⟨F,hF,hf⟩ := hs
  refine ⟨F,hF.restrict,?_⟩
  linarith [h.shift_le hF (half_pos he) hc,
    abs_sub_le (∫ q, F (empiricalCdfDraw x q) ∂D) (∫ q, F (cdfDraw n D q) ∂D)
      (∫ z, F (bridgeCdf P z) ∂normalRows (List Bool))]

end NonparametricBayes
