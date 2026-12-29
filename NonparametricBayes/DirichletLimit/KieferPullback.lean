/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.GridProjection

/-! # Independent enlargement of the Kiefer space
Ray and van der Vaart, EJS 15 (2021), Theorem 3, pp. 2228–2229. Transport the whole time process, preserving the cross-row covariance.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'}
    {K : UnitTime × ℝ≥0 → Ω → ℝ}

theorem ContinuousKiefer.pull (h : ContinuousKiefer P K) {Z : Ω' → Ω}
    (hz : MeasurePreserving Z Q P) :
    ContinuousKiefer Q (fun i ω => K i (Z ω)) := by
  obtain ⟨hm,hc,he,ht,hg,h₀,hcov⟩ := h
  refine ⟨fun i => (hm i).comp hz.measurable,fun ω => hc (Z ω),fun ω => he (Z ω),
    fun ω => ht (Z ω),?_,?_,?_⟩
  · constructor
    intro s
    let R := fun ω => s.restrict (fun i => K i ω)
    have hr : Measurable R := Measurable.of_eval fun i => hm _
    refine ⟨(hr.comp hz.measurable).aemeasurable,?_⟩
    change IsGaussian (Q.map (R ∘ Z))
    rw [← Measure.map_map hr hz.measurable,hz.map_eq]
    exact (hg.hasGaussianLaw s).isGaussian_map
  · intro i
    have h := integral_map (μ := Q) hz.measurable.aemeasurable
      (hm i).aestronglyMeasurable
    rw [hz.map_eq] at h
    exact h.symm.trans (h₀ i)
  intro i j
  rw [← covariance_map_fun (hm _).aestronglyMeasurable (hm _).aestronglyMeasurable
    hz.measurable.aemeasurable,hz.map_eq,hcov]

def bridge (K : UnitTime × ℝ≥0 → Ω → ℝ) (n : ℕ) (t : UnitTime) (ω : Ω) :=
  (√(n:ℝ))⁻¹*K (t,n) ω

def BrownianBridge (P : Measure Ω) (B : UnitTime → Ω → ℝ) : Prop :=
  (∀ t, Measurable (B t)) ∧ (∀ ω, Continuous fun t => B t ω) ∧
  (∀ ω, B 0 ω = 0 ∧ B 1 ω = 0) ∧ IsGaussianProcess B P ∧
  (∀ t, P[B t] = 0) ∧ ∀ s t, cov[B s,B t;P] = kernel s t

theorem ContinuousKiefer.brownianBridge_bridge (h : ContinuousKiefer P K) {n : ℕ} (hn : 0 < n) :
    BrownianBridge P (KieferCoupling.bridge K n) := by
  obtain ⟨hm,hc,he,_,hg,h₀,hcov⟩ := h
  refine ⟨fun t => (hm _).const_mul _,fun ω => ?_,fun ω => ?_,?_,fun t => ?_,fun s t => ?_⟩
  · exact continuous_const.mul ((hc ω).comp (continuous_id.prodMk continuous_const))
  · simp only [KieferCoupling.bridge,(he ω n).1,(he ω n).2,mul_zero,and_self]
  · exact (hg.comp_right (fun t : UnitTime => (t,(n:ℝ≥0)))).smul (fun _ => (√(n:ℝ))⁻¹)
  · unfold KieferCoupling.bridge
    rw [integral_const_mul,h₀,mul_zero]
  unfold KieferCoupling.bridge
  rw [covariance_const_mul_left,covariance_const_mul_right,hcov,min_self,NNReal.coe_natCast,
    ← mul_assoc,← sq,inv_pow,sq_sqrt (by positivity),mul_comm (kernel _ _),
    inv_mul_cancel_left₀ (by positivity : (n:ℝ) ≠ 0)]

end NonparametricBayes.KieferCoupling
