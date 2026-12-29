/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.RowMaximum

/-! # Measurable witnesses for uniform empirical errors
Ray and van der Vaart, EJS 15 (2021), Theorem 1, p. 2225 and Lemma 2, p. 2232. Arbitrary arrays and nonmeasurable class suprema.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LaplaceTransform

open BridgeLimit
open scoped Topology

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {μ : Measure Ω} {P : Measure X} {G : X → ℝ} {F : Set (X → ℝ)}
    {Z : ℕ → Ω → X}

/-- The class `F` satisfies the uniform strong law along `Z`: the errors of the sample means are
bounded by one measurable sequence that tends to zero almost surely. -/
def UniformLaw (μ : Measure Ω) (P : Measure X) (Z : ℕ → Ω → X) (F : Set (X → ℝ)) : Prop :=
  ∃ d : ℕ → Ω → ℝ≥0∞, (∀ n, Measurable (d n)) ∧
    (∀ n ω, ∀ f ∈ F,
      ENNReal.ofReal |empirical f (row Z n ω) - ∫ z, f z ∂P| ≤ d n ω) ∧
    ∀ᵐ ω ∂μ, Tendsto (fun n => d n ω) atTop (𝓝 0)

def clippedClass (k : ℕ) (F : Set (X → ℝ)) := (fun f => clipped k ∘ f) '' F
/-- The class of squares of the functions in `F`. -/
def squares (F : Set (X → ℝ)) := (fun f z => f z ^ 2) '' F

theorem clipped_integrable (hf : Measurable G) (hi : Integrable G P) (k : ℕ) :
    Integrable (clipped k ∘ G) P := by
  have hc : LipschitzWith 1 (clipped k) := by
    rw [lipschitzWith_iff_dist_le_mul]
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using abs_clipped_le_abs_sub k
  refine hi.abs.mono' (hc.continuous.measurable.comp hf).aestronglyMeasurable ?_
  filter_upwards with z
  simpa only [Function.comp_apply,Real.norm_eq_abs,clipped_zero,sub_zero] using
    abs_clipped_le_abs_sub k (G z) 0

theorem tendsto_infimum {u : ℕ → ℕ → ℝ≥0∞} {v : ℕ → ℝ≥0∞}
    (hu : ∀ k, Tendsto (u k) atTop (𝓝 (v k))) (hv : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun n => ⨅ k, u k n) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun b hb => .of_forall fun _ => (not_lt_of_ge bot_le hb).elim,?_⟩
  intro b hb
  obtain ⟨k,hk⟩ := (hv.eventually (gt_mem_nhds hb)).exists
  filter_upwards [(hu k).eventually (gt_mem_nhds hk)] with n hn
  exact lt_of_le_of_lt (iInf_le _ k) hn

theorem uniformLaw_squares (hme : ∀ i, MeasurePreserving (Z i) μ P) (hind : iIndepFun Z μ)
    (hm : Measurable G) (hi : Integrable (fun z => G z ^ 2) P)
    (hf : ∀ f ∈ F, Measurable f) (hi' : ∀ f ∈ F, Integrable f P)
    (hg : ∀ f ∈ F, ∀ z, |f z| ≤ G z)
    (hc : ∀ k, UniformLaw μ P Z (clippedClass k F)) :
    UniformLaw μ P Z (squares F) := by
  unfold UniformLaw at hc
  choose d hd hu hv using hc
  let b := fun k => ∫ z, excess k (G z) ∂P
  let e := fun k n ω => empirical (excess k ∘ G) (row Z n ω)
  let cost := fun k n ω => ENNReal.ofReal (2*width k)*d k n ω + ENNReal.ofReal (e k n ω+b k)
  have hem (k n : ℕ) : Measurable (e k n) :=
    row_measurable (fun i => (hme i).measurable) (excess_measurable hm _) _
  refine ⟨fun n ω => ⨅ k, cost k n ω,fun n => Measurable.iInf fun k =>
    (measurable_const.mul (hd k n)).add ((hem k n).add measurable_const).ennreal_ofReal,?_,?_⟩
  · rintro n ω _ ⟨f,hf',rfl⟩
    refine le_iInf fun k => ?_
    have h := square_error_le hm hi (hf f hf') (hg f hf') (row Z n ω) k
      (clipped_integrable (hf f hf') (hi' f hf') k)
    rw [add_assoc] at h
    refine (ENNReal.ofReal_le_ofReal h).trans (ENNReal.ofReal_add_le.trans ?_)
    rw [ENNReal.ofReal_mul (by have := width_pos k;positivity : 0 ≤ 2*width k)]
    exact add_le_add (mul_le_mul_right (hu k n ω (clipped k ∘ f) ⟨f,hf',rfl⟩) _) le_rfl
  filter_upwards [ae_all_iff.mpr hv,ae_all_iff.mpr fun k => ae_tendsto_empirical hme hind
    (excess_measurable hm k) (excess_integrable hm hi k)] with ω h₁ h₂
  refine tendsto_infimum (u := fun k n => cost k n ω)
    (v := fun k => ENNReal.ofReal (b k+b k)) (fun k => ?_) ?_
  · have ht := (ENNReal.Tendsto.const_mul (h₁ k) (Or.inr ENNReal.ofReal_ne_top)
      (a := ENNReal.ofReal (2*width k))).add (ENNReal.tendsto_ofReal ((h₂ k).add_const (b k)))
    rw [mul_zero,zero_add] at ht
    exact ht
  have h := tendsto_integral_excess hm hi
  simpa only [b,zero_add,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (h.add h)

end NonparametricBayes.LaplaceTransform
