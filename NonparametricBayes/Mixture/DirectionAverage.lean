/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.ShiftEnvelope

/-! # Integrating a directional Taylor expansion
GV (2017), (9.9) and Lemma 9.10, pp. 241–243. The error
envelope is integrable under the direction law. We need no
smoothness of the coefficients as functions of the base point.
-/
@[expose] public section
open MeasureTheory Real
namespace NonparametricBayes
variable {X : Type*} [MeasurableSpace X] [AddCommGroup X] [SMul ℝ X]
    {ν : Measure X} {p L : X → ℝ} {m : ℕ} {β δ : ℝ}

def DirectionalTaylor (ν : Measure X) (p L : X → ℝ) (m : ℕ) (β δ : ℝ) : Prop :=
  ∃ W : X → ℝ, Integrable W ν ∧ (∀ z, 0 ≤ W z) ∧
  ∀ x, 0 < p x → ∃ a : Fin (m+1) → X → ℝ, (∀ i, Integrable (a i) ν) ∧
    (∀ z, a 0 z = p x) ∧ ∀ t : ℝ, |t| ≤ δ →
      ∀ᵐ z ∂ν, |p (x+t • z)-∑ j, a j z*t^j.val| ≤ |t|^β*L x*W z

theorem DirectionalTaylor.exists_average [IsProbabilityMeasure ν]
    (h : DirectionalTaylor ν p L m β δ) (hp : Measurable p)
    [MeasurableAdd₂ X] [MeasurableConstSMul ℝ X] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, 0 < p x → ∃ a : Fin (m+1) → ℝ, a 0 = p x ∧
      ∀ t : ℝ, |t| ≤ δ →
        |shiftAverage ν (fun z => t • z) p x-∑ j, a j*t^j.val| ≤ C*|t|^β*L x := by
  obtain ⟨W,hW,hn,h⟩ := h
  refine ⟨∫ z, W z ∂ν,integral_nonneg hn,?_⟩
  intro x hx
  obtain ⟨a,ha,h₀,he⟩ := h x hx
  refine ⟨fun j => ∫ z, a j z ∂ν,by simp [h₀],?_⟩
  intro t ht
  let f := fun z => ∑ j, a j z*t^j.val
  have hi (j : Fin (m+1)) := (ha j).mul_const (t^j.val)
  have hf : Integrable f ν := integrable_finsetSum _ fun j _ => hi j
  have hf' : (∫ z, f z ∂ν) = ∑ j, (∫ z, a j z ∂ν)*t^j.val := by
    unfold f
    rw [integral_finsetSum _ fun j _ => hi j]
    simp only [integral_mul_const]
  have hm : Measurable (fun z => p (x+t • z)) := hp.comp (measurable_const.add
    (measurable_const_smul t))
  have hg := (hW.const_mul (|t|^β*L x)).mono'
    (hm.aestronglyMeasurable.sub hf.aestronglyMeasurable)
    (show ∀ᵐ z ∂ν, ‖p (x+t • z)-f z‖ ≤ |t|^β*L x*W z by
      simpa only [Real.norm_eq_abs,f] using he t ht)
  have hj : Integrable (fun z => p (x+t • z)) ν :=
    (hg.add hf).congr (ae_of_all _ fun _ => sub_add_cancel _ _)
  rw [shiftAverage,← hf',← integral_sub hj hf]
  refine abs_integral_le_integral_abs.trans ((integral_mono_ae hg.abs
    (hW.const_mul _) (he t ht)).trans_eq ?_)
  rw [integral_const_mul]
  ring

end NonparametricBayes
