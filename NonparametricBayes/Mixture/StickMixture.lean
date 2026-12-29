/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.AtomicMixture
public import NonparametricBayes.SpeciesSampling.PitmanYorLaw
public import NonparametricBayes.SpeciesSampling.StickSymmetry

/-! # Stick-breaking parameters of a Dirichlet process
Used for Ascolani (2026), arXiv:2606.29109v1, Section 2.1, PDF p. 3–4. The parameter is the sequence of breaks and locations. Almost every parameter gives a probability measure with countably many atoms, and the mass left after `N` sticks is small if `N` is large.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes.StickMixture
open AtomicMixture

variable {E : Type*} [MeasurableSpace E] (m : ℝ≥0) (G : Measure E)

/-- The law of the breaks and the locations of a Dirichlet process with total mass `m` and center `G`. -/
def sticks : Measure (ℕ → ℝ × E) := Measure.infinitePi fun _ => (betaMeasure 1 m).prod G

/-- The random probability measure. -/
def mixing (z : ℕ → ℝ × E) : ProbabilityMeasure E := streamDraw Prod.fst Prod.snd z

/-- The weight of an atom. -/
def weight (z : ℕ → ℝ × E) (n : ℕ) : ℝ := stickWeight (fun i => (z i).1) n

/-- The mass left after the first `n` atoms. -/
def remainder (z : ℕ → ℝ × E) (n : ℕ) : ℝ := stickRemainder (fun i => (z i).1) n

theorem measurable_mixing : Measurable (mixing (E := E)) := measurable_streamDraw measurable_fst measurable_snd

theorem measurable_weight (n : ℕ) : Measurable fun z : ℕ → ℝ × E => weight z n := by
  unfold weight stickWeight stickRemainder
  fun_prop

theorem measurable_remainder (n : ℕ) : Measurable fun z : ℕ → ℝ × E => remainder z n := by
  unfold remainder stickRemainder
  fun_prop

/-- A beta variable is strictly between zero and one. -/
theorem beta_mem (a b : ℝ) : ∀ᵐ x ∂betaMeasure a b, x ∈ Ioo (0 : ℝ) 1 := by
  unfold betaMeasure
  have h₀ : Measurable (betaPDF a b) := (measurable_betaPDFReal a b).ennreal_ofReal
  rw [ae_withDensity_iff h₀]
  refine ae_of_all _ fun x hx => ?_
  by_contra h
  refine hx ?_
  rw [betaPDF_eq,ite_eq_right (show ¬(0 < x ∧ x < 1) from h),ENNReal.ofReal_zero]

variable {m} (hm : 0 < m) [IsProbabilityMeasure G]

/-- The parameters of the process as a case of the Pitman–Yor process. -/
def parameters (hm : 0 < m) : StickParameters := ⟨0,m,⟨le_rfl,zero_lt_one⟩,by simpa using hm⟩

omit [IsProbabilityMeasure G] in
theorem stream_eq : (parameters hm).stream G = sticks m G := by
  unfold StickParameters.stream sticks StickParameters.innovation parameters
  simp

include hm in
theorem isProbabilityMeasure_prod_betaMeasure_one :
    IsProbabilityMeasure ((betaMeasure 1 (m : ℝ)).prod G) := by
  have := isProbabilityMeasureBeta zero_lt_one (NNReal.coe_pos.mpr hm)
  infer_instance

include hm in
theorem isProbabilityMeasure_sticks : IsProbabilityMeasure (sticks m G) := by
  have := isProbabilityMeasure_prod_betaMeasure_one G hm
  unfold sticks
  infer_instance

/-- The conditions that hold for almost every parameter. -/
structure Good (Θ : Set E) (z : ℕ → ℝ × E) : Prop where
  break_mem : ∀ i, (z i).1 ∈ Ioo (0 : ℝ) 1
  location : ∀ i, (z i).2 ∈ Θ
  series : Series (mixing z : Measure E) (weight z) fun i => (z i).2

include hm in
theorem ae_good {Θ : Set E} (hΘ : ∀ᵐ x ∂G, x ∈ Θ) : ∀ᵐ z ∂sticks m G, Good Θ z := by
  have := isProbabilityMeasure_prod_betaMeasure_one G hm
  have h₁ : ∀ᵐ z ∂sticks m G, ∀ i, (z i).1 ∈ Ioo (0 : ℝ) 1 ∧ (z i).2 ∈ Θ := by
    refine ae_all_iff.mpr fun i => ?_
    have h₂ : ∀ᵐ p ∂(betaMeasure 1 (m : ℝ)).prod G, p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Θ := by
      have := isProbabilityMeasureBeta zero_lt_one (NNReal.coe_pos.mpr hm)
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (beta_mem 1 m),Measure.quasiMeasurePreserving_snd.ae hΘ] with p hp hq using ⟨hp,hq⟩
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => (betaMeasure 1 (m : ℝ)).prod G) i).quasiMeasurePreserving.ae h₂
  have h₂ := (parameters hm).ae_hasSum_stickWeight G
  have h₃ := (parameters hm).ae_streamDraw_eq_atomicSeries G
  rw [stream_eq] at h₂ h₃
  filter_upwards [h₁,h₂,h₃] with z hz hs he
  exact ⟨fun i => (hz i).1,fun i => (hz i).2,fun i => stickWeight_nonneg (fun i => Ioo_subset_Icc_self (hz i).1) i,hs,he⟩

variable {G}

theorem Good.remainder_mem {Θ : Set E} {z : ℕ → ℝ × E} (h : Good Θ z) (n : ℕ) : remainder z n ∈ Icc (0 : ℝ) 1 := stickRemainder_mem (fun i => Ioo_subset_Icc_self (h.break_mem i)) n

omit [MeasurableSpace E] in
theorem sum_weight (z : ℕ → ℝ × E) (n : ℕ) : ∑ k ∈ Finset.range n, weight z k = 1-remainder z n := stick_sum _ n

variable (G) in
include hm in
/-- The mass left after `n` atoms is small with high probability. -/
theorem measureReal_sticks_le {u : ℝ} (hu : 0 < u) (n : ℕ) :
    (sticks m G).real {z | u ≤ remainder z n} ≤ ((m : ℝ)/(m+1))^n/u := by
  have := isProbabilityMeasure_sticks G hm
  have h₁ : ∫ z, remainder z n ∂sticks m G = ((m : ℝ)/(m+1))^n := by
    have h₂ := (parameters hm).integral_stream_eq_prod_range G n
    rw [stream_eq] at h₂
    refine h₂.trans ?_
    simp [parameters,div_pow]
  have h₂ : ∀ᵐ z ∂sticks m G, remainder z n ∈ Icc (0 : ℝ) 1 := (ae_good G hm (Θ := univ) (ae_of_all _ fun _ => mem_univ _)).mono fun z hz => hz.remainder_mem n
  have h₃ : Integrable (fun z => remainder z n) (sticks m G) := Integrable.of_mem_Icc 0 1 (measurable_remainder n).aemeasurable h₂
  have h₄ := mul_meas_ge_le_integral_of_nonneg (h₂.mono fun z hz => hz.1) h₃ u
  rw [h₁] at h₄
  rw [le_div_iff₀ hu,mul_comm]
  exact h₄

end NonparametricBayes.StickMixture
end
