/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.SpeciesSampling.PosteriorParts

/-! # Oscillation of the scaled sum for the Pitman–Yor posterior
Used for GV (2017), Lemma 14.39, p. 471, and Franssen and van der Vaart (2022), Theorem 1. Along one data sequence, the oscillation of the scaled sum over close functions is small in outer probability. The conditions on the data sequence are a uniform bound for averages of absolute differences and a bound for averages with exponential weights.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonparametricBayes.PosteriorArray
open SpeciesSampling DistinctAverages DirichletAverages RandomMixture OuterTest GammaMoments GammaDomination

variable {S : Type*} [MeasurableSpace S] {s : StickParameters} {G : Measure S} [hG : IsProbabilityMeasure G] {ω : ℕ → S} {T : Type*} {f : T → S → ℝ} {F : S → ℝ} {P₀ : Measure S}

/-- The centered differences at the observations. -/
def pointValue (P₀ : Measure S) (f : T → S → ℝ) (ω : ℕ → S) (δ : ℝ) (n : ℕ) (p : {p : T × T // pointGap P₀ f p.1 p.2 < δ}) (i : Fin n) : ℝ :=
  f p.1.1 (ω i)-f p.1.2 (ω i)-(∫ x, f p.1.1 x ∂P₀-∫ x, f p.1.2 x ∂P₀)

/-- Uniform conditions on one data sequence. -/
structure UniformPath (P₀ : Measure S) (f : T → S → ℝ) (ω : ℕ → S) : Prop where
  average : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ t u, (∑ i ∈ Finset.range n, abs (f t (ω i)-f u (ω i)))/n ≤ ∫ x, abs (f t x-f u x) ∂P₀+ε
  weights : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∫⁻ x, supSum (pointValue P₀ f ω δ n) (fun i => x i-1) ∂(Measure.pi fun _ : Fin n => gammaCell 1) ≤ ENNReal.ofReal √n*ENNReal.ofReal ε

/-- The difference of two integrals under the base measure. -/
def meanGap (G : Measure S) (f : T → S → ℝ) (t u : T) : ℝ := ∫ x, f t x ∂G-∫ x, f u x ∂G

/-- The difference of two centers. -/
def centerGap (s : StickParameters) (G : Measure S) [IsProbabilityMeasure G] (F : S → ℝ) (f : T → S → ℝ) (ω : ℕ → S) (n : ℕ) (t u : T) : ℝ :=
  DirichletAverages.center (shapes s ω) (laws s G ω) (fun P t => cutMean F (f t) P) n t-DirichletAverages.center (shapes s ω) (laws s G ω) (fun P t => cutMean F (f t) P) n u

omit [MeasurableSpace S] in
theorem sum_eq_concentration_add (s : StickParameters) {n : ℕ} (hn : 0 < n) : ∑ i : Fin n,
    (observationShape s (prefixSample n ω) i : ℝ)+∑ k : Fin (distinctCount (prefixSample n ω)),
      (processShape s k : ℝ) = s.concentration+n := by
  have h := cellShape_sum s hn (prefixSample n ω)
  rwa [NNReal.coe_sum,Fintype.sum_sum_type] at h

theorem Envelope.center_eq (hf : Envelope F f G) {n : ℕ} (hn : 0 < n) (t u : T) :
    (∑ i : Fin n, (observationShape s (prefixSample n ω) i : ℝ)+∑ k : Fin (distinctCount (prefixSample n ω)), (processShape s k : ℝ))*centerGap s G F f ω n t u =
      ∑ i : Fin n, (observationShape s (prefixSample n ω) i : ℝ)*(f t (ω i)-f u (ω i))+meanGap G f t u*∑ k : Fin (distinctCount (prefixSample n ω)), (processShape s k : ℝ) := by
  have h₁ (t : T) : (s.concentration+n)*DirichletAverages.center (shapes s ω) (laws s G ω) (fun P t => cutMean F (f t) P) n t =
      ∑ i : Fin n, (observationShape s (prefixSample n ω) i : ℝ)*f t (ω i)+(∑ k : Fin (distinctCount (prefixSample n ω)), (processShape s k : ℝ))*∫ x, f t x ∂G := by
    have h₂ : ∑ i, (shapes s ω n i : ℝ) = s.concentration+n := by
      rw [sum_index]
      simp only [shapes_eq_observationShape,shapes_eq_processShape]
      exact sum_eq_concentration_add s hn
    unfold DirichletAverages.center
    rw [h₂,mul_div_cancel₀ _ (total_pos s hn).ne',sum_index,Finset.sum_mul]
    simp only
        [shapes_eq_observationShape,shapes_eq_processShape,laws_eq_dirac_pointMass,
          laws_eq_processLaw]
    refine congrArg₂ (·+·) (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun k _ => ?_)
    · exact congrArg _
        (integral_dirac_pointMass_eq hf.envelope_measurable (hf.measurable t) (u := fun x => x)
          measurable_id _)
    · refine congrArg _ ?_
      unfold processLaw
      split_ifs <;> exact hf.process_mean_eq _ t
  rw [sum_eq_concentration_add s hn]
  unfold centerGap meanGap
  rw [mul_sub,h₁,h₁]
  simp only [mul_sub,Finset.sum_sub_distrib]
  ring

omit [MeasurableSpace S] in
theorem sum_nonneg_and_sum_le (s : StickParameters) {n : ℕ} (hn : 0 < n) : 0 ≤ ∑ k :
    Fin (distinctCount (prefixSample n ω)), (processShape s k : ℝ) ∧ ∑ k :
      Fin (distinctCount (prefixSample n ω)), (processShape s k : ℝ) ≤
        abs s.concentration+n*s.discount := by
  refine ⟨Finset.sum_nonneg fun k _ => NNReal.coe_nonneg _,?_⟩
  rw [processShape_sum s (distinctCount_pos hn _)]
  have h : (distinctCount (prefixSample n ω) : ℝ) ≤ n := by
    have h₁ := distinctSum_abs_le (fun _ => (1 : ℝ)) ω n
    rw [← sum_distinct] at h₁
    simpa using h₁
  exact add_le_add (le_abs_self _) (mul_le_mul_of_nonneg_right h s.range.1)

omit [MeasurableSpace S] in
theorem point_shape_le (s : StickParameters) (n : ℕ) (i : Fin n) : observationShape s (prefixSample n ω) i ≤ 1 := by
  refine NNReal.coe_le_coe.mp ?_
  rw [observationShape_coe,NNReal.coe_one]
  have := s.range.1
  split_ifs <;> linarith

/-- The difference of two centers is small for close functions. -/
theorem Envelope.centerGap_le (hf : Envelope F f G) {n : ℕ} (hn : 0 < n) (hM : 2*abs s.concentration ≤ n) (t u : T) :
    abs (centerGap s G F f ω n t u) ≤ 2*((∑ i ∈ Finset.range n, abs (f t (ω i)-f u (ω i)))/n)+2*(abs (meanGap G f t u)*(abs s.concentration/n+s.discount)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h₁ := hf.center_eq (s := s) (ω := ω) hn t u
  rw [sum_eq_concentration_add s hn] at h₁
  have h₂ : (n : ℝ)/2 ≤ s.concentration+n := by linarith [neg_abs_le s.concentration]
  obtain ⟨h₃,h₄⟩ := sum_nonneg_and_sum_le (ω := ω) s hn
  have h₅ : abs (∑ i : Fin n, (observationShape s (prefixSample n ω) i : ℝ)*(f t (ω i)-f u (ω i))) ≤ ∑ i ∈ Finset.range n, abs (f t (ω i)-f u (ω i)) := by
    rw [Finset.sum_range]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul,abs_of_nonneg (NNReal.coe_nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by exact_mod_cast point_shape_le s n i)
  have h₆ : (n : ℝ)/2*abs (centerGap s G F f ω n t u) ≤ ∑ i ∈ Finset.range n, abs (f t (ω i)-f u (ω i))+abs (meanGap G f t u)*(abs s.concentration+n*s.discount) := by
    refine (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)).trans ?_
    rw [← abs_of_pos (total_pos s hn),← abs_mul,h₁]
    refine (abs_add_le _ _).trans (add_le_add h₅ ?_)
    rw [abs_mul,abs_of_nonneg h₃]
    exact mul_le_mul_of_nonneg_left h₄ (abs_nonneg _)
  have h₇ : 2*((∑ i ∈ Finset.range n, abs (f t (ω i)-f u (ω i)))/n)+2*(abs (meanGap G f t u)*(abs s.concentration/n+s.discount)) = (∑ i ∈ Finset.range n, abs (f t (ω i)-f u (ω i))+abs (meanGap G f t u)*(abs s.concentration+n*s.discount))/(n/2) := by
    field_simp
  rw [h₇,le_div_iff₀ (by positivity),mul_comm]
  exact h₆

/-- The parts of the difference of two scaled sums. -/
theorem sqrt_mul_scaledSum_eq (hf : Envelope F f G) {n : ℕ} (hn : 0 < n)
    {x : Fin (size ω n) → ℝ × ProbabilityMeasure S}
      (hx : ∀ i : Fin n, (x (pointIndex ω n i)).2 = pointMass (ω i)) (t u : T) :
    √(n : ℝ)*(scaledSum (shapes s ω) (laws s G ω) (fun P t => cutMean F (f t) P) n x t-scaledSum (shapes s ω) (laws s G ω) (fun P t => cutMean F (f t) P) n x u) =
      ∑ i : Fin n, ((x (pointIndex ω n i)).1-observationShape s (prefixSample n ω) i)*(f t (ω i)-f u (ω i)-(∫ x, f t x ∂P₀-∫ x, f u x ∂P₀))
      +(x (processIndex ω n ⟨0,distinctCount_pos hn _⟩)).1*(cutMean F (f t) (x (processIndex ω n ⟨0,distinctCount_pos hn _⟩)).2-cutMean F (f u) (x (processIndex ω n ⟨0,distinctCount_pos hn _⟩)).2-meanGap G f t u)
      +∑ j : Fin (distinctCount (prefixSample n ω)-1), (x (processIndex ω n ⟨j+1,by omega⟩)).1*(cutMean F (f t) (x (processIndex ω n ⟨j+1,by omega⟩)).2-cutMean F (f u) (x (processIndex ω n ⟨j+1,by omega⟩)).2-meanGap G f t u)
      +(∫ x, f t x ∂P₀-∫ x, f u x ∂P₀-centerGap s G F f ω n t u)*(∑ i : Fin n, (x (pointIndex ω n i)).1-∑ i : Fin n, (observationShape s (prefixSample n ω) i : ℝ))
      +(meanGap G f t u-centerGap s G F f ω n t u)*(∑ k, (x (processIndex ω n k)).1-∑ k : Fin (distinctCount (prefixSample n ω)), (processShape s k : ℝ)) := by
  have hn' : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  rw [← centered_split_eq (distinctCount_pos hn (prefixSample n ω))
      (fun i => (x (pointIndex ω n i)).1) (fun i => (observationShape s (prefixSample n ω) i : ℝ))
        (fun i => f t (ω i)-f u (ω i)) (fun k => (x (processIndex ω n k)).1)
    (fun k => (processShape s k : ℝ))
      (fun k => cutMean F (f t) (x (processIndex ω n k)).2-cutMean F (f u)
        (x (processIndex ω n k)).2) (∫ x, f t x ∂P₀-∫ x, f u x ∂P₀) (meanGap G f t u)
          (centerGap s G F f ω n t u) (hf.center_eq hn t u)]
  unfold scaledSum
  rw [← mul_sub,mul_inv_cancel_left₀ hn',← Finset.sum_sub_distrib,sum_index]
  refine congrArg₂ (·+·) (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun k _ => ?_)
  · rw [hx i]
    beta_reduce
    rw [SpeciesSampling.cutMean_eq hf.envelope_measurable (hf.measurable t),
        SpeciesSampling.cutMean_eq hf.envelope_measurable (hf.measurable u)]
    unfold centerGap
    ring
  · unfold centerGap
    ring

end NonparametricBayes.PosteriorArray
end
