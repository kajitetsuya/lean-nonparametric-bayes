/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.TransformWitness
public import NonparametricBayes.DirichletLimit.EarlyRows
public import NonparametricBayes.Consistency.OuterLimit

/-! # The Laplace transform of a Dirichlet posterior along a filter
Ray and van der Vaart, Annals of Statistics 48 (2020), Lemma 1, p. 16 of the PDF, for functions bounded by one. The samples are indexed by an arbitrary filter, so the result applies to convergence in outer probability. The bound is uniform over all functions whose first two empirical moments are close to the population moments. A zero base measure is allowed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes.LaplaceTransform

open BridgeLimit

variable {X : Type*} [MeasurableSpace X]

/-- A constant envelope has exponential moments with any quadratic rate. -/
theorem envelopeTail_constant (α : Measure X) [IsFiniteMeasure α] {c : ℝ} (hc : 0 < c) :
    EnvelopeTail α (fun _ => 1) (α.real univ*exp (1/(4*c))) c := by
  intro s _
  refine ⟨integrable_const _,?_⟩
  rw [integral_const,smul_eq_mul,mul_assoc,← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) measureReal_nonneg
  have h : 1/(4*c)+c*s^2-s*1 = c*(s-1/(2*c))^2 := by
    field_simp
    ring
  nlinarith [mul_nonneg hc.le (sq_nonneg (s-1/(2*c)))]

/-- Uniform convergence of the Laplace transforms along a filter. -/
theorem exists_dirichlet {I : Type*} {l : Filter I} {N : I → ℕ} (hN : Tendsto N l atTop)
    {α : Measure X} [IsFiniteMeasure α]
    {P : Measure X} [IsProbabilityMeasure P] {x : ∀ i, Fin (N i) → X} {Q : I → Measure (ProbabilityMeasure X)}
    [∀ i, IsProbabilityMeasure (Q i)] (hQ : ∀ᶠ i in l, IsDirichletProcess (α+∑ j, Measure.dirac (x i j)) (Q i))
    {d : I → ℝ} (hd : Tendsto d l (𝓝 0)) {T : ℝ} (hT : 0 < T) :
    ∃ r : I → ℝ, Tendsto r l (𝓝 0) ∧ ∀ᶠ i in l, ∀ f : X → ℝ, Measurable f → (∀ z, |f z| ≤ 1) →
      |empirical f (x i)-∫ z, f z ∂P| ≤ d i → |empirical (fun z => f z^2) (x i)-∫ z, f z^2 ∂P| ≤ d i → ∀ t : ℝ, |t| ≤ T →
        Integrable (tilt (x i) f t) (Q i) ∧ |transform (Q i) (x i) f t-exp (t^2*variance f P/2)| ≤ r i := by
  let c := 1/(4*T^2)
  have hc : 0 < c := by positivity
  have hcT : c*T^2 = 1/4 := by
    unfold c
    field_simp
  let C := α.real univ*exp (1/(4*c))
  have hC : 0 ≤ C := by positivity
  have hn : Tendsto (fun i => ((N i:ℕ):ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hN
  have hs (y : ℝ) : Tendsto (fun i => y/√(N i)) l (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp hn)
  refine ⟨fun i => totalError (N i) T 1 1 1 (d i) (d i) (α.real univ) C c (1/2) (1/4),?_,?_⟩
  · have h₁ : Tendsto (fun i => error (N i) (2*T*(1/√(N i))) (ceiling 1 T)) l (𝓝 0) :=
      error_tendsto hn (by simpa using (hs 1).const_mul (2*T)) _
    have h₂ : Tendsto (fun i => priorCost (α.real univ) C c 1 T (1/2) (1/4) (N i)) l (𝓝 0) := by
      simpa [price,priorCost] using (((((hs (1+1)).const_mul T).mul_const (C/α.real univ)).mul_const (exp c)).div_const
        (1/4)).mul_const (exp (α.real univ*cumulant (1/2+1/4)))
    have h₃ : Tendsto (fun i => spread 1 (d i) (d i)) l (𝓝 0) := by
      have h := hd.add (hd.mul (hd.add_const (2*1)))
      simp only [zero_add,zero_mul] at h
      exact h
    simpa [totalError] using ((h₂.mul (h₁.const_add (exp (ceiling 1 T/2)))).add h₁).add
      (((h₃.const_mul (T^2)).div_const 2).mul_const (exp (ceiling 1 T/2)))
  have h₁ := ((hs (2*c+1)).const_mul T).const_add (c*T^2)
  rw [mul_zero,add_zero,hcT] at h₁
  have h₂ := (hs 1).const_mul (2*T)
  rw [mul_zero] at h₂
  filter_upwards [hQ,hN.eventually_gt_atTop 0,hd.eventually_le_const one_pos,h₁.eventually_le_const (by norm_num : (1/4:ℝ) < 1/2),
    h₂.eventually_le_const (by norm_num : (0:ℝ) < 1/6)] with i hq hi hd₁ h₃ h₄ f hf hf₁ h₅ h₆ t ht
  have he := envelopeTail_constant α hc
  have h₇ : ∀ z, |f z| ≤ (fun _ : X => (1:ℝ)) z := hf₁
  refine ⟨(integrable_tilt_and_transform_le_coarse hi hq he measurable_const (fun _ => zero_le_one)
      hf h₇ (fun _ => le_rfl) hT ht).1,?_⟩
  have h₈ :=
      abs_transform_le_totalError (T := T) (M := 1) (u := 1/2) (δ := 1/4) hi hq he measurable_const
        (fun _ => zero_le_one) (integrable_const (μ := P) _)
    (integrable_const _) hf h₇ (fun _ => le_rfl) ht hC hc.le (by norm_num) (by norm_num) (by norm_num) (by rw [hcT]; exact h₃) h₄ h₅ h₆ hd₁
  simp only [one_pow,integral_const,probReal_univ,smul_eq_mul,mul_one] at h₈
  exact h₈

end NonparametricBayes.LaplaceTransform
