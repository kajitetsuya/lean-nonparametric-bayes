/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.PosteriorLaplace
public import NonparametricBayes.DirichletLimit.VarianceReplacement

/-! # Uniform Laplace error, including the zero-base posterior
Ray and van der Vaart, EJS 15 (2021), Theorem 1, p. 2225. Deterministic moment and envelope budgets.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LaplaceTransform

open BridgeLimit

def totalError (n : ℕ) (T M m q d e a C c u δ : ℝ) :=
  let b := ceiling q T
  let r := error n (2*T*(M/√n)) b
  priorCost a C c M T u δ n * (exp (b/2)+r) + r + T^2*spread m d e/2*exp (b/2)

theorem combine_le {z w v y r p s B : ℝ}
    (hp : 0 ≤ p) (hv : v ≤ B)
    (h₁ : |z-w| ≤ p*w) (h₂ : |w-v| ≤ r) (h₃ : |v-y| ≤ s) :
    |z-y| ≤ p*(B+r)+r+s := by
  have hw : w ≤ B+r := by linarith [(abs_le.mp h₂).2]
  exact (abs_sub_le _ v _).trans (add_le_add
    ((abs_sub_le _ w _).trans (add_le_add
      (h₁.trans (mul_le_mul_of_nonneg_left hw hp)) h₂)) h₃)

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {α : Measure X} [IsFiniteMeasure α]
    {Q : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure Q]
    {G f : X → ℝ} {C c M T u δ t d e : ℝ} {n : ℕ} {x : Fin n → X}

theorem abs_transform_le_priorCost (i : Fin n)
    (hq : IsDirichletProcess (α + ∑ j, Measure.dirac (x j)) Q)
    (he : EnvelopeTail α G C c) (hm : Measurable G) (hp : ∀ z, 0 ≤ G z)
    (hf : Measurable f) (hg : ∀ z, |f z| ≤ G z) (hM : ∀ j, G (x j) ≤ M) (ht : |t| ≤ T)
    (hC : 0 ≤ C) (hc : 0 ≤ c) (hu : 0 ≤ u) (hδ : 0 < δ) (hv : u+δ < 1)
    (hd : c*T^2 + T*((2*c+M)/√n) ≤ u) :
    |transform Q x f t - transform (bayesianBootstrap x i) x f t| ≤
      priorCost (α.real univ) C c M T u δ n * transform (bayesianBootstrap x i) x f t := by
  by_cases ha : α = 0
  · have h₀ : IsDirichletProcess (∑ j, Measure.dirac (x j)) Q := by simpa [ha] using hq
    rw [h₀.unique (isDirichletProcess_bootstrap x i)]
    simp [ha,priorCost,price]
  obtain ⟨D,h'⟩ := (existsUnique_dirichletProcess α (mt Measure.measure_univ_eq_zero.mp ha)).exists
  exact (integrable_tilt_and_abs_transform_le_priorCost h' i hq he hm hp hf hg hM ht hC hc hu hδ hv
      hd).2

theorem abs_transform_le_totalError (hn : 0 < n)
    (hq : IsDirichletProcess (α + ∑ j, Measure.dirac (x j)) Q)
    (he : EnvelopeTail α G C c) (hm : Measurable G) (hp : ∀ z, 0 ≤ G z)
    (hi : Integrable G P) (hi' : Integrable (fun z => G z^2) P)
    (hf : Measurable f) (hg : ∀ z, |f z| ≤ G z) (hM : ∀ j, G (x j) ≤ M) (ht : |t| ≤ T)
    (hC : 0 ≤ C) (hc : 0 ≤ c) (hu : 0 ≤ u) (hδ : 0 < δ) (hv : u+δ < 1)
    (hd : c*T^2 + T*((2*c+M)/√n) ≤ u) (hr : 2*T*(M/√n) ≤ 1/6)
    (h₁ : |empirical f x - ∫ z, f z ∂P| ≤ d)
    (h₂ : |empirical (fun z => f z^2) x - ∫ z, f z^2 ∂P| ≤ e) (h₃ : e ≤ 1) :
    |transform Q x f t - exp (t^2*variance f P/2)| ≤
      totalError n T M (∫ z, G z ∂P) (∫ z, G z^2 ∂P) d e (α.real univ) C c u δ := by
  let i : Fin n := ⟨0,hn⟩
  have hT := (abs_nonneg _).trans ht
  obtain ⟨hl,hb,hb'⟩ := moment_bounds hi hi' hf hg
  obtain ⟨hv₁,hv₂⟩ := variance_ceiling hl hb' (h₂.trans h₃) ht
  have hh := abs_transform_le_priorCost i hq he hm hp hf hg hM ht hC hc hu hδ hv hd
  have hb₀ := abs_transform_le_error x i hf (fun j => (hg _).trans (hM j)) ht hr hv₁
  have hb₁ := variance_transform_le hv₁ hv₂ ht (abs_varianceRow_le_spread hl hb h₁ h₂)
  exact combine_le (mul_nonneg (price_nonneg hT ((hp _).trans (hM i))
    (div_nonneg hC measureReal_nonneg) hδ) (exp_pos _).le)
    (exp_le_exp.mpr (div_le_div_of_nonneg_right hv₁ (by norm_num))) hh hb₀ hb₁

end NonparametricBayes.LaplaceTransform
