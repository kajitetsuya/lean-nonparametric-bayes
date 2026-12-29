/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.PosteriorBudget

/-! # Finite measurable fallback before asymptotic margins hold
Ray and van der Vaart, EJS 15 (2021), Theorem 1, p. 2225. Every positive row has finite exponential moments on any compact transform interval.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LaplaceTransform

open BridgeLimit

variable {X : Type*} [MeasurableSpace X] {α : Measure X} [IsFiniteMeasure α]
    {Q : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure Q]
    {G f : X → ℝ} {n : ℕ} {x : Fin n → X} {C c M T t s : ℝ}

def coarse (n : ℕ) (s M a C c : ℝ) :=
  exp (s*M) * ((C*exp (c*s^2)+n*exp (s*M))/(a+n))

theorem direct_prior (hq : IsDirichletProcess (α + ∑ j, Measure.dirac (x j)) Q)
    (he : EnvelopeTail α G C c) (hm : Measurable G) (hp : ∀ z, 0 ≤ G z)
    (hM : ∀ i, G (x i) ≤ M) (hs : 0 < s) :
    Integrable (fun p => exp (s*atMeasure G p)) Q ∧
    (∫ p, exp (s*atMeasure G p) ∂Q) ≤
      (C*exp (c*s^2)+n*exp (s*M))/(α.real univ+n) := by
  let g := fun z => exp (s*G z)
  have hg : Measurable g := (measurable_const.mul hm).exp
  have hj : Integrable g (α + ∑ j, Measure.dirac (x j)) :=
    (he s hs).1.add_measure (counts_integrable x hg)
  have hi := (he.integrable hm hp).add_measure (counts_integrable x hm)
  obtain ⟨hi',hl⟩ := predictive_exp (dp_integrable hq hi) hm (s := s) (dp_integrable hq hj)
  refine ⟨hi',hl.trans ?_⟩
  have hu : (α+∑ j, Measure.dirac (x j)).real univ = α.real univ+n := by
    simp [measureReal_def,ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.natCast_ne_top _)]
  change (∫ z, g z ∂(sampleOnce X ∘ₘ Q)) ≤ _
  rw [← predictive_integral Q (dp_integrable hq hj)]
  change center Q g ≤ _
  rw [center_eq hq hj,hu,integral_add_measure (he s hs).1 (counts_integrable x hg),
    integral_finsetSum_measure (fun j _ => integrable_dirac' hg.stronglyMeasurable (by finiteness))]
  simp only [integral_dirac' _ _ hg.stronglyMeasurable]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine add_le_add (he s hs).2 ?_
  have hl' := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hM i) hs.le))
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using hl'

theorem integrable_tilt_and_transform_le_coarse (hn : 0 < n)
    (hq : IsDirichletProcess (α + ∑ j, Measure.dirac (x j)) Q)
    (he : EnvelopeTail α G C c) (hm : Measurable G) (hp : ∀ z, 0 ≤ G z)
    (hf : Measurable f) (hg : ∀ z, |f z| ≤ G z) (hM : ∀ j, G (x j) ≤ M)
    (hT : 0 < T) (ht : |t| ≤ T) :
    Integrable (tilt x f t) Q ∧ transform Q x f t ≤ coarse n (T*√n) M (α.real univ) C c := by
  obtain ⟨hi,hu⟩ := direct_prior hq he hm hp hM (show 0 < T*√n by positivity)
  have hb := empirical_le (x := x) (f := f) hn (fun j => (hg _).trans (hM j))
  have hl : ∀ᵐ p ∂Q, tilt x f t p ≤ exp (T*√n*M)*exp (T*√n*atMeasure G p) := by
    filter_upwards [draw_integrable hq ((he.integrable hm hp).add_measure
      (counts_integrable x hm))] with p h
    have h₁ : |atMeasure f p| ≤ atMeasure G p :=
      abs_integral_le_integral_abs.trans (integral_mono
        (h.mono' hf.aestronglyMeasurable (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs];exact hg z)).abs h hg)
    rw [tilt,← exp_add,exp_le_exp]
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right ht (sqrt_nonneg _))
      ((abs_sub _ _).trans (add_le_add h₁ hb)) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have h₀ := hi.const_mul (exp (T*√n*M))
  have hi' : Integrable (tilt x f t) Q := h₀.mono' (measurable_tilt x hf t).aestronglyMeasurable
    (hl.mono fun _ h => by rw [tilt,Real.norm_of_nonneg (exp_pos _).le];exact h)
  refine ⟨hi',(integral_mono_ae hi' h₀ hl).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hu (exp_pos _).le

end NonparametricBayes.LaplaceTransform
