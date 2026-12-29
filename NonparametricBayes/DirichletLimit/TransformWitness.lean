/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.EarlyRows

/-! # A real measurable majorant on all positive rows
Ray and van der Vaart, EJS 15 (2021), Theorem 1, p. 2225, display (1.1). The witness covers a whole compact transform interval.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LaplaceTransform

open BridgeLimit

def ready (n : ℕ) (T M c u : ℝ) (d e : ℝ≥0∞) : Prop :=
  d ≠ ⊤ ∧ e ≠ ⊤ ∧ e.toReal ≤ 1 ∧
    c*T^2 + T*((2*c+M)/√n) ≤ u ∧ 2*T*(M/√n) ≤ 1/6

def witness (n : ℕ) (T M m q a C c u δ : ℝ) (d e : ℝ≥0∞) :=
  if ready n T M c u d e then
    totalError n T M m q d.toReal e.toReal a C c u δ
  else coarse n (T*√n) M a C c + exp (ceiling q T / 2)

theorem measurable_witness {Ω : Type*} [MeasurableSpace Ω]
    {M : Ω → ℝ} {d e : Ω → ℝ≥0∞} (hM : Measurable M) (hd : Measurable d)
    (he : Measurable e) (n : ℕ) (T m q a C c u δ : ℝ) :
    Measurable fun ω => witness n T (M ω) m q a C c u δ (d ω) (e ω) := by
  have hr : MeasurableSet {ω | ready n T (M ω) c u (d ω) (e ω)} := by
    unfold ready
    simp only [Set.ofPred_and]
    exact (hd (measurableSet_singleton ⊤)).compl.inter
      ((he (measurableSet_singleton ⊤)).compl.inter
      ((measurableSet_le he.ennreal_toReal measurable_const).inter
      ((measurableSet_le (by fun_prop) measurable_const).inter
        (measurableSet_le (by fun_prop) measurable_const))))
  unfold witness
  refine Measurable.ite hr ?_ ?_
  · unfold totalError priorCost price spread error
    fun_prop
  · unfold coarse;fun_prop

theorem ofReal_le {x : ℝ} {d : ℝ≥0∞} (hx : ENNReal.ofReal |x| ≤ d) (hd : d ≠ ⊤) :
    |x| ≤ d.toReal := by
  simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using ENNReal.toReal_mono hd hx

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {α : Measure X} [IsFiniteMeasure α] {Q : Measure (ProbabilityMeasure X)}
    [IsProbabilityMeasure Q] {G f : X → ℝ} {n : ℕ} {x : Fin n → X}
    {T M C c u δ t : ℝ} {d e : ℝ≥0∞}

theorem abs_transform_le_witness (hn : 0 < n)
    (hq : IsDirichletProcess (α + ∑ j, Measure.dirac (x j)) Q)
    (he : EnvelopeTail α G C c) (hm : Measurable G) (hp : ∀ z, 0 ≤ G z)
    (hi : Integrable G P) (hi' : Integrable (fun z => G z^2) P)
    (hf : Measurable f) (hg : ∀ z, |f z| ≤ G z) (hM : ∀ j, G (x j) ≤ M)
    (hT : 0 < T) (ht : |t| ≤ T)
    (hC : 0 ≤ C) (hc : 0 ≤ c) (hu : 0 ≤ u) (hδ : 0 < δ) (hv : u+δ < 1)
    (h₁ : ENNReal.ofReal |empirical f x - ∫ z, f z ∂P| ≤ d)
    (h₂ : ENNReal.ofReal |empirical (fun z => f z^2) x - ∫ z, f z^2 ∂P| ≤ e) :
    |transform Q x f t - exp (t^2*variance f P/2)| ≤
      witness n T M (∫ z, G z ∂P) (∫ z, G z^2 ∂P) (α.real univ) C c u δ d e := by
  unfold witness
  split
  · rename_i hr
    obtain ⟨hd,he',he₁,hm₁,hm₂⟩ := hr
    exact abs_transform_le_totalError hn hq he hm hp hi hi' hf hg hM ht hC hc hu hδ hv
      hm₁ hm₂ (ofReal_le h₁ hd) (ofReal_le h₂ he') he₁
  obtain ⟨hl,_,hb⟩ := moment_bounds hi hi' hf hg
  have hv' : variance f P ≤ 1+(∫ z, G z^2 ∂P) := by
    rw [variance_eq_sub hl]
    change (∫ z, f z^2 ∂P) - (∫ z, f z ∂P)^2 ≤ _
    linarith [sq_nonneg (∫ z, f z ∂P)]
  have hq₀ : 0 ≤ (∫ z, G z^2 ∂P) := integral_nonneg fun _ => sq_nonneg _
  have hv₂ : t^2*variance f P ≤ ceiling (∫ z, G z^2 ∂P) T :=
    (mul_le_mul_of_nonneg_left hv' (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right ((sq_abs _).symm.trans_le
        (pow_le_pow_left₀ (abs_nonneg _) ht 2)) (by positivity))
  have hh : 0 ≤ transform Q x f t := integral_nonneg fun _ => (exp_pos _).le
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg hh,abs_of_pos (exp_pos _)]
  exact add_le_add (integrable_tilt_and_transform_le_coarse hn hq he hm hp hf hg hM hT ht).2
    (exp_le_exp.mpr (div_le_div_of_nonneg_right hv₂ (by norm_num)))

end NonparametricBayes.LaplaceTransform
