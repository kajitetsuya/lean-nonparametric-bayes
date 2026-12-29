/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.PowerCells
public import NonparametricBayes.Fractional.WeightedLayers
public import NonparametricBayes.Fractional.TiltedWitness

/-! # Finite-sample misspecified contraction
GV (2017), Theorem 8.36, pp. 220–221. Allow two information budgets
and an arbitrary measurable loss. Only the observed weights must be
jointly measurable. The powers in the testing condition are exact.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace NonparametricBayes
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]

/-- The product of `q θ` over the `n` observations, as an extended nonnegative number. -/
def repeatedWeight (q : Θ → X → ℝ) (n : ℕ) (x : Fin n → X) (θ : Θ) :=
  ENNReal.ofReal (repeatedDensity n (q θ) x)

theorem repeatedWeight_measurable {q : Θ → X → ℝ} (hm : Measurable (Function.uncurry q)) (n : ℕ) :
    Measurable (Function.uncurry (repeatedWeight q n)) := by
  apply Measurable.ennreal_ofReal
  refine Finset.measurable_prod _ fun i _ => ?_
  exact hm.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))

def LogComparator (P : Measure X) (q : X → ℝ) (u : ℝ) : Prop :=
  ∃ f : X → ℝ, Measurable f ∧ (∫ x, f x ∂P) ≤ u ∧
    (∫⁻ x, ENNReal.ofReal (f x^2) ∂P) ≤ ENNReal.ofReal u ∧
    ∀ᵐ x ∂P, q x = Real.exp (-f x)

theorem lintegral_sampleLaw_le_layerSeries {P : Measure X} [IsProbabilityMeasure P]
    {π : Measure Θ} [IsFiniteMeasure π] {q : Θ → X → ℝ}
    (hm : Measurable (Function.uncurry q)) (hi : ∀ θ, Integrable (q θ) P)
    (hn : ∀ θ x, 0 ≤ q θ x) {n : ℕ}
    (F : Kernel (Fin n → X) Θ) [IsMarkovKernel F]
    (hf : ∀ᵐ x ∂sampleLaw P n, (∫⁻ θ, repeatedWeight q n x θ ∂π) < ∞)
    {W S : Set Θ} (hw : MeasurableSet W) (hp : π W ≠ 0) (hs : MeasurableSet S)
    {u r : ℝ} (hr : 0 < r) (hle : u ≤ r^2)
    {d : Θ → ℝ} (hd : Measurable d) {J : ℕ}
    (hc : ∀ θ ∈ W, LogComparator P (q θ) u)
    (hcov : ∀ s ≥ r, HasPowerCells P q (openBand S d s) (n*r^2) s)
    (hprior : ∀ j : ℕ, J ≤ j → π (band S d (j*r)) ≤ π W * ENNReal.ofReal (Real.exp (n*u*j^2/8)))
    {m : ℕ} (hmJ : J ≤ m) (hmp : 0 < m)
    (ht : 0 < layerScale (1/24) (n*r^2) m) (hv : n*r^2 ≤ layerScale (1/24) (n*r^2) m) :
    let t := layerScale (1/24) (n*r^2) m
    let R := updateKernel π (repeatedWeight q n) (repeatedWeight_measurable hm n) F
    (∫⁻ x, R x {θ ∈ S | 2*((m:ℝ)*r) < d θ} ∂sampleLaw P n) ≤
      layerSeries t + ENNReal.ofReal (1/t) + layerSeries t := by
  intro t R
  have he : (n:ℝ)*u ≤ n*r^2 := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
  have hinfo (θ) (hθ : θ ∈ W) : LogWeightBudget (sampleLaw P n)
      (fun x => repeatedWeight q n x θ) (n*u) (ENNReal.ofReal (n*u)) := by
    obtain ⟨f,hf',hf1,hf2,hfq⟩ := hc θ hθ
    exact logWeightBudget_sampleLaw hf' hf1 hf2 hfq n
  let U := fun k : ℕ => shell S d (m*r) (k+1)
  have hU (k) : MeasurableSet (U k) :=
    hs.inter ((measurableSet_lt measurable_const hd).inter (measurableSet_le hd measurable_const))
  refine lintegral_measure_updateKernel_le_layerSeries (repeatedWeight_measurable hm n) F hf
    (hs.inter (measurableSet_lt measurable_const hd)) hw hp ht (he.trans hv)
    hinfo U hU (shifted_shell_cover_le hr hmp) ?_
  intro k
  let j := (k+2)*m
  have hj : J ≤ j := hmJ.trans (by unfold j; rw [Nat.add_mul]; omega)
  have hj' : r ≤ (j:ℝ)*r := le_mul_of_one_le_left hr.le
    (by exact_mod_cast (show 1 ≤ j by unfold j; rw [Nat.add_mul];omega))
  have ha := (hcov _ hj').testable_sampleLaw (fun θ => hm.comp measurable_prodMk_left) hi hn n
  obtain ⟨φ,hφ,hb,hα,hβ⟩ := ha
  have hsub : U k ⊆ openBand S d (j*r) := shifted_shell_subset hr hmp k
  have hsub' : U k ⊆ band S d (j*r) := fun _ hθ =>
    ⟨(hsub hθ).1,(hsub hθ).2.1,(hsub hθ).2.2.le⟩
  have heq : (n:ℝ)*((j:ℝ)*r)^2/2 = 12*t*((k:ℝ)+2)^2 := by
    unfold t layerScale j
    push_cast
    ring
  refine ⟨_,_,⟨φ,hφ,hb,hα,fun θ hθ => hβ θ (hsub hθ)⟩,?_,?_⟩
  · rw [heq]
    exact shifted_decay_le ht hv k
  refine (mul_le_mul' le_rfl ((measure_mono hsub').trans (hprior j hj))).trans ?_
  rw [heq,layerDecay,mul_left_comm,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
  apply mul_le_mul' le_rfl
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hu' : (n:ℝ)*u*j^2/8 ≤ 3*t*((k:ℝ)+2)^2 := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he (sq_nonneg (j:ℝ)))
      (by norm_num : (0:ℝ) ≤ 8)).trans_eq ?_
    unfold t layerScale j
    push_cast
    ring
  linarith [mul_nonneg ht.le (Nat.cast_nonneg (α := ℝ) k),mul_nonneg ht.le (sq_nonneg (k:ℝ))]

end NonparametricBayes
