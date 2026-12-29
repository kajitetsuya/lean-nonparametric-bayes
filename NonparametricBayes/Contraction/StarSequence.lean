/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.StarFailure

/-! # Failure of the unadjusted two-metric entropy theorem
GV (2017), Theorem 8.19, pp. 206–207. The sample space is finite
in every row. The two centers needed for entropy are internal to
the local ball. Every posterior version fails.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes.TwoMetricCounterexample

/-- The finite sample space in row `n`, which has more than `2 * exp n` points. -/
abbrev Row (n : ℕ) := Fin (⌈2 * Real.exp n⌉₊ + 1)

/-- The true law in row `n`, which is uniform on the finite sample space. -/
abbrev sample (n : ℕ) : Measure (Row n) := uniformOn univ

/-- The sampling kernel in row `n`. The truth gives the uniform law, and every other parameter
gives a point mass. -/
abbrev model (n : ℕ) := laws (sample n) 0

theorem testable_sample (n : ℕ) (r : ℝ) (hr : 0 < r) (θ : Bool ⊕ Row n) (hθ : r < distance θ) :
    Testable (sample n) (model n) {z | coverMetric z θ < r/2}
      (ENNReal.ofReal (Real.exp (-(n*r^2)))) (ENNReal.ofReal (Real.exp (-(n*r^2)))) := by
  have hn : 2 * Real.exp n ≤ Fintype.card (Row n) := by
    rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one]
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
  exact testable_laws _ _ (measure_uniformOn_le hn) r hr θ hθ

theorem star_posterior_exists (n : ℕ) :
    ∃ R : Kernel (Row n) (Bool ⊕ Row n), ∃ _hR : IsMarkovKernel R,
      IsPosterior (prior (sample n)) (model n) R := by
  have : MeasurableSingletonClass (Bool ⊕ Row n) := ⟨fun _ => measurableSet_all_events _⟩
  exact ⟨posterior _ _,inferInstance,isPosterior_canonical⟩

/-- At information one, the multiplier √n/2 diverges, yet the bad
mass is at least one half with sampling probability one in every row. -/
theorem two_metric_entropy_counterexample
    (R : ∀ n : ℕ, Kernel (Row n) (Bool ⊕ Row n)) [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior (prior (sample n)) (model n) (R n)) :
    let ε := fun n : ℕ => (Real.sqrt n)⁻¹
    let M := fun n : ℕ => Real.sqrt n / 2
    Tendsto M atTop atTop ∧ Tendsto ε atTop (𝓝 0) ∧
    (∀ᶠ n : ℕ in atTop, 0 < ε n ∧ n*(ε n)^2 = 1 ∧
      (∀ s > ε n, ∃ F : Finset (Bool ⊕ Row n),
        (F.card:ℝ) ≤ Real.exp (n*(ε n)^2) ∧
        (∀ θ ∈ F, distance θ < 2*s) ∧
        StrictNet {θ | distance θ < 2*s} coverMetric (s/2) F) ∧
      (∀ j : ℕ, 2 ≤ j → prior (sample n) (band univ distance (j*ε n)) ≤
        prior (sample n) {origin} * ENNReal.ofReal (Real.exp ((n*(ε n)^2)*j^2/2)))) ∧
    ¬ Rejects atTop sample R (fun n => {θ | M n * ε n ≤ distance θ}) := by
  intro ε M
  have ht : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨ht.atTop_div_const (by norm_num),tendsto_inv_atTop_zero.comp ht,?_,?_⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have he : 0 < ε n := by unfold ε; positivity
    have h1 : (n:ℝ)*(ε n)^2 = 1 := by
      unfold ε
      rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg _),mul_inv_cancel₀ (by positivity)]
    exact ⟨he,h1,fun _ hs => exists_entropy h1.ge (he.trans hs),
      fun _ hj => measure_prior_band_le _ (mem_singleton _) h1.ge _ hj⟩
  intro h
  have he := h (ENNReal.ofReal (1/2)) (by positivity) ENNReal.ofReal_lt_top
  have hu : Tendsto (fun _ : ℕ => (1:ℝ≥0∞)) atTop (𝓝 0) := by
    apply he.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h1 : M n * ε n = 1/2 := by
      have hp : 0 < Real.sqrt n := by positivity
      unfold M ε
      field_simp
    rw [h1]
    have hh : {x | ENNReal.ofReal (1/2) ≤ R n x {θ | 1/2 ≤ distance θ}} = univ :=
      eq_univ_of_forall (le_bad_mass 0 (hR n))
    rw [hh,measure_univ]
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hu)

end NonparametricBayes.TwoMetricCounterexample
