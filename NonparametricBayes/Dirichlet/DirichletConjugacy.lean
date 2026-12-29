/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.DirichletUpdate
public import NonparametricBayes.Posterior.Update

/-! # Finite categorical and multinomial updates
GV (2017), Proposition G.8, p. 566. Repeated labels are counted with
multiplicity, including an empty sample. Zero prior shapes require care.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Likelihood of an ordered sample. The posterior only uses its counts. -/
def categoricalWeight (l : List I) (p : I → ℝ) : ℝ≥0∞ :=
  (l.map (fun j => ENNReal.ofReal (p j))).prod

omit [Fintype I] [DecidableEq I] in
theorem measurable_categoricalWeight (l : List I) :
    Measurable (categoricalWeight l) := by
  induction l with
  | nil => exact measurable_const
  | cons j l ih =>
    exact (measurable_pi_apply j).ennreal_ofReal.mul ih

omit [Fintype I] in
theorem countShape_cons (a : I → ℝ≥0) (j : I) (l : List I) :
    (fun i => a i + (j :: l).count i) =
      fun i => Function.update a j (a j + 1) i + l.count i := by
  funext i
  by_cases h : i = j
  · subst i; simp [add_comm, add_left_comm]
  · simp [h, Ne.symm h]

/-- Unnormalized integration against a categorical likelihood is a single
positive finite constant times the updated Dirichlet expectation. -/
theorem exists_dirichlet_weighted_list (a : I → ℝ≥0) (l : List I)
    (ha : ∀ i ∈ l, 0 < a i) :
    ∃ c : ℝ≥0∞, c ∈ Ioo 0 ∞ ∧ ∀ h : (I → ℝ) → ℝ≥0∞, Measurable h →
      (∫⁻ p, h p * categoricalWeight l p ∂dirichletLaw a) =
        (∫⁻ p, h p ∂dirichletLaw (fun i => a i + l.count i)) * c := by
  induction l generalizing a with
  | nil =>
    refine ⟨1, ⟨zero_lt_one, ENNReal.one_lt_top⟩, fun h _ => ?_⟩
    simp [categoricalWeight]
  | cons j l ih =>
    have hj := ha j (by simp)
    let a' := Function.update a j (a j + 1)
    have ha' : ∀ i ∈ l, 0 < a' i := by
      intro i hi
      by_cases he : i = j
      · subst i; simp [a']
      simpa [a',he] using ha i (List.mem_cons_of_mem _ hi)
    obtain ⟨c,hc,h⟩ := ih a' ha'
    let t : ℝ≥0∞ := ↑(∑ i, a i)
    have ht : t ≠ 0 := by
      have hsum : 0 < ∑ i, a i := lt_of_lt_of_le hj
        (Finset.single_le_sum (f := a) (fun i _ => bot_le) (Finset.mem_univ j))
      exact ENNReal.coe_ne_zero.mpr hsum.ne'
    have ht' : t ≠ ∞ := ENNReal.coe_ne_top
    have hj' : (a j : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hj.ne'
    refine ⟨c * a j / t, ⟨ENNReal.div_pos (mul_ne_zero hc.1.ne' hj') ht',
      ENNReal.div_lt_top (ENNReal.mul_ne_top hc.2.ne ENNReal.coe_ne_top) ht⟩, ?_⟩
    intro g hg
    let f := fun p => g p * categoricalWeight l p
    have hf : Measurable f := hg.mul (measurable_categoricalWeight l)
    have he := dirichlet_weighted_eq a j hj hf
    rw [countShape_cons]
    have he' : (fun p => g p * categoricalWeight (j :: l) p) =
        fun p => f p * ENNReal.ofReal (p j) := by
      funext p
      simp only [f, categoricalWeight, List.map_cons, List.prod_cons]
      ac_rfl
    rw [he']
    have hm : (∫⁻ p, f p ∂dirichletLaw a') =
        (∫⁻ p, g p ∂dirichletLaw (fun i => a' i + l.count i)) * c := h g hg
    unfold a' at hm
    rw [hm] at he
    rw [← ENNReal.mul_div_cancel_right ht ht' (a := ∫⁻ p, f p * ENNReal.ofReal (p j) ∂dirichletLaw a)]
    unfold t
    rw [he, div_eq_mul_inv, div_eq_mul_inv]
    ac_rfl

/-- Conjugacy for every sample of labels from positive cells, with arbitrary
fallback on zero or infinite evidence. -/
theorem weightedUpdate_dirichlet (a : I → ℝ≥0) (l : List I) (ha : ∀ i ∈ l, 0 < a i)
    (F : Measure (I → ℝ)) :
    weightedUpdate (dirichletLaw a) (categoricalWeight l) F =
      dirichletLaw (fun i => a i + l.count i) := by
  obtain ⟨c,hc,h⟩ := exists_dirichlet_weighted_list a l ha
  have hz : (∫⁻ p, categoricalWeight l p ∂dirichletLaw a) = c := by
    simpa using h (fun _ => 1) measurable_const
  have hp : (∫⁻ p, categoricalWeight l p ∂dirichletLaw a) ∈ Ioo 0 ∞ := hz.symm ▸ hc
  ext s hs
  have hm := h (s.indicator 1) (measurable_const.indicator hs)
  have hi : (fun p => s.indicator (1 : (I → ℝ) → ℝ≥0∞) p * categoricalWeight l p) =
      s.indicator (categoricalWeight l) := by
    funext p
    by_cases hx : p ∈ s <;> simp [hx]
  rw [hi, lintegral_indicator hs, lintegral_indicator_one hs] at hm
  rw [weightedUpdate_apply hp hs, hm, hz, ENNReal.mul_div_cancel_right hc.1.ne' hc.2.ne]

end NonparametricBayes
