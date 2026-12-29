/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Variational.VariationalEvent

/-! # Expected contraction after common-objective selection
Nieman and Szabó, arXiv:2504.03321v1, Theorem 2 and
(19), PDF p. 8, Appendix A.4, pp. 23–24. Separate the
component approximation, posterior label cost, hierarchical
tail, and probability of exceptional data.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes

theorem tendsto_selection_constant_zero {I : Type*} {l : Filter I} {t : I → ℝ}
    (ht : Tendsto t l atTop) (a : ℝ) :
    Tendsto (fun i => ENNReal.ofReal a / ENNReal.ofReal (t i)) l (𝓝 0) := by
  have h : Tendsto (fun i => ENNReal.ofReal (a/t i)) l (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := a)).div_atTop ht)
  refine h.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
  exact ENNReal.ofReal_div_of_pos hi

variable {I : Type*} {l : Filter I} {X Θ : I → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Θ i)]
    {P : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)]
    {Q S R V : ∀ i, Kernel (X i) (Θ i)} [∀ i, IsMarkovKernel (Q i)]
    [∀ i, IsMarkovKernel (S i)] [∀ i, IsMarkovKernel (R i)] [∀ i, IsMarkovKernel (V i)]
    {t u : I → ℝ} {A : ∀ i, Set (Θ i)} {G : ∀ i, Set (X i)}

theorem tendsto_variational_selection
    (ha : ∀ i, MeasurableSet (A i)) (hg : ∀ᶠ i in l, MeasurableSet (G i))
    (ht : Tendsto t l atTop) (hu : ∀ᶠ i in l, 0 ≤ u i)
    (he : Tendsto (fun i => P i (G i)ᶜ) l (𝓝 0))
    (hcost : Tendsto (fun i => u i/t i) l (𝓝 0))
    (hkl : Tendsto (fun i => (∫⁻ x, klDiv (Q i x) (S i x) ∂P i) / ENNReal.ofReal (t i))
      l (𝓝 0))
    {C : ℝ} (hc : 0 ≤ C)
    (hr : ∀ᶠ i in l, (∫⁻ x in G i, R i x (A i) ∂P i) ≤ ENNReal.ofReal (C*exp (-t i)))
    (hsel : ∀ᶠ i in l, ∀ᵐ x ∂(P i).restrict (G i), ∃ z : ℝ≥0∞, z ∈ Ioo (0:ℝ≥0∞) ∞ ∧
      variationalValue (Q i x) (z • R i x) ≤ variationalValue (V i x) (z • R i x) ∧
      ENNReal.ofReal (exp (-u i)) • S i x ≤ R i x) :
    Tendsto (fun i => ∫⁻ x, V i x (A i) ∂P i) l (𝓝 0) := by
  have h₁ := ENNReal.tendsto_ofReal hcost
  rw [ENNReal.ofReal_zero] at h₁
  have h₂ := (((hkl.add h₁).add (tendsto_selection_constant_zero ht (1+C))).add he)
  simp only [zero_add] at h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₂
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [hg,hu,hr,hsel,ht.eventually (eventually_gt_atTop 0)] with i hgi hui hri hi hti
  refine (selected_event_le (ha i) hgi hti hui hi).trans (add_le_add ?_ le_rfl)
  have hb : ENNReal.ofReal (exp (t i))*(∫⁻ x in G i, R i x (A i) ∂P i) ≤
      ENNReal.ofReal C := by
    refine (mul_le_mul' le_rfl hri).trans_eq ?_
    rw [← ENNReal.ofReal_mul (exp_pos _).le,mul_left_comm,← exp_add,add_neg_cancel,exp_zero,mul_one]
  rw [ENNReal.ofReal_div_of_pos hti,ENNReal.ofReal_add zero_le_one hc,ENNReal.ofReal_one]
  simp only [div_eq_mul_inv,← add_mul]
  exact mul_le_mul' (add_le_add le_rfl (add_le_add le_rfl hb)) le_rfl

/-- A sufficient comparison of unnormalized measures. The component
can be selected before or after observing the data. -/
theorem component_weight_le {Y : Type*} [MeasurableSpace Y] {S R : Measure Y}
    {w v z : ℝ≥0∞} {a b c : ℝ}
    (hw : ENNReal.ofReal (exp (-a)) ≤ w)
    (hv : ENNReal.ofReal (exp (-b)) ≤ v)
    (hz : z ≤ ENNReal.ofReal (exp c))
    (h : (w*v) • S ≤ z • R) :
    ENNReal.ofReal (exp (-(a+b+c))) • S ≤ R := by
  intro D
  have hh := h D
  rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul] at hh
  have ht := ((mul_le_mul' (mul_le_mul' hw hv) le_rfl).trans hh).trans (mul_le_mul' hz le_rfl)
  rw [smul_apply,smul_eq_mul]
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (exp_pos c)).ne'
    ENNReal.ofReal_ne_top).mp
  rw [← mul_assoc,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,
    show c + -(a+b+c) = -a + -b by ring,exp_add,ENNReal.ofReal_mul (exp_pos _).le]
  exact ht

end NonparametricBayes
