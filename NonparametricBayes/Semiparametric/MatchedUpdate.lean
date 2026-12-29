/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.ConditionalMoment

/-! # A Bernstein–von Mises theorem for matched weights
L’Huillier, Travis, Castillo, and Ray, arXiv:2301.08158v2, Theorem 2.2, PDF p. 8. Both statements are filter limits. For convergence in probability take the outerLimit filter on indexed data.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.FractionalPosterior

open scoped Topology
variable {I : Type*} {l : Filter I} {X : I → Type*} [∀ i, MeasurableSpace (X i)]
    {ρ F : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (F i)]
    {w : ∀ i, X i → ℝ≥0∞} {S : ∀ i, Set (X i)} {f : ∀ i, X i → ℝ}

omit [∀ i, IsProbabilityMeasure (F i)] in
theorem exists_eventually_moment_eq_ofReal_exp {g : ∀ i, X i → ℝ≥0∞} {t c : ℝ} {d : I → ℝ}
    (hw : ∀ i, Measurable (w i)) (hf : ∀ i, Measurable (f i))
    (hm : ∀ i, MeasurableSet (S i))
    (hn : ∀ᶠ i in l, (∫⁻ x, w i x ∂ρ i) ∈ Ioo (0:ℝ≥0∞) ∞)
    (hp : Tendsto (fun i => weightedUpdate (ρ i) (w i) (F i) (S i)) l (𝓝 1))
    (hd : Tendsto d l (𝓝 0))
    (he : ∀ᶠ i in l, 0 ≤ d i ∧ matched (ρ i) (S i) (w i) (g i) (f i) t c (d i)) :
    ∃ e : I → ℝ, Tendsto e l (𝓝 0) ∧ ∀ᶠ i in l,
      moment (weightedUpdate (ρ i) (w i) (F i)) (S i) t (f i) / weightedUpdate (ρ i) (w i) (F i) (S i) =
        ENNReal.ofReal (exp (c+e i))*ratioMass (ρ i) (S i) (g i) (w i) := by
  apply exists_local hp hd
  filter_upwards [hn,he] with i hi hu
  exact ⟨hu.1,moment_bounds (hw i) (hf i) (hm i) hi hu.2⟩

theorem tendsto_matched_update {v : ℝ≥0} {g : ℝ → ∀ i, X i → ℝ≥0∞} {d : ℝ → I → ℝ}
    (hw : ∀ i, Measurable (w i)) (hf : ∀ i, Measurable (f i))
    (hm : ∀ i, MeasurableSet (S i))
    (hn : ∀ᶠ i in l, (∫⁻ x, w i x ∂ρ i) ∈ Ioo (0:ℝ≥0∞) ∞)
    (hp : Tendsto (fun i => weightedUpdate (ρ i) (w i) (F i) (S i)) l (𝓝 1))
    (hd : ∀ t, Tendsto (d t) l (𝓝 0))
    (he : ∀ t, ∀ᶠ i in l, matched (ρ i) (S i) (w i) (g t i) (f i) t ((v:ℝ)*t^2/2) (d t i))
    (hr : ∀ t, Tendsto (fun i => ratioMass (ρ i) (S i) (g t i) (w i)) l (𝓝 1)) :
    Tendsto (fun i => law (weightedUpdate (ρ i) (w i) (F i)) (hf i)) l (𝓝 (centered v)) := by
  refine tendsto_retained_gaussian hf hm ?_ fun t => ?_
  · simp_rw [fun i => prob_compl_eq_one_sub (μ := weightedUpdate (ρ i) (w i) (F i)) (hm i)]
    simpa using ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1:ℝ≥0∞))) hp
      (Or.inl ENNReal.one_ne_top)
  let c := (v:ℝ)*t^2/2
  have hu {a : I → ℝ} (ha : Tendsto a l (𝓝 c)) :
      Tendsto (fun i => ENNReal.ofReal (exp (a i))*ratioMass (ρ i) (S i) (g t i) (w i)) l
        (𝓝 (ENNReal.ofReal (exp c))) := by
    simpa only [mul_one] using ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal ha.rexp)
      (Or.inr ENNReal.one_ne_top) (hr t) (Or.inr ENNReal.ofReal_ne_top)
  have h₁ := (hd t).const_sub c
  have h₂ := (hd t).const_add c
  rw [sub_zero] at h₁
  rw [add_zero] at h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hu h₁) (hu h₂) ?_ ?_
  · filter_upwards [hn,he t] with i hi hh using
      (moment_bounds (F := F i) (hw i) (hf i) (hm i) hi hh).1
  filter_upwards [hn,he t] with i hi hh using
    (moment_bounds (F := F i) (hw i) (hf i) (hm i) hi hh).2

end NonparametricBayes.FractionalPosterior
