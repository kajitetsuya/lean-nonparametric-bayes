/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.WeightedTruncation

/-! # Deterministic truncation of an envelope class
Castillo (2017), Theorem 3, pp. 2080–2081. If every choice
of inputs gives coordinate convergence, the weighted estimate
holds eventually for all inputs satisfying one envelope.
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology
namespace NonparametricBayes

theorem eventually_all_inputs_le {D : ℕ → Type*} [∀ n, Nonempty (D n)]
    {X : ∀ n, D n → ℝ}
    (ht : ∀ y : ∀ n, D n, Tendsto (fun n => X n (y n)) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ y, |X n y| ≤ ε := by
  classical
  let y := fun n => if h : ∃ x, ε < |X n x| then h.choose else Classical.arbitrary (D n)
  filter_upwards [Metric.tendsto_nhds.mp (ht y) _ he] with n hn x
  rw [Real.dist_eq,sub_zero] at hn
  by_contra! hx
  have hv : ∃ x, ε < |X n x| := ⟨x,hx⟩
  dsimp only [y] at hn
  rw [dite_eq_left hv] at hn
  exact hn.not_ge hv.choose_spec.le

theorem eventually_weightedNull_and_abs_le {D : ℕ → Type*} [∀ n, Nonempty (D n)] {I : Type*}
    {X : ∀ n, D n → I → ℝ} {w r : I → ℝ}
    (ht : ∀ y : ∀ n, D n, ∀ i, Tendsto (fun n => X n (y n) i) atTop (𝓝 0))
    (hw : ∀ i, 0 < w i) (hr : WeightedNull w r)
    (K : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ y, (∀ i, |X n y i| ≤ K*r i) →
      WeightedNull w (X n y) ∧ ∀ i, |X n y i| ≤ ε*w i := by
  have ha : Tendsto (fun i => K*(r i/w i)) cofinite (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := K)).mul hr
  have hs : {i | ¬ K*(r i/w i) < ε}.Finite := ha.eventually (gt_mem_nhds he)
  have hf : ∀ᶠ n in atTop, ∀ i ∈ {i | ¬ K*(r i/w i) < ε}, ∀ y, |X n y i| ≤ ε*w i :=
    hs.eventually_all.mpr fun i _ => eventually_all_inputs_le (X := fun n y => X n y i)
      (fun y => ht y i) (mul_pos he (hw i))
  filter_upwards [hf] with n hn y hy
  refine ⟨weightedNull_of_bound hw hr hy,fun i => ?_⟩
  by_cases hi : K*(r i/w i) < ε
  · rw [← mul_div_assoc,div_lt_iff₀ (hw i)] at hi
    exact (hy i).trans hi.le
  exact hn i hi y

end NonparametricBayes
