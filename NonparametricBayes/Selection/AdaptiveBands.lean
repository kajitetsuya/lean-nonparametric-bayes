/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.AdaptiveRisk
public import NonparametricBayes.Testing.IID

/-! # Local entropy with the actual testing radius
GV (2017), (10.5)–(10.7), pp. 273–274, and Lemma D.3,
p. 536. A strict external net with half the testing radius
can be recentered inside the layer. The lower boundary belongs
to the layer. Radii used in prior comparisons are real.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
namespace NonparametricBayes

variable {Θ X I Y : Type*} [MeasurableSpace X]

def modelBand (S : Set Θ) (d : Θ → ℝ) (w : ℝ) (j : ℕ) :=
  {θ | θ ∈ S ∧ w*stepFactor j ≤ d θ ∧ d θ < w*stepFactor (j+1)}

theorem measurableSet_modelBand [MeasurableSpace Θ] {S : Set Θ} (hS : MeasurableSet S)
    {d : Θ → ℝ} (hd : Measurable d) (w : ℝ) (j : ℕ) :
    MeasurableSet (modelBand S d w j) :=
  hS.inter ((measurableSet_le measurable_const hd).inter (measurableSet_lt hd measurable_const))

theorem modelBand_exists {S : Set Θ} {d : Θ → ℝ} {w : ℝ} (hw : 0 < w)
    {θ : Θ} (hs : θ ∈ S) (hd : w ≤ d θ) : ∃ j, θ ∈ modelBand S d w j := by
  classical
  obtain ⟨m,hm⟩ := exists_nat_gt (3*d θ/w)
  have hh : ∃ j : ℕ, d θ < w*stepFactor (j+1) := by
    refine ⟨m,?_⟩
    rw [stepFactor,Nat.cast_add_one]
    linarith [(div_lt_iff₀ hw).mp hm]
  refine ⟨Nat.find hh,hs,?_,Nat.find_spec hh⟩
  cases he : Nat.find hh with
  | zero => simpa [stepFactor] using hd
  | succ k => exact le_of_not_gt (Nat.find_min hh (show k < Nat.find hh by omega))

theorem exists_modelBand_test {S : Set Θ} {d : Θ → ℝ} {w : ℝ} (hw : 0 < w)
    {P : Measure X} {Q : Θ → Measure X} (e : Θ → Θ → ℝ) (u : Y → Θ → ℝ)
    {H ξ : ℝ}
    (htri : ∀ y, ∀ x ∈ S, ∀ z ∈ S, e x z ≤ u y x + u y z)
    (hcov : ∀ r ≥ w, ∃ C : Finset Y, (C.card:ℝ) ≤ exp H ∧
      StrictNet {z | z ∈ S ∧ d z ≤ (4/3)*r} u (ξ*r/2) C)
    {α β : ℝ → ℝ≥0∞}
    (ht : ∀ r ≥ w, ∀ x ∈ S, r ≤ d x →
      Testable P Q {z | z ∈ S ∧ e x z < ξ*r} (α r) (β r))
    (j : ℕ) :
    ∃ N : ℕ, (N:ℝ) ≤ exp H ∧ Testable P Q (modelBand S d w j)
      (N * α (w*stepFactor j)) (β (w*stepFactor j)) := by
  have hr : w ≤ w*stepFactor j := le_mul_of_one_le_right hw.le (one_le_stepFactor j)
  obtain ⟨C,hC,hc⟩ := hcov _ hr
  have hu : w*stepFactor (j+1) ≤ (4/3)*(w*stepFactor j) := by
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hw.le
    unfold stepFactor
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hn : StrictNet (modelBand S d w j) u (ξ*(w*stepFactor j)/2) C :=
    fun z hz => hc z ⟨hz.1,hz.2.2.le.trans hu⟩
  refine ⟨C.card,hC,testable_of_external_net (e := e) le_rfl hn
    (fun y _ x hx z hz => htri y x hx.1 z hz.1) ?_⟩
  intro x hx
  obtain ⟨φ,hm,hb,ha,hβ⟩ := ht _ hr x hx.1 hx.2.1
  exact ⟨φ,hm,hb,ha,fun z hz => hβ z ⟨hz.1.1,hz.2⟩⟩

end NonparametricBayes
