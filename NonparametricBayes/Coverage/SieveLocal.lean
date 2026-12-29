/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SieveFailure

/-! # The two local budgets for corrected sieve coverage
Rousseau and Szabó, arXiv:1609.05067v4, Assumptions A2–A4, PDF pp. 8–9. The ratio and evidence bounds use reference sets on which the loss budget holds at every point. A4 supplies that budget only on the part of the reference ball inside the sieve. The random center enters only through its distance from the truth.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Y} [IsProbabilityMeasure P] {ρ : ℕ → Measure X}
    [∀ i, IsProbabilityMeasure (ρ i)] {w : ℕ → Y → X → ℝ≥0∞} {S W : ℕ → Set X}
    {d : X → X → ℝ} {x : X} {c : Y → X} {L R s p : ℝ}

/-- Some weight near the truth exceeds its allowance. -/
def steep (w : ℕ → Y → X → ℝ≥0∞) (S : ℕ → Set X) (I : Finset ℕ)
    (d : X → X → ℝ) (x : X) (t : ℝ) (B : ℕ → ℝ) :=
  {y | ∃ i ∈ I, ∃ z ∈ S i, d x z ≤ t ∧ ENNReal.ofReal (exp (B i)) < w i y z}

theorem local_budget_le (I : Finset ℕ) {κ v D m : ℝ} {B V r : ℕ → ℝ}
    (hm : 0 < m) (hv : 0 ≤ v) (hD : 0 < D) (hl : ∀ i ∈ I, m ≤ (i:ℝ))
    (hw : ∀ i ∈ I, Measurable (Function.uncurry (w i)))
    (hW : ∀ i ∈ I, MeasurableSet (W i)) (hz : ∀ i ∈ I, ρ i (W i) ≠ 0)
    (hb : ∀ i ∈ I, ∀ z ∈ W i, LogWeightBudget P (fun y => w i y z) (κ*i)
      (ENNReal.ofReal (v*i)))
    (hf : ∀ᵐ y ∂P, ∀ i ∈ I, evidence (ρ i) (w i) y < ∞)
    (hS : ∀ i, MeasurableSet (S i)) (hd : ∀ t, Measurable (fun z => d z t))
    (ht : ∀ a b e, d a e ≤ d a b+d b e) (hs : ∀ a b, d a b = d b a)
    (hR : R ≤ L*s) (hr : ∀ i ∈ I, 2*s ≤ r i)
    (hp : ∀ i ∈ I, ∀ a ∈ S i, d x a ≤ R+s →
      ρ i (inside d a (r i) (S i)) ≤ ENNReal.ofReal (exp (V i))*ρ i (W i))
    (he : ∀ i ∈ I, exp (B i+V i+(κ+D)*i) ≤ p/2) :
    P ({y | L*s < d x (c y)} ∪ localFailure ρ w S I d c s p) ≤
      P {y | R < d x (c y)} +
        (ENNReal.ofReal (I.card*(v/(D^2*m))) + P (steep w S I d x (R+s) B)) := by
  refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans (add_le_add le_rfl
    ((measure_union_le _ _).trans (add_le_add
      (measure_iUnion_weakLabel_le I hm hv hD hl hw hW hz hb) le_rfl))))
  filter_upwards [hf] with y hy h
  by_cases hc : R < d x (c y)
  · exact Or.inl hc
  right
  rcases h with h|⟨i,hi,h⟩
  · exact (hc (hR.trans_lt h)).elim
  by_cases ha : y ∈ weakLabel ρ w W κ D i
  · exact Or.inl (mem_iUnion₂.mpr ⟨i,hi,ha⟩)
  refine Or.inr (by_contra fun hn => h.not_ge ?_)
  have hu : ENNReal.ofReal (exp (-((κ+D)*i)))*ρ i (W i) < ∫⁻ z, w i y z ∂ρ i := by
    rw [← neg_mul]
    exact lt_of_not_ge ha
  refine (measure_weightedUpdate_inside_le (W := W i) (b := B i) (u := (κ+D)*i) (v := V i) (hS i)
      (hd _) ht
    (hs _) (le_of_not_gt hc) (hr i hi) ⟨bot_le.trans_lt hu,hy i hi⟩ hu.le ?_ (hp i hi)).trans
    (ENNReal.ofReal_le_ofReal (he i hi))
  exact fun z hz ha => le_of_not_gt fun h => hn ⟨i,hi,z,hz,ha,h⟩

/-- The price of one label: leakage, small mass for a bad label, and missed tests. -/
def labelBudget (ρ : ℕ → Measure X) (S : ℕ → Set X) (G : Set ℕ) (d : X → X → ℝ) (x : X)
    (t : ℕ → ℝ) (β : ℕ → ℝ≥0∞) (i : ℕ) :=
  ρ i (S i)ᶜ + ((if i ∈ G then 0 else ρ i {z | z ∈ S i ∧ d z x ≤ t i}) + β i)

omit [IsProbabilityMeasure P] in
theorem lintegral_restrict_le_labelBudget {φ : Y → ℝ≥0∞} {G : Set ℕ} {t : ℕ → ℝ} {β : ℕ → ℝ≥0∞}
    {i : ℕ}
    (hS : MeasurableSet (S i)) (hd : Measurable (fun z => d z x))
    (hu : ∀ z, (∫⁻ y, w i y z ∂P) ≤ 1)
    {A : Set X} (hv : (A ∩ S i).Nonempty → ∀ z ∈ S i, t i < d z x →
      (∫⁻ y, (1-φ y)*w i y z ∂P) ≤ β i)
    (hA : i ∈ G → ∀ z ∈ A, z ∈ S i → t i < d z x) :
    (∫⁻ z in A, ∫⁻ y, (1-φ y)*w i y z ∂P ∂ρ i) ≤ labelBudget ρ S G d x t β i := by
  have hq (T : Set X) (hT : MeasurableSet T) :
      (∫⁻ z in T, ∫⁻ y, (1-φ y)*w i y z ∂P ∂ρ i) ≤ ρ i T :=
    (setLIntegral_mono' hT fun z _ => (lintegral_mono fun y =>
      mul_le_of_le_one_left bot_le tsub_le_self).trans (hu z)).trans_eq (by simp)
  rcases (A ∩ S i).eq_empty_or_nonempty with he|he
  · refine (lintegral_mono_set (t := (S i)ᶜ) fun z hz hs => ?_).trans ((hq _ hS.compl).trans le_self_add)
    exact (he ▸ (⟨hz,hs⟩ : z ∈ A ∩ S i) : z ∈ (∅ : Set X)).elim
  replace hv := hv he
  have hT : MeasurableSet {z | z ∈ S i ∧ d z x ≤ t i} := hS.inter (measurableSet_le hd measurable_const)
  have hF : MeasurableSet {z | z ∈ S i ∧ t i < d z x} := hS.inter (measurableSet_lt measurable_const hd)
  have hm : (∫⁻ z in {z | z ∈ S i ∧ t i < d z x}, ∫⁻ y, (1-φ y)*w i y z ∂P ∂ρ i) ≤ β i := by
    refine (setLIntegral_mono' hF fun z hz => hv z hz.1 hz.2).trans ?_
    rw [setLIntegral_const]
    exact mul_le_of_le_one_right bot_le prob_le_one
  unfold labelBudget
  split
  · rename_i hi
    rw [zero_add]
    refine (lintegral_mono_set (t := (S i)ᶜ ∪ {z | z ∈ S i ∧ t i < d z x}) fun z hz => ?_).trans
      ((lintegral_union_le _ _ _).trans (add_le_add (hq _ hS.compl) hm))
    by_cases h : z ∈ S i
    · exact Or.inr ⟨h,hA hi z hz h⟩
    exact Or.inl h
  refine (lintegral_mono_set (t := (S i)ᶜ ∪ ({z | z ∈ S i ∧ d z x ≤ t i} ∪
    {z | z ∈ S i ∧ t i < d z x})) fun z _ => ?_).trans ((lintegral_union_le _ _ _).trans
    (add_le_add (hq _ hS.compl) ((lintegral_union_le _ _ _).trans (add_le_add (hq _ hT) hm))))
  by_cases h : z ∈ S i
  · exact Or.inr ((le_or_gt (d z x) (t i)).imp (fun hz => ⟨h,hz⟩) fun hz => ⟨h,hz⟩)
  exact Or.inl h

end NonparametricBayes.SieveCoverage
