/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.UniformPenalty

/-! # Transfer joint test bounds through an independent extension
GV (2017), Theorem 12.2, pp. 364–365, Both centers have the same measurable charge.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.OuterTest

open BridgeLimit
attribute [local instance] isProbabilityMeasure_exponentials

variable {X I Ω U V : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace U]
    [MeasurableSpace V] {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure U}
    [IsProbabilityMeasure Q] {R : Measure V} [IsProbabilityMeasure R]

omit [IsProbabilityMeasure Q] in
theorem jointBound_add_ofReal (Y : Ω × V → I → ℝ) {X' : Ω × U → I → ℝ} {b : GoalMean I}
    {r : Ω → ℝ≥0∞} (h : JointBound P Q X' b r) {proj : V → U}
    (hp : MeasurePreserving proj R Q) {e : Ω × V → ℝ} (he : Measurable e)
    {c : Ω → ℝ} (hi : ∀ x, Integrable (fun v => e (x,v)) R ∧
      (∫ v, e (x,v) ∂R) = c x)
    (hl : ∀ᵐ z ∂P.prod R, 0 ≤ e z ∧ ∀ i, |Y z i-X' (z.1,proj z.2) i| ≤ e z) :
    JointBound P R Y b (fun x => r x + ENNReal.ofReal (c x)) := by
  obtain ⟨B,J,hj,hb,hh,hr⟩ := h
  let f := Prod.map (id : Ω → Ω) proj
  have hf : MeasurePreserving f (P.prod R) (P.prod Q) := (MeasurePreserving.id P).prod hp
  refine ⟨fun φ => B φ ∘ f,fun z => J (f z)+e z,(hj.comp hf.measurable).add he,
    fun φ ht => ⟨(hb φ ht).1.comp hf.measurable,fun _ => (hb φ ht).2 _⟩,?_,?_⟩
  · filter_upwards [hf.quasiMeasurePreserving.ae hh,hl] with z hz h' φ ht
    exact (abs_sub_le _ (φ (X' (f z))) _).trans
      ((add_le_add (ht.2 _ _ _ h'.1 h'.2) (hz φ ht)).trans_eq (add_comm _ _))
  filter_upwards [hr] with x hx
  have hi' : Integrable (fun v => J (f (x,v))) R := hp.integrable_comp_of_integrable hx.1
  have hmap (g : Ω × U → ℝ) (hg : Measurable g) :
      (∫ v, g (f (x,v)) ∂R) = ∫ u, g (x,u) ∂Q := by
    rw [← hp.map_eq,integral_map hp.measurable.aemeasurable
      (show Measurable (fun u => g (x,u)) from hg.comp measurable_prodMk_left).aestronglyMeasurable]
    rfl
  refine ⟨hi'.add (hi x).1,fun φ ht => ?_⟩
  simp only [Function.comp_apply]
  rw [integral_add hi' (hi x).1,(hi x).2,hmap _ hj,hmap _ (hb φ ht).1,← add_assoc]
  exact ENNReal.ofReal_add_le.trans (add_le_add (hx.2 φ ht) le_rfl)

variable {α : Measure X} [IsFiniteMeasure α]
    {D : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D] {G : X → ℝ}
    {f : I → X → ℝ} {A : Set X} {n : ℕ} {x : Ω → Fin n → X}

theorem jointBound_posteriorSpace (h : IsDirichletProcess α D)
    (ha : MeasurableSet A) (h₀ : α Aᶜ = 0) (hg : Measurable G)
    (hi : Integrable G α) (hn : ∀ z, 0 ≤ G z)
    (hf : ∀ j, Measurable (f j)) (hF : ∀ z ∈ A, ∀ j, |f j z| ≤ G z)
    (hx : Measurable x) (hgood : ∀ᵐ ω ∂P, ∀ i, x ω i ∈ A)
    {M : Ω → Measure (ProbabilityMeasure X)} [∀ ω, IsProbabilityMeasure (M ω)]
    (hM : ∀ ω, IsDirichletProcess (α+∑ j, Measure.dirac (x ω j)) (M ω))
    (i : Fin n) (a : Bool) {b : GoalMean I} {r : Ω → ℝ≥0∞}
    (hw : JointBound P (exponentials n) (fun z => bootstrap (x z.1) i f z.2) b r) :
    JointBound P (posteriorSpace D (α.real univ) n)
      (fun z => BridgeLimit.posterior (x z.1) i f (M z.1) a z.2) b
      (fun ω => r ω + ENNReal.ofReal (penalty α D G (x ω))) := by
  have hp := Nat.zero_lt_of_lt i.isLt
  have := isProbabilityMeasure_posteriorSpace h hp
  refine jointBound_add_ofReal _ hw (measurePreserving_snd_fst h hp)
    (correction_measurable α D hg (hx.comp measurable_fst) measurable_snd)
    (fun ω => correction_mean h i (x ω) hg hi hn) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hgood,
    Measure.quasiMeasurePreserving_snd.ae (valid_ae h ha h₀ hi i)] with z hz hw'
  refine ⟨?_,abs_posterior_le_correction h ha h₀ hg hi hn hf hF hz (hM _) i a hw'⟩
  have hgt := weighted_good hz ha hg i hw'.2.2.2.2
  change 0 ≤ correction α D G (x z.1) z.2
  rw [correction,← hgt.2.2]
  exact mul_nonneg (sqrt_nonneg _) (add_nonneg (mul_nonneg
    (add_nonneg (atMeasure_nonneg hn _) (atMeasure_nonneg hn _)) hw'.2.2.1.1)
    (charge_nonneg _ _ _ hn))

end NonparametricBayes.OuterTest
