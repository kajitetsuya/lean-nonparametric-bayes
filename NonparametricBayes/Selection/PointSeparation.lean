/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.PrefixFactor
public import NonparametricBayes.PolyaTree.VisitError

/-! # Strong separation of a point null from an iid mixture
GV (2017), Theorem 10.24(i), p. 300. The alternative prior
can be arbitrary and need not have KL support at the null.
It suffices that it gives probability zero to laws agreeing
with the null on the determining class.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter MeasurableSpace
open scoped ENNReal Topology
namespace NonparametricBayes

variable {X Θ : Type*} [mX : MeasurableSpace X] [MeasurableSpace Θ]

theorem countable_determining (X : Type*) [m : MeasurableSpace X] [CountablyGenerated X] :
    ∃ A : Set (Set X), A.Countable ∧ (∀ s ∈ A, MeasurableSet s) ∧
      ∀ P Q : Measure X, IsProbabilityMeasure P → IsProbabilityMeasure Q →
        (∀ s ∈ A, P.real s = Q.real s) → P = Q := by
  classical
  let C := countableGeneratingSet X
  have hc : C.Countable := countable_countableGeneratingSet (α := X)
  let _ := hc.to_subtype
  let B := fun s : Finset C => ⋂ i ∈ s, i.val
  have hb : IsPiSystem (range B) := by
    rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ _
    exact ⟨s ∪ t,by ext x;simp [B];grind⟩
  have hm (s : Finset C) : MeasurableSet (B s) :=
    MeasurableSet.biInter s.countable_toSet fun i _ => measurableSet_countableGeneratingSet i.property
  have hg : m = generateFrom (range B) := by
    refine le_antisymm ((generateFrom_countableGeneratingSet (α := X)).symm.le.trans
      (generateFrom_mono ?_)) (generateFrom_le ?_)
    · intro s hs
      refine ⟨{⟨s,hs⟩},?_⟩
      ext x
      simp only [B,mem_iInter,Finset.mem_singleton,forall_eq]
    · rintro _ ⟨s,rfl⟩
      exact hm s
  refine ⟨range B,countable_range _,forall_mem_range.mpr hm,?_⟩
  intro P Q hp hq he
  refine Measure.ext_of_generateFrom_of_iUnion (range B) (fun _ => univ) hg hb
    (eq_univ_of_forall fun _ => mem_iUnion.mpr ⟨0,mem_univ _⟩)
    (fun _ => ⟨∅,by simp [B]⟩) (fun _ => measure_ne_top _ _) ?_
  intro s hs
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (he s hs)

def hitFrequency (s : Set X) (n : ℕ) (x : ℕ → X) :=
  (∑ i ∈ Finset.range n, s.indicator (1 : X → ℝ) (x i))/n

theorem measurable_hitFrequency {s : Set X} (hs : MeasurableSet s) (n : ℕ) :
    Measurable (hitFrequency s n) := by
  have hm : Measurable (s.indicator (1 : X → ℝ)) := measurable_const.indicator hs
  exact (Finset.measurable_sum _ fun i _ => hm.comp (measurable_pi_apply i)).div_const _

theorem ae_tendsto_hitFrequency (P : Measure X) [IsProbabilityMeasure P]
    {s : Set X} (hs : MeasurableSet s) :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => P),
      Tendsto (fun n => hitFrequency s n x) atTop (𝓝 (P.real s)) := by
  have ht := ae_tendsto_sample_average (P := P) (f := s.indicator 1)
    (measurable_const.indicator hs) ((integrable_const _).indicator hs)
  rw [integral_indicator_one hs] at ht
  exact ht

theorem mutuallySingular_infinitePi {P : Measure X} [IsProbabilityMeasure P]
    {q : Kernel Θ X} [IsMarkovKernel q] {p : Measure Θ}
    {A : Set (Set X)} (hc : A.Countable) (hm : ∀ s ∈ A, MeasurableSet s)
    (ha : ∀ᵐ θ ∂p, ∃ s ∈ A, (q θ).real s ≠ P.real s) :
    Measure.infinitePi (fun _ : ℕ => P) ⟂ₘ iidMixture q p := by
  let _ := hc.to_subtype
  let E := {x : ℕ → X | ∀ s : A,
    Tendsto (fun n => hitFrequency s.val n x) atTop (𝓝 (P.real s.val))}
  have he : MeasurableSet E := by
    unfold E
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun s => measurableSet_tendsto_fun
      (measurable_hitFrequency (hm s.val s.property)) measurable_const
  have ht : ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => P), x ∈ E :=
    ae_all_iff.mpr fun s => ae_tendsto_hitFrequency P (hm s.val s.property)
  have hz : iidMixture q p E = 0 := by
    rw [iidMixture,Measure.bind_apply he (independentKernel (fun _ : ℕ => q)).aemeasurable]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ha] with θ hθ
    obtain ⟨s,hs,hne⟩ := hθ
    change Measure.infinitePi (fun _ : ℕ => q θ) E = 0
    suffices hu : ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => q θ), x ∉ E by
      simp only [ae_iff,not_not] at hu
      exact hu
    filter_upwards [ae_tendsto_hitFrequency (q θ) (hm s hs)] with x hx hy
    exact hne (tendsto_nhds_unique hx (hy ⟨s,hs⟩))
  exact ⟨Eᶜ,he.compl,ae_iff.mp ht,by rwa [compl_compl]⟩

theorem ae_tendsto_pointFactor_null [CountablyGenerated X] (P : Measure X) [IsProbabilityMeasure P]
    {q : Kernel Θ X} [IsMarkovKernel q] {p : Measure Θ} [IsProbabilityMeasure p]
    (h : ∀ᵐ θ ∂p, q θ ≠ P) :
    ∀ᵐ z ∂Measure.infinitePi (fun _ : ℕ => P),
      Tendsto (fun n => pointFactor P q p n (prefixSample n z)) atTop (𝓝 ∞) := by
  obtain ⟨A,hc,hm,he⟩ := countable_determining X
  refine (tendsto_pointFactor_dichotomy P q p (mutuallySingular_infinitePi hc hm ?_)).1
  filter_upwards [h] with θ hθ
  by_contra! hn
  exact hθ (he _ _ inferInstance inferInstance hn)

end NonparametricBayes
