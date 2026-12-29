/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.CoordinateKernel
public import NonparametricBayes.Posterior.Bayes

/-! # Products of reverse disintegrations
GV (2017), §9.5.4, p. 257. A coordinate posterior tensorizes
over arbitrary products, with no global density assumption.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set MeasurableSpace
open scoped ENNReal
namespace NonparametricBayes
variable {ι : Type*} {X Y : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Y i)]
    {π : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (π i)]
    {K : ∀ i, Kernel (X i) (Y i)} [∀ i, IsMarkovKernel (K i)]

theorem coordinateKernel_apply (K : ∀ i, Kernel (X i) (Y i))
    [∀ i, IsMarkovKernel (K i)] (x : ∀ i, X i) :
    coordinateKernel K x = Measure.infinitePi (fun i => K i (x i)) := rfl

theorem measure_compProd_infinitePi_eq (I : Finset ι)
    {A : ∀ i, Set (X i)} {B : ∀ i, Set (Y i)}
    (ha : ∀ i, MeasurableSet (A i)) (hb : ∀ i, MeasurableSet (B i)) :
    (Measure.infinitePi π ⊗ₘ coordinateKernel K)
        (Set.pi (I : Set ι) A ×ˢ Set.pi (I : Set ι) B) =
      ∏ i ∈ I, (π i ⊗ₘ K i) (A i ×ˢ B i) := by
  classical
  have hA : MeasurableSet (Set.pi (I : Set ι) A) :=
    MeasurableSet.pi (Finset.countable_toSet _) (fun i _ => ha i)
  have hB : MeasurableSet (Set.pi (I : Set ι) B) :=
    MeasurableSet.pi (Finset.countable_toSet _) (fun i _ => hb i)
  let f := fun i => (A i).indicator (fun x => K i x (B i))
  have hf (i) : Measurable (f i) := ((K i).measurable_coe (hb i)).indicator (ha i)
  let F := fun y : ∀ i : I, X i => ∏ i : I, f i (y i)
  have hm : Measurable F :=
    Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
  rw [Measure.compProd_apply_prod hA hB,← lintegral_indicator hA]
  calc
    _ = ∫⁻ x, F (I.restrict x) ∂Measure.infinitePi π := by
      refine lintegral_congr fun x => ?_
      have he : F (I.restrict x) = ∏ i ∈ I, f i (x i) := by
        simpa [F,Finset.univ_eq_attach] using Finset.prod_attach I (fun i => f i (x i))
      rw [he]
      by_cases hx : x ∈ Set.pi (I : Set ι) A
      · rw [indicator_of_mem hx,coordinateKernel_apply,Measure.infinitePi_pi _ (fun i _ => hb i)]
        exact Finset.prod_congr rfl fun i hi => (indicator_of_mem (hx i hi) (fun z => K i z (B i))).symm
      rw [indicator_of_notMem hx]
      change ¬ ∀ i ∈ I, x i ∈ A i at hx
      push Not at hx
      obtain ⟨i,hi,hu⟩ := hx
      exact (Finset.prod_eq_zero hi (indicator_of_notMem hu _)).symm
    _ = _ := by
      rw [lintegral_restrict_infinitePi π hm]
      unfold F
      rw [lintegral_pi_prod (P := fun i : I => π i) (f := fun i => f i) (fun i => hf i),
        Finset.univ_eq_attach,Finset.prod_attach I (fun j => ∫⁻ y, f j y ∂π j)]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Measure.compProd_apply_prod (ha i) (hb i)]
      exact lintegral_indicator (ha i) _

theorem compProd_infinitePi_eq_map_swap {ν : ∀ i, Measure (Y i)} [∀ i, IsProbabilityMeasure (ν i)]
    {R : ∀ i, Kernel (Y i) (X i)} [∀ i, IsMarkovKernel (R i)]
    (h : ∀ i, ν i ⊗ₘ R i = (π i ⊗ₘ K i).map Prod.swap) :
    Measure.infinitePi ν ⊗ₘ coordinateKernel R =
      (Measure.infinitePi π ⊗ₘ coordinateKernel K).map Prod.swap := by
  classical
  refine ext_of_generate_finite (image2 (· ×ˢ ·) (coordinateBoxes Y) (coordinateBoxes X))
    (generateFrom_eq_prod generateFrom_coordinateBoxes_eq_pi generateFrom_coordinateBoxes_eq_pi
      isCountablySpanning_coordinateBoxes isCountablySpanning_coordinateBoxes).symm
    (isPiSystem_coordinateBoxes.prod isPiSystem_coordinateBoxes) ?_
      (by simp [Measure.map_apply measurable_swap])
  rintro _ ⟨_,⟨I,B,hB,hb,rfl⟩,_,⟨J,A,hA,ha,rfl⟩,rfl⟩
  let S := I ∪ J
  have he : univ.pi B = Set.pi (S : Set ι) B :=
    box_restrict_eq (fun i hi => hb i (fun h => hi (Finset.mem_union_left _ h)))
  have hf : univ.pi A = Set.pi (S : Set ι) A :=
    box_restrict_eq (fun i hi => ha i (fun h => hi (Finset.mem_union_right _ h)))
  have hm := (MeasurableSet.pi (Finset.countable_toSet S) (fun i _ => hB i)).prod
    (MeasurableSet.pi (Finset.countable_toSet S) (fun i _ => hA i))
  rw [he,hf,Measure.map_apply measurable_swap hm,preimage_swap_prod,
    measure_compProd_infinitePi_eq S hB hA,measure_compProd_infinitePi_eq S hA hB]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [h i,Measure.map_apply measurable_swap ((hB i).prod (hA i)),preimage_swap_prod]

theorem coordinate_posterior {ν : ∀ i, Measure (Y i)} [∀ i, IsProbabilityMeasure (ν i)]
    {R : ∀ i, Kernel (Y i) (X i)} [∀ i, IsMarkovKernel (R i)]
    (h : ∀ i, ν i ⊗ₘ R i = (π i ⊗ₘ K i).map Prod.swap) :
    IsPosterior (Measure.infinitePi π) (coordinateKernel K) (coordinateKernel R) := by
  have he := compProd_infinitePi_eq_map_swap h
  have hm : Measure.infinitePi ν = coordinateKernel K ∘ₘ Measure.infinitePi π := by
    ext s hs
    have ht := congrArg (fun μ : Measure ((∀ i, Y i) × (∀ i, X i)) => μ (s ×ˢ univ)) he
    simp only [Measure.compProd_apply_prod hs MeasurableSet.univ,
      Measure.map_apply measurable_swap (hs.prod MeasurableSet.univ),preimage_swap_prod,
      Measure.compProd_apply_prod MeasurableSet.univ hs, measure_univ,setLIntegral_const,
      one_mul,setLIntegral_univ] at ht
    rw [Measure.bind_apply hs (coordinateKernel K).aemeasurable]
    exact ht
  unfold IsPosterior
  rwa [← hm]

end NonparametricBayes
