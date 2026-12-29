/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.SpeciesSampling.SamplingFormula
public import NonparametricBayes.SpeciesSampling.PointFrequencies

/-! # Labels for the blocks of an exchangeable partition
Give the blocks of a random partition of the natural numbers independent labels with a common law. If the partition is exchangeable, then so is the sequence of labels. If the law of the labels has no atoms, then the ties in the sequence recover the partition. This is the construction in the proof of Theorem 14.7 of Ghosal and van der Vaart (2017), p. 440.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology Classical
namespace NonparametricBayes.RandomPartition

/-- The partition of the first `n` numbers which a partition of all numbers induces. -/
def restrictPartition (n : ℕ) (s : Setoid ℕ) : Setoid (Fin n) := Setoid.comap Fin.val s

theorem measurable_restrictPartition (n : ℕ) : Measurable (restrictPartition n) :=
  measurable_partition fun a b => measurableSet_setOf_rel a.val b.val

/-- The smallest number in the block of a number. -/
def firstMember (s : Setoid ℕ) (i : ℕ) : ℕ := Nat.find (⟨i,s.refl i⟩ : ∃ k, s k i)

theorem firstMember_related (s : Setoid ℕ) (i : ℕ) : s (firstMember s i) i := Nat.find_spec (⟨i,s.refl i⟩ : ∃ k, s k i)

theorem firstMember_eq_iff (s : Setoid ℕ) (i j : ℕ) : firstMember s i = firstMember s j ↔ s i j := by
  constructor
  · intro h
    exact s.trans (s.symm (firstMember_related s i)) (h ▸ firstMember_related s j)
  · intro h
    refine le_antisymm (Nat.find_min' _ ?_) (Nat.find_min' _ ?_)
    · exact s.trans (firstMember_related s j) (s.symm h)
    · exact s.trans (firstMember_related s i) h

theorem measurable_firstMember (i : ℕ) : Measurable fun s : Setoid ℕ => firstMember s i :=
  measurable_find _ fun k => measurableSet_setOf_rel k i

variable {S : Type*} [MeasurableSpace S]

/-- The label of a number is the label at the smallest number in its block. -/
def labelBlocks (z : Setoid ℕ × (ℕ → S)) (i : ℕ) : S := z.2 (firstMember z.1 i)

theorem measurable_labelBlocks : Measurable (labelBlocks (S := S)) := by
  refine Measurable.of_eval fun i => ?_
  have h : Measurable fun p : ℕ × (ℕ → S) => p.2 p.1 := measurable_from_prod_countable_right fun k => measurable_pi_apply k
  exact h.comp (((measurable_firstMember i).comp measurable_fst).prodMk measurable_snd)

/-- The law of independent labels on the blocks of a partition. -/
def blockLabels {ι : Type*} [Fintype ι] (G : Measure S) (r : Setoid ι) : Measure (ι → S) :=
  (Measure.pi fun _ : Quotient r => G).map fun z i => z (Quotient.mk r i)

variable (G : Measure S) [IsProbabilityMeasure G]

theorem measurable_blocks {ι : Type*} (r : Setoid ι) : Measurable fun (z : Quotient r → S) (i : ι) => z (Quotient.mk r i) :=
  Measurable.of_eval fun i => measurable_pi_apply (Quotient.mk r i)

theorem map_comp_eq_blockLabels {ι : Type*} [Fintype ι] (r : Setoid ι) (σ : Equiv.Perm ι) :
    (blockLabels G r).map (fun x => x ∘ σ) = blockLabels G (Setoid.comap σ r) := by
  have hs : Measurable fun x : ι → S => x ∘ σ := Measurable.of_eval fun j => measurable_pi_apply (σ j)
  let e : Quotient (Setoid.comap σ r) ≃ Quotient r := Quotient.congr σ fun _ _ => Iff.rfl
  have h := (measurePreserving_piCongrLeft (fun _ : Quotient r => G) e).map_eq
  rw [blockLabels,blockLabels,← h,Measure.map_map (measurable_blocks r) (MeasurableEquiv.measurable _),Measure.map_map hs ((measurable_blocks r).comp (MeasurableEquiv.measurable _))]
  congr 1
  funext z i
  exact Equiv.piCongrLeft_apply_apply (fun _ : Quotient r => S) e z (Quotient.mk (Setoid.comap σ r) i)

/-- Independent labels at the smallest numbers of the blocks are independent labels on the blocks. -/
theorem map_prefixSample_eq_blockLabels (s : Setoid ℕ) (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ => G).map (fun y => prefixSample n (labelBlocks (s,y))) = blockLabels G (restrictPartition n s) := by
  let c : Quotient (restrictPartition n s) → ℕ := Quotient.lift (fun i : Fin n => firstMember s i) fun i j h => (firstMember_eq_iff s i j).mpr h
  have hc : Function.Injective c := by
    rintro ⟨i⟩ ⟨j⟩ h
    exact Quotient.sound ((firstMember_eq_iff s i j).mp h)
  have hi := (iIndepFun_infinitePi (P := fun _ : ℕ => G) (X := fun _ => id) fun _ => measurable_id).precomp hc
  have hm : Measurable fun (y : ℕ → S) (q : Quotient (restrictPartition n s)) => y (c q) := Measurable.of_eval fun q => measurable_pi_apply (c q)
  have h : (Measure.infinitePi fun _ : ℕ => G).map (fun y q => y (c q)) = Measure.pi fun _ : Quotient (restrictPartition n s) => G := by
    have h₁ := (iIndepFun_iff_map_fun_eq_pi_map fun q => (measurable_pi_apply (c q)).aemeasurable).mp hi
    refine h₁.trans (congrArg Measure.pi (funext fun q => ?_))
    exact Measure.infinitePi_map_eval (fun _ : ℕ => G) (c q)
  rw [blockLabels,← h,Measure.map_map (measurable_blocks _) hm]
  rfl

/-- The sequence of labels of an exchangeable partition is exchangeable. -/
theorem labels_exchangeable {ρ : Measure (Setoid ℕ)} [IsProbabilityMeasure ρ] (hρ : ∀ n, IsExchangeable (ρ.map (restrictPartition n))) :
    Exchangeable.IsExchangeable ((ρ.prod (Measure.infinitePi fun _ : ℕ => G)).map labelBlocks) := by
  intro n σ
  have hl := measurable_labelBlocks (S := S)
  have hp := measurable_prefixSample S n
  have hs : Measurable fun x : Fin n → S => x ∘ σ := Measurable.of_eval fun j => measurable_pi_apply (σ j)
  have hr := measurable_restrictPartition n
  have h₁ {A : Set (Fin n → S)} (hA : MeasurableSet A) :
      (((ρ.prod (Measure.infinitePi fun _ : ℕ => G)).map labelBlocks).map (prefixSample n)) A = ∫⁻ r, blockLabels G r A ∂ρ.map (restrictPartition n) := by
    rw [Measure.map_map hp hl,Measure.map_apply (hp.comp hl) hA,Measure.prod_apply ((hp.comp hl) hA),lintegral_map .of_discrete hr]
    refine lintegral_congr fun s => ?_
    have h₂ : Measurable fun y : ℕ → S => prefixSample n (labelBlocks (s,y)) := (hp.comp hl).comp measurable_prodMk_left
    rw [← map_prefixSample_eq_blockLabels G s n,Measure.map_apply h₂ hA]
    rfl
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply hs hA,h₁ (hs hA),h₁ hA]
  have h₂ : Measurable (Setoid.comap σ : Setoid (Fin n) → Setoid (Fin n)) := .of_discrete
  conv_rhs => rw [← hρ n σ,lintegral_map .of_discrete h₂]
  refine lintegral_congr fun r => ?_
  rw [← map_comp_eq_blockLabels,Measure.map_apply hs hA]

/-- If the law of the labels has no atoms, then the ties between the labels are the blocks of the partition. -/
theorem ae_labelBlocks_eq_iff_rel [StandardBorelSpace S] [NullSingletonClass G] :
    ∀ᵐ y ∂Measure.infinitePi (fun _ : ℕ => G), ∀ (s : Setoid ℕ) (i j : ℕ), labelBlocks (s,y) i =
      labelBlocks (s,y) j ↔ s i j := by
  filter_upwards [Exchangeable.ae_measure_singleton_ne_zero G] with y hy s i j
  rw [← firstMember_eq_iff]
  constructor
  · intro h
    by_contra hn
    exact hy _ _ hn h (measure_singleton _)
  · exact fun h => congrArg y h

end NonparametricBayes.RandomPartition
