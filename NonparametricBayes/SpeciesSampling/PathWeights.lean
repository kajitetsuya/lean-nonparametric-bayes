/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.SpeciesSampling.SpeciesPosterior

/-! # Partition probabilities of a species sampling process
GV (2017), Corollary 14.14, p. 451. The probability of a partition of the observations is the mean of a product of powers of the weights and of the masses that are left when a new species appears. The weights are in size-biased order, and the locations have a law without atoms.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Classical
namespace NonparametricBayes.SpeciesSampling
open scoped RandomPartition

/-- The number of observations with the label `k`. -/
def labelCount {n : ℕ} (c : Fin n → ℕ) (k : ℕ) : ℕ := (Finset.univ.filter fun i => c i = k).card

theorem labelCount_succ {n : ℕ} (c : Fin (n+1) → ℕ) (k : ℕ) :
    labelCount c k = labelCount (fun i : Fin n => c i.castSucc) k+if c (Fin.last n) = k then 1 else 0 := by
  simp only [labelCount,Finset.card_filter,Fin.sum_univ_castSucc]

theorem height_succ {n : ℕ} (c : Fin (n+1) → ℕ) : height c = max (height fun i : Fin n => c i.castSucc) (c (Fin.last n)+1) := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (max_le (Finset.sup_le fun i _ => lt_height c i.castSucc) (lt_height c _))
  refine Fin.lastCases (le_max_right _ _) (fun i => ?_) i
  exact (Nat.succ_le_of_lt (lt_height (fun i : Fin n => c i.castSucc) i)).trans (le_max_left _ _)

theorem labelCount_pos {n : ℕ} {c : Fin n → ℕ} (h : IsPath c) {k : ℕ} (hk : k < height c) : 0 < labelCount c k := by
  obtain ⟨i,hi⟩ := h.exists_label_eq hk
  exact Finset.card_pos.mpr ⟨i,by simp [hi]⟩

theorem labelCount_eq_zero {n : ℕ} (c : Fin n → ℕ) : labelCount c (height c) = 0 :=
  Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ => (lt_height c i).ne)

/-- The probability of the labels given the weights, as in the display of Theorem 14.18. The factor with `k = 0` in the last product is the total mass. -/
theorem pathWeight_eq {E : Type*} (u : E → ℝ≥0∞) (y : ℕ → E) {n : ℕ} {c : Fin n → ℕ} (h : IsPath c) :
    pathWeight u y c = (∏ k ∈ Finset.range (height c), u (y k)^(labelCount c k-1))*∏ k ∈ Finset.range (height c), tailMass u y k := by
  induction n with
  | zero => simp [pathWeight,height]
  | succ n ih =>
    let c' : Fin n → ℕ := fun i => c i.castSucc
    have hc : pathWeight u y c = pathWeight u y c'*if c (Fin.last n) < height c' then u (y (c (Fin.last n))) else if c (Fin.last n) = height c' then tailMass u y (height c') else 0 := rfl
    rw [hc,ih h.1]
    by_cases h₁ : c (Fin.last n) < height c'
    · have h₂ : height c = height c' := (height_succ c).trans (max_eq_left h₁)
      have h₃ : ∏ k ∈ Finset.range (height c'), u (y k)^(labelCount c k-1) = (∏ k ∈ Finset.range (height c'), u (y k)^(labelCount c' k-1))*u (y (c (Fin.last n))) := by
        have h₄ (k : ℕ) (hk : k ∈ Finset.range (height c')) : u (y k)^(labelCount c k-1) = u (y k)^(labelCount c' k-1)*if c (Fin.last n) = k then u (y k) else 1 := by
          have h₅ : 0 < labelCount c' k := labelCount_pos h.1 (Finset.mem_range.mp hk)
          have h₆ : labelCount c k = labelCount c' k+if c (Fin.last n) = k then 1 else 0 := labelCount_succ c k
          rw [h₆]
          split_ifs
          · rw [← pow_succ]
            exact congrArg _ (by omega)
          · rw [mul_one,Nat.add_zero]
        rw [Finset.prod_congr rfl h₄,Finset.prod_mul_distrib,Finset.prod_ite_eq,ite_eq_left (Finset.mem_range.mpr h₁)]
      rw [ite_eq_left h₁,h₂,h₃]
      ring
    · have h₂ : c (Fin.last n) = height c' := le_antisymm h.2 (not_lt.mp h₁)
      have h₃ : height c = height c'+1 := (height_succ c).trans (by rw [h₂]; exact max_eq_right (Nat.le_succ _))
      have h₄ (k : ℕ) (hk : k ∈ Finset.range (height c')) : u (y k)^(labelCount c k-1) = u (y k)^(labelCount c' k-1) := by
        rw [labelCount_succ c k,ite_eq_right (h₂ ▸ (Finset.mem_range.mp hk).ne'),Nat.add_zero]
      have h₅ : labelCount c (height c') = 1 := by
        have h₆ : labelCount c' (height c') = 0 := labelCount_eq_zero c'
        rw [labelCount_succ c,ite_eq_left h₂]
        exact congrArg (·+1) h₆
      rw [ite_eq_right h₁,ite_eq_left h₂,h₃,Finset.prod_range_succ,Finset.prod_range_succ,Finset.prod_congr rfl h₄,h₅,Nat.sub_self,pow_zero,mul_one,mul_assoc]

theorem blockLabels_castSucc {n : ℕ} (r : Setoid (Fin (n+1))) (i : Fin n) : blockLabels r i.castSucc = blockLabels (Setoid.comap Fin.castSucc r) i := by
  simp [blockLabels]

theorem blockLabels_eq_dite {n : ℕ} (r : Setoid (Fin (n+1))) : blockLabels r (Fin.last n) =
    if h : ∃ i : Fin n, r i.castSucc (Fin.last n) then blockLabels (Setoid.comap Fin.castSucc r) h.choose else height (blockLabels (Setoid.comap Fin.castSucc r)) := by
  conv_lhs => unfold blockLabels
  rw [Fin.snoc_last]

theorem isPath_blockLabels {n : ℕ} (r : Setoid (Fin n)) : IsPath (blockLabels r) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    have h₀ : (fun i : Fin n => blockLabels r i.castSucc) = blockLabels (Setoid.comap Fin.castSucc r) := funext (blockLabels_castSucc r)
    refine ⟨h₀ ▸ ih _,?_⟩
    rw [h₀,blockLabels_eq_dite]
    split_ifs with h
    · exact (lt_height _ _).le
    · exact le_rfl

/-- The blocks of a partition are the ties of its labels. -/
theorem ker_blockLabels_eq {n : ℕ} (r : Setoid (Fin n)) : Setoid.ker (blockLabels r) = r := by
  induction n with
  | zero => exact Setoid.ext fun i => i.elim0
  | succ n ih =>
    let r' := Setoid.comap Fin.castSucc r
    have h₀ (i : Fin n) : blockLabels r i.castSucc = blockLabels r' i := blockLabels_castSucc r i
    have h₁ (i j : Fin n) : blockLabels r' i = blockLabels r' j ↔ r i.castSucc j.castSucc := iff_of_eq (congrArg (fun s : Setoid (Fin n) => s i j) (ih r'))
    have h₂ (i : Fin n) : blockLabels r i.castSucc = blockLabels r (Fin.last n) ↔ r i.castSucc (Fin.last n) := by
      rw [h₀,blockLabels_eq_dite]
      split_ifs with h
      · rw [h₁]
        exact ⟨fun h₄ => r.trans h₄ h.choose_spec,fun h₄ => r.trans h₄ (r.symm h.choose_spec)⟩
      · exact iff_of_false (lt_height _ i).ne fun h₄ => h ⟨i,h₄⟩
    refine Setoid.ext fun i j => ?_
    change blockLabels r i = blockLabels r j ↔ r i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · exact iff_of_true rfl (r.refl _)
    · exact eq_comm.trans ((h₂ j).trans ⟨r.symm,r.symm⟩)
    · exact h₂ i
    · rw [h₀,h₀]
      exact h₁ i j

variable {S : Type*} [MeasurableSpace S]

/-- The law of the partition of the observations under a proper species sampling prior. -/
theorem measure_bind_speciesLaw_eq_pathProbability [StandardBorelSpace S] {ρ : Measure (ℕ → ℝ≥0∞)}
    [IsProbabilityMeasure ρ] (hs : SwapInvariant ρ id) (h₁ : ∀ᵐ w ∂ρ, ∑' i, w i = 1)
    (G : Measure S) [IsProbabilityMeasure G] [NullSingletonClass G] {n : ℕ} (r : Setoid (Fin n)) :
    ((finiteExperiment fun _ : Fin n => sampleOnce S) ∘ₘ speciesLaw ρ G) {x | Setoid.ker x = r} = pathProbability ρ (blockLabels r) := by
  let K : Kernel (ProbabilityMeasure S) (Fin n → S) := finiteExperiment fun _ : Fin n => sampleOnce S
  have hA : MeasurableSet {x : Fin n → S | Setoid.ker x = r} := measurable_ties (measurableSet_singleton r)
  let F (p : ProbabilityMeasure S × (Fin n → S)) : ℝ≥0∞ := {x : Fin n → S | Setoid.ker x = r}.indicator 1 p.2
  have hF : Measurable F := (measurable_one.indicator hA).comp measurable_snd
  have hinj : ∀ᵐ z ∂ρ.prod (locations G), Function.Injective z.2 := by
    refine Measure.quasiMeasurePreserving_snd.ae ?_
    filter_upwards [Exchangeable.ae_measure_singleton_ne_zero G] with θ hθ i j h
    by_contra hij
    exact hθ i j hij h (measure_singleton _)
  have h₂ : (K ∘ₘ speciesLaw ρ G) {x | Setoid.ker x = r} = ∑' c : Fin n → ℕ, ∫⁻ z, pathWeight id z.1 c*F (draw z,fun i => z.2 (c i)) ∂ρ.prod (locations G) := by
    have hi : Measurable ({x : Fin n → S | Setoid.ker x = r}.indicator (1 : (Fin n → S) → ℝ≥0∞)) := measurable_one.indicator hA
    rw [← lintegral_indicator_one hA,Measure.lintegral_bind K.aemeasurable hi.aemeasurable]
    unfold speciesLaw
    rw [lintegral_map hi.lintegral_kernel measurable_draw]
    exact species_joint_eq hs h₁ G hF
  have hker {θ : ℕ → S} (hθ : Function.Injective θ) (c : Fin n → ℕ) : (Setoid.ker fun i => θ (c i)) = Setoid.ker c := Setoid.ext fun i j => hθ.eq_iff
  refine h₂.trans ((tsum_eq_single (blockLabels r) fun c hc => ?_).trans ?_)
  · refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hinj] with z hz
    by_cases h : IsPath c
    · have h₃ : (fun i => z.2 (c i)) ∉ {x : Fin n → S | Setoid.ker x = r} :=
        fun h₃ => hc
          ((blockLabels_eq h).symm.trans (congrArg blockLabels ((hker hz c).symm.trans h₃)))
      exact (congrArg _ (indicator_of_notMem h₃ _)).trans (mul_zero _)
    · rw [pathWeight_eq_zero id z.1 h,zero_mul]
  · have hw : Measurable fun w : ℕ → ℝ≥0∞ => pathWeight id w (blockLabels r) := measurable_pathWeight measurable_id _
    have h₃ : ∫⁻ z, pathWeight id z.1 (blockLabels r) ∂ρ.prod (locations G) = pathProbability ρ (blockLabels r) := by
      have hw' : Measurable fun z : (ℕ → ℝ≥0∞) × (ℕ → S) => pathWeight id z.1 (blockLabels r) := hw.comp measurable_fst
      rw [lintegral_prod _ hw'.aemeasurable]
      exact lintegral_congr fun w => by simp
    refine (lintegral_congr_ae ?_).trans h₃
    filter_upwards [hinj] with z hz
    have h₄ : (fun i => z.2 (blockLabels r i)) ∈ {x : Fin n → S | Setoid.ker x = r} :=
        (hker hz _).trans (ker_blockLabels_eq r)
    exact (congrArg _ (indicator_of_mem h₄ _)).trans (mul_one _)

/-- Corollary 14.14 for a proper process, in the form (14.11). The labels `blockLabels r` number the blocks of the partition `r` in order of appearance. -/
theorem measure_bind_speciesLaw_eq [StandardBorelSpace S] {ρ : Measure (ℕ → ℝ≥0∞)}
    [IsProbabilityMeasure ρ] (hs : SwapInvariant ρ id) (h₁ : ∀ᵐ w ∂ρ, ∑' i, w i = 1)
    (G : Measure S) [IsProbabilityMeasure G] [NullSingletonClass G] {n : ℕ} (r : Setoid (Fin n)) :
    ((finiteExperiment fun _ : Fin n => sampleOnce S) ∘ₘ speciesLaw ρ G) {x | Setoid.ker x = r} =
      ∫⁻ w, (∏ k ∈ Finset.range (height (blockLabels r)), w k^(labelCount (blockLabels r) k-1))*∏ k ∈ Finset.range (height (blockLabels r)), (1-∑ i ∈ Finset.range k, w i) ∂ρ := by
  rw [measure_bind_speciesLaw_eq_pathProbability hs h₁ G r]
  refine lintegral_congr_ae ?_
  filter_upwards [h₁] with w hw
  rw [pathWeight_eq id w (isPath_blockLabels r)]
  refine congrArg _ (Finset.prod_congr rfl fun k _ => ?_)
  have h₂ : ∑ i ∈ Finset.range k, w i+tailMass id w k = 1 := (Summable.sum_add_tsum_nat_add' (f := w) (k := k) CompleteLattice.summable).trans hw
  have h₃ : ∑ i ∈ Finset.range k, w i ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (h₂ ▸ le_self_add)
  rw [← h₂]
  exact (ENNReal.add_sub_cancel_left h₃).symm

end NonparametricBayes.SpeciesSampling
