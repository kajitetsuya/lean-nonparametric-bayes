/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.SpeciesSampling.SpeciesPosterior
public import NonparametricBayes.SpeciesSampling.DeFinetti
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-! # Weights in size-biased order
GV (2017), Definition 14.12 and Lemma 14.15, pp. 448–452. Size-biased picks choose indices one after another without replacement, with probabilities proportional to the weights that are left. A random sequence of weights with sum one is in size-biased order if its first `k` weights and the weights of its first `k` picks have the same law, for every `k`. With finitely many species, `k` picks are possible only if mass is left before each of them, and the laws are compared on this event. Size-biased order is equivalent to the symmetry condition of the source, and to the condition for exchanges of neighbors that the sequential scheme uses. The source states the lemma for a random probability vector with a positive first weight, and its proof uses the positive first weight to exclude a sum below one. Here the sum is one by assumption, and a positive first weight is then a consequence of either condition.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Classical
namespace NonparametricBayes.SpeciesSampling

/-- The mass that is left before the pick `j`. -/
def residual {k : ℕ} (x : Fin k → ℝ≥0∞) (j : Fin k) : ℝ≥0∞ := 1-∑ i ∈ Finset.Iio j, x i

theorem measurable_residual {k : ℕ} (j : Fin k) : Measurable fun x : Fin k → ℝ≥0∞ => residual x j :=
  measurable_const.sub (Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i)

/-- Definition 14.12. The first `k` weights have the law of the weights of the first `k` size-biased picks, on the event that mass is left before each pick. The picks `J` have the probability on the left side, given the weights, as in the algorithm on p. 449. The definition is meant for weights with sum one. With infinitely many positive weights the event is almost sure. A sequence with finitely many species is filled up with zeros, and the condition for all `k` then implies that the zeros come last. -/
def IsSizeBiased (ρ : Measure (ℕ → ℝ≥0∞)) : Prop :=
  ∀ k, ∀ g : (Fin k → ℝ≥0∞) → ℝ≥0∞, Measurable g →
    ∑' J : Fin k ↪ ℕ, ∫⁻ w, (∏ j, w (J j)/residual (fun i => w (J i)) j)*g (fun j => w (J j)) ∂ρ =
      ∫⁻ w, if ∀ j, residual (fun i : Fin k => w i) j ≠ 0 then g (fun j => w j) else 0 ∂ρ

/-- The condition of Lemma 14.15. The law of the first `k` weights with the density `∏ j, residual j` is symmetric, for every `k`. The factor for the first pick is one. -/
def IsPickSymmetric (ρ : Measure (ℕ → ℝ≥0∞)) : Prop :=
  ∀ k, ∀ g : (Fin k → ℝ≥0∞) → ℝ≥0∞, Measurable g → ∀ σ : Equiv.Perm (Fin k),
    ∫⁻ w, (∏ j, residual (fun i : Fin k => w i) j)*g (fun j => w (σ j)) ∂ρ = ∫⁻ w, (∏ j, residual (fun i : Fin k => w i) j)*g (fun j => w j) ∂ρ

theorem residual_antitone {k : ℕ} (x : Fin k → ℝ≥0∞) {i j : Fin k} (h : i ≤ j) : residual x j ≤ residual x i :=
  tsub_le_tsub_left (Finset.sum_le_sum_of_subset (Finset.Iio_subset_Iio h)) _

theorem residual_ne_top {k : ℕ} (x : Fin k → ℝ≥0∞) (j : Fin k) : residual x j ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self

theorem residual_eq_tailMass {w : ℕ → ℝ≥0∞} (hw : ∑' i, w i = 1) {k : ℕ} (j : Fin k) :
    residual (fun i : Fin k => w i) j = tailMass id w j := by
  have h₁ : ∑ i ∈ Finset.Iio j, w i = ∑ i ∈ Finset.range j, w i := by
    refine Finset.sum_bij (fun i _ => (i : ℕ)) (fun i hi => Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_Iio.mp hi))) (fun _ _ _ _ h => Fin.ext h) (fun i hi => ?_) fun _ _ => rfl
    exact ⟨⟨i,(Finset.mem_range.mp hi).trans j.2⟩,Finset.mem_Iio.mpr (Finset.mem_range.mp hi),rfl⟩
  have h₂ : ∑ i ∈ Finset.range j, w i+tailMass id w j = 1 := (Summable.sum_add_tsum_nat_add' (f := w) (k := j) CompleteLattice.summable).trans hw
  have h₃ : ∑ i ∈ Finset.range j, w i ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (h₂ ▸ le_self_add)
  unfold residual
  rw [h₁,← h₂]
  exact ENNReal.add_sub_cancel_left h₃

theorem le_residual {w : ℕ → ℝ≥0∞} (hw : ∑' i, w i = 1) {k : ℕ} (J : Fin k ↪ ℕ) (j : Fin k) : w (J j) ≤ residual (fun i => w (J i)) j := by
  have h₁ : ∑ i ∈ Finset.Iic j, w (J i) ≤ 1 := by
    rw [← hw,← Finset.sum_map _ J w]
    exact sum_le_tsum _
  have h₂ : w (J j)+∑ i ∈ Finset.Iio j, w (J i) ≤ 1 := by
    rwa [← Finset.insert_Iio j,Finset.sum_insert (by simp)] at h₁
  exact ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans h₂)) h₂

variable {ρ : Measure (ℕ → ℝ≥0∞)}

/-- The law with the density `∏ j, residual j` is the sum over all picks. This is the measure of Lemma 14.15. -/
theorem IsSizeBiased.picks_eq (h : IsSizeBiased ρ) (h₁ : ∀ᵐ w ∂ρ, ∑' i, w i = 1) {k : ℕ}
    {g : (Fin k → ℝ≥0∞) → ℝ≥0∞} (hg : Measurable g) :
    ∑' J : Fin k ↪ ℕ, ∫⁻ w, (∏ j, w (J j))*g (fun j => w (J j)) ∂ρ = ∫⁻ w, (∏ j, residual (fun i : Fin k => w i) j)*g (fun j => w j) ∂ρ := by
  have hm : Measurable fun x : Fin k → ℝ≥0∞ => (∏ j, residual x j)*g x := (Finset.measurable_fun_prod _ fun j _ => measurable_residual j).mul hg
  have h₀ (w : ℕ → ℝ≥0∞) : (if ∀ j, residual (fun i : Fin k => w i) j ≠ 0 then (∏ j, residual (fun i : Fin k => w i) j)*g (fun j => w j) else 0) =
      (∏ j, residual (fun i : Fin k => w i) j)*g (fun j => w j) := by
    split_ifs with h₂
    · rfl
    · push Not at h₂
      obtain ⟨j,hj⟩ := h₂
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hj,zero_mul]
  have h₃ := h k _ hm
  simp only [h₀] at h₃
  rw [← h₃]
  refine tsum_congr fun J => lintegral_congr_ae ?_
  filter_upwards [h₁] with w hw
  rw [← mul_assoc,← Finset.prod_mul_distrib]
  refine congrArg (· * _) (Finset.prod_congr rfl fun j _ => ?_)
  by_cases h₂ : residual (fun i => w (J i)) j = 0
  · have h₄ : w (J j) = 0 := le_antisymm (h₂ ▸ le_residual hw J j) zero_le
    rw [h₂,h₄,mul_zero]
  · exact (ENNReal.div_mul_cancel h₂ (residual_ne_top _ _)).symm

/-- Weights in size-biased order satisfy the condition of Lemma 14.15. -/
theorem IsSizeBiased.pickSymmetric (h : IsSizeBiased ρ) (h₁ : ∀ᵐ w ∂ρ, ∑' i, w i = 1) : IsPickSymmetric ρ := by
  intro k g hg σ
  have hσ : Measurable fun x : Fin k → ℝ≥0∞ => x ∘ σ := Measurable.of_eval fun j => measurable_pi_apply (σ j)
  have h₂ := h.picks_eq h₁ (hg.comp hσ)
  refine h₂.symm.trans (Eq.trans ?_ (h.picks_eq h₁ hg))
  let e : (Fin k ↪ ℕ) ≃ (Fin k ↪ ℕ) := ⟨fun J => σ.toEmbedding.trans J,fun J => σ.symm.toEmbedding.trans J,
    fun J => by ext; simp,fun J => by ext; simp⟩
  refine Eq.trans ?_ (e.tsum_eq _)
  refine tsum_congr fun J => lintegral_congr fun w => ?_
  have h₃ : ∏ j, w (J j) = ∏ j, w (J (σ j)) := (Equiv.prod_comp σ fun j => w (J j)).symm
  exact congrArg (· * g fun j => w (J (σ j))) h₃

theorem residual_swap {k m : ℕ} (hm : m+1 < k) (x : Fin k → ℝ≥0∞) {j : Fin k} (hj : j ≠ ⟨m+1,hm⟩) :
    residual (x ∘ Equiv.swap ⟨m,by omega⟩ ⟨m+1,hm⟩) j = residual x j := by
  unfold residual
  refine congrArg _ ?_
  refine Finset.sum_equiv (Equiv.swap ⟨m,by omega⟩ ⟨m+1,hm⟩) (fun i => ?_) fun _ _ => rfl
  have h₁ : (j : ℕ) ≠ m+1 := fun h => hj (Fin.ext h)
  have h₂ : ((Equiv.swap (⟨m,by omega⟩ : Fin k) ⟨m+1,hm⟩ i : Fin k) : ℕ) = if (i : ℕ) = m then m+1 else if (i : ℕ) = m+1 then m else i := by
    simp only [Equiv.swap_apply_def,Fin.ext_iff]
    split_ifs <;> rfl
  rw [Finset.mem_Iio,Finset.mem_Iio,Fin.lt_def,Fin.lt_def,h₂]
  split_ifs <;> omega

/-- A finite measure on sequences is determined by the laws of the prefixes. -/
theorem finite_eq_of_prefixes {S : Type*} [MeasurableSpace S] {μ ρ : Measure (ℕ → S)} [IsFiniteMeasure μ] (h : ∀ n, μ.map (prefixSample n) = ρ.map (prefixSample n)) : μ = ρ := by
  have hμ : IsProjectiveLimit μ fun I : Finset ℕ => μ.map I.restrict := fun _ => rfl
  have : ∀ I : Finset ℕ, IsFiniteMeasure (μ.map I.restrict) := fun I => inferInstance
  refine hμ.unique fun I => ?_
  obtain ⟨n,hn⟩ : ∃ n, ∀ i ∈ I, i < n := ⟨I.sup id+1,fun i hi => Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)⟩
  let r (y : Fin n → S) (i : I) : S := y ⟨i,hn i i.2⟩
  have hr : Measurable r := Measurable.of_eval fun i => measurable_pi_apply _
  have e : (I.restrict : (ℕ → S) → I → S) = r ∘ prefixSample n := rfl
  change ρ.map I.restrict = μ.map I.restrict
  rw [e,← Measure.map_map hr (measurable_prefixSample S n),← Measure.map_map hr (measurable_prefixSample S n),h]

theorem exchange_eq {k m : ℕ} (hk : m+1 < k) (w : ℕ → ℝ≥0∞) :
    (fun j : Fin k => exchange m w j) = (fun i : Fin k => w i) ∘ Equiv.swap ⟨m,by omega⟩ ⟨m+1,hk⟩ := by
  funext j
  refine congrArg w ?_
  simp only [Equiv.swap_apply_def,Fin.ext_iff]
  split_ifs <;> rfl

/-- The exchange of neighbors for functions of a prefix that vanish when no mass is left before one of the other entries. -/
theorem IsPickSymmetric.lintegral_tailMass_mul_eq_of_zero (h : IsPickSymmetric ρ)
    (h₁ : ∀ᵐ w ∂ρ, ∑' i, w i = 1) {k m : ℕ} (hk : m+1 < k) {g : (Fin k → ℝ≥0∞) → ℝ≥0∞}
      (hg : Measurable g)
    (hz : ∀ x, ∀ j : Fin k, j ≠ ⟨m+1,hk⟩ → residual x j = 0 → residual x ⟨m+1,hk⟩ = 0 ∨ (g x = 0 ∧ g (x ∘ Equiv.swap ⟨m,by omega⟩ ⟨m+1,hk⟩) = 0)) :
    ∫⁻ w, tailMass id w (m+1)*g (fun j => exchange m w j) ∂ρ = ∫⁻ w, tailMass id w (m+1)*g (fun j => w j) ∂ρ := by
  let a : Fin k := ⟨m+1,hk⟩
  let σ : Equiv.Perm (Fin k) := Equiv.swap ⟨m,by omega⟩ a
  let D (x : Fin k → ℝ≥0∞) : ℝ≥0∞ := ∏ j ∈ Finset.univ.erase a, residual x j
  have hD : Measurable D := Finset.measurable_fun_prod _ fun j _ => measurable_residual j
  have hDσ (x : Fin k → ℝ≥0∞) : D (x ∘ σ) = D x := Finset.prod_congr rfl fun j hj => residual_swap hk x (Finset.ne_of_mem_erase hj)
  have hs := h k (fun x => (D x)⁻¹*g x) (hD.inv.mul hg) σ
  have hval {w : ℕ → ℝ≥0∞} (hw : ∑' i, w i = 1) (b : ℝ≥0∞) (hb : D (fun i => w i) = 0 → residual (fun i : Fin k => w i) a = 0 ∨ b = 0) :
      (∏ j, residual (fun i : Fin k => w i) j)*((D fun i => w i)⁻¹*b) = tailMass id w (m+1)*b := by
    have h₅ : (∏ j, residual (fun i : Fin k => w i) j) = tailMass id w (m+1)*D fun i => w i := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),residual_eq_tailMass hw a]
    rw [h₅]
    by_cases h₃ : D (fun i => w i) = 0
    · rw [h₃,mul_zero,zero_mul]
      rcases hb h₃ with h₆ | h₆
      · rw [residual_eq_tailMass hw a] at h₆
        exact (mul_eq_zero.mpr (.inl h₆)).symm
      · rw [h₆,mul_zero]
    · have h₄ : D (fun i => w i) ≠ ∞ := ENNReal.prod_ne_top fun j _ => residual_ne_top _ _
      rw [mul_assoc,← mul_assoc (D _),ENNReal.mul_inv_cancel h₃ h₄,one_mul]
  have hb (x : Fin k → ℝ≥0∞) (hx : D x = 0) : residual x a = 0 ∨ (g x = 0 ∧ g (x ∘ σ) = 0) := by
    obtain ⟨j,hj,hj'⟩ := Finset.prod_eq_zero_iff.mp hx
    exact hz x j (Finset.ne_of_mem_erase hj) hj'
  refine Eq.trans (lintegral_congr_ae ?_) (hs.trans (lintegral_congr_ae ?_))
  · filter_upwards [h₁] with w hw
    rw [exchange_eq hk w]
    refine (hval hw _ fun h' => (hb _ h').imp_right And.right).symm.trans ?_
    have h₂ := hDσ fun i => w i
    exact congrArg (fun d => (∏ j, residual (fun i : Fin k => w i) j)*(d⁻¹*g ((fun i : Fin k => w i) ∘ σ))) h₂.symm
  · filter_upwards [h₁] with w hw
    exact hval hw _ fun h' => (hb _ h').imp_right And.left

/-- The exchange of neighbors for functions of a prefix of any length. If no mass is left before the last entry, this entry is zero, and the prefix can be shortened. -/
theorem IsPickSymmetric.lintegral_tailMass_mul_eq (h : IsPickSymmetric ρ)
    (h₁ : ∀ᵐ w ∂ρ, ∑' i, w i = 1) (m l : ℕ) {g : (Fin (m+2+l) → ℝ≥0∞) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ w, tailMass id w (m+1)*g (fun j => exchange m w j) ∂ρ = ∫⁻ w, tailMass id w (m+1)*g (fun j => w j) ∂ρ := by
  induction l with
  | zero =>
    refine h.lintegral_tailMass_mul_eq_of_zero h₁ (by omega) hg fun x j _ hj => .inl
        (le_antisymm ((residual_antitone x ?_).trans_eq hj) zero_le)
    exact Fin.le_def.mpr (by change (j : ℕ) ≤ m+1; omega)
  | succ l ih =>
    let K := m+2+l
    have hk : m+1 < K+1 := by omega
    let a : Fin (K+1) := ⟨m+1,hk⟩
    let σ : Equiv.Perm (Fin (K+1)) := Equiv.swap ⟨m,by omega⟩ a
    have hla : Fin.last K ≠ a := fun h' => by have := congrArg Fin.val h'; simp only [Fin.val_last,a] at this; omega
    let T : Set (Fin (K+1) → ℝ≥0∞) := {x | residual x (Fin.last K) = 0}
    have hT : MeasurableSet T := measurableSet_eq_fun (measurable_residual _) measurable_const
    let g₁ : (Fin (K+1) → ℝ≥0∞) → ℝ≥0∞ := Tᶜ.indicator g
    have hg₁ : Measurable g₁ := hg.indicator hT.compl
    have hsn : Measurable fun y : Fin K → ℝ≥0∞ => (Fin.snoc y 0 : Fin (K+1) → ℝ≥0∞) := by
      refine Measurable.of_eval fun j => ?_
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp
      · simpa using measurable_pi_apply j
    let g₂ (y : Fin K → ℝ≥0∞) : ℝ≥0∞ := T.indicator g (Fin.snoc y 0)
    have hg₂ : Measurable g₂ := (hg.indicator hT).comp hsn
    have hA := h.lintegral_tailMass_mul_eq_of_zero h₁ hk hg₁ fun x j _ hj => .inr (by
      have h₂ : residual x (Fin.last K) = 0 := le_antisymm ((residual_antitone x (Fin.le_last j)).trans_eq hj) zero_le
      have h₃ : residual (x ∘ σ) (Fin.last K) = 0 := (residual_swap hk x hla).trans h₂
      exact ⟨indicator_of_notMem (s := Tᶜ) (fun h' => h' h₂) g,indicator_of_notMem (s := Tᶜ) (fun h' => h' h₃) g⟩)
    have hB := ih hg₂
    have hsum {w : ℕ → ℝ≥0∞} (hw : ∑' i, w i = 1) : g (fun j : Fin (K+1) => w j) = g₁ (fun j => w j)+g₂ (fun j => w j) := by
      by_cases hx : (fun j : Fin (K+1) => w j) ∈ T
      · have h₂ : w K = 0 := by
          have h₃ := le_residual hw (⟨fun i : Fin (K+1) => (i : ℕ),Fin.val_injective⟩ : Fin (K+1) ↪ ℕ) (Fin.last K)
          exact le_antisymm (h₃.trans_eq hx) zero_le
        have h₃ : (Fin.snoc (fun j : Fin K => w j) 0 : Fin (K+1) → ℝ≥0∞) = fun j : Fin (K+1) => w j := by
          funext j
          refine Fin.lastCases ?_ (fun j => ?_) j
          · rw [Fin.snoc_last]
            exact h₂.symm
          · rw [Fin.snoc_castSucc]
            rfl
        change _ = Tᶜ.indicator g _+T.indicator g (Fin.snoc _ 0)
        rw [h₃,indicator_of_mem hx,indicator_of_notMem (s := Tᶜ) (fun h' => h' hx),zero_add]
      · have h₂ : (Fin.snoc (fun j : Fin K => w j) 0 : Fin (K+1) → ℝ≥0∞) ∉ T := by
          intro h₃
          refine hx (Eq.trans ?_ h₃)
          unfold residual
          refine congrArg _ (Finset.sum_congr rfl fun i hi => ?_)
          obtain ⟨i,rfl⟩ := Fin.exists_castSucc_eq.mpr (Finset.mem_Iio.mp hi).ne
          rw [Fin.snoc_castSucc]
          rfl
        change _ = Tᶜ.indicator g _+T.indicator g (Fin.snoc _ 0)
        rw [indicator_of_notMem h₂,indicator_of_mem hx,add_zero]
    have hwx {w : ℕ → ℝ≥0∞} (hw : ∑' i, w i = 1) : ∑' i, exchange m w i = 1 := ((Equiv.swap m (m+1)).tsum_eq w).trans hw
    have hp (k : ℕ) : Measurable fun (w : ℕ → ℝ≥0∞) (j : Fin k) => w j := Measurable.of_eval fun j => measurable_pi_apply _
    have hT' : Measurable fun w : ℕ → ℝ≥0∞ => tailMass id w (m+1) := measurable_tailMass measurable_id _
    have hm₁ : Measurable fun w : ℕ → ℝ≥0∞ => tailMass id w (m+1)*g₁ (fun j => w j) := hT'.mul (hg₁.comp (hp _))
    have hm₂ : Measurable fun w : ℕ → ℝ≥0∞ => tailMass id w (m+1)*g₁ (fun j => exchange m w j) := hT'.mul ((hg₁.comp (hp _)).comp (measurable_exchange m))
    have hl : ∫⁻ w, tailMass id w (m+1)*g (fun j => exchange m w j) ∂ρ =
        ∫⁻ w, tailMass id w (m+1)*g₁ (fun j => exchange m w j) ∂ρ+∫⁻ w, tailMass id w (m+1)*g₂ (fun j => exchange m w j) ∂ρ := by
      rw [← lintegral_add_left hm₂]
      refine lintegral_congr_ae ?_
      filter_upwards [h₁] with w hw
      rw [← mul_add]
      exact congrArg _ (hsum (hwx hw))
    have hr : ∫⁻ w, tailMass id w (m+1)*g (fun j => w j) ∂ρ = ∫⁻ w, tailMass id w (m+1)*g₁ (fun j => w j) ∂ρ+∫⁻ w, tailMass id w (m+1)*g₂ (fun j => w j) ∂ρ := by
      rw [← lintegral_add_left hm₁]
      refine lintegral_congr_ae ?_
      filter_upwards [h₁] with w hw
      rw [← mul_add]
      exact congrArg _ (hsum hw)
    exact hl.trans ((congrArg₂ _ hA hB).trans hr.symm)

/-- The condition of Lemma 14.15 implies the condition of the sequential scheme for exchanges of neighbors. -/
theorem IsPickSymmetric.swapInvariant [IsProbabilityMeasure ρ] (h : IsPickSymmetric ρ) (h₁ : ∀ᵐ w ∂ρ, ∑' i, w i = 1) :
    SwapInvariant ρ id := by
  intro m
  have hT : Measurable fun w : ℕ → ℝ≥0∞ => tailMass id w (m+1) := measurable_tailMass measurable_id _
  let ν : Measure (ℕ → ℝ≥0∞) := ρ.withDensity fun w => tailMass id w (m+1)
  have hν : IsFiniteMeasure ν := isFiniteMeasure_withDensity (by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono_ae (h₁.mono fun w hw => (tailMass_le id w _).trans_eq hw)).trans_eq (by simp)))
  have hx := measurable_exchange (E := ℝ≥0∞) m
  have heq : ν.map (exchange m) = ν := by
    have : IsFiniteMeasure (ν.map (exchange m)) := inferInstance
    refine finite_eq_of_prefixes fun n => Measure.ext_of_lintegral _ fun g hg => ?_
    have hp := measurable_prefixSample ℝ≥0∞ n
    let g' (x : Fin (m+2+n) → ℝ≥0∞) : ℝ≥0∞ := g fun i => x ⟨i,by omega⟩
    have hg' : Measurable g' := hg.comp (Measurable.of_eval fun i => measurable_pi_apply _)
    have h₂ := h.lintegral_tailMass_mul_eq h₁ m n hg'
    have hgp : Measurable fun w : ℕ → ℝ≥0∞ => g (prefixSample n w) := hg.comp hp
    have hgx : Measurable fun w : ℕ → ℝ≥0∞ => g (prefixSample n (exchange m w)) := hgp.comp hx
    rw [lintegral_map hg hp,lintegral_map hgp hx,lintegral_map hg hp,lintegral_withDensity_eq_lintegral_mul _ hT hgx,lintegral_withDensity_eq_lintegral_mul _ hT hgp]
    exact h₂
  intro F hF
  have h₂ : ∫⁻ w, F w ∂ν.map (exchange m) = ∫⁻ w, F w ∂ν := by rw [heq]
  have hFx : Measurable fun w : ℕ → ℝ≥0∞ => F (exchange m w) := hF.comp hx
  rw [lintegral_map hF hx,lintegral_withDensity_eq_lintegral_mul _ hT hFx,lintegral_withDensity_eq_lintegral_mul _ hT hF] at h₂
  exact h₂

theorem IsPath.eq_val {n : ℕ} {c : Fin n → ℕ} (h : IsPath c) (hc : Function.Injective c) : c = Fin.val := by
  induction n with
  | zero => exact funext fun i => i.elim0
  | succ n ih =>
    have h₁ := ih h.1 (hc.comp (Fin.castSucc_injective n))
    have h₂ : height (fun i : Fin n => c i.castSucc) ≤ n := Finset.sup_le fun i _ => by
      have h₂ : c i.castSucc = i := congrFun h₁ i
      change c i.castSucc+1 ≤ n
      omega
    funext i
    refine Fin.lastCases ?_ (fun i => congrFun h₁ i) i
    refine le_antisymm (h.2.trans h₂) (not_lt.mp fun h₃ => ?_)
    have h₄ : c (Fin.castSucc ⟨c (Fin.last n),h₃⟩) = c (Fin.last n) := congrFun h₁ ⟨c (Fin.last n),h₃⟩
    exact (Fin.castSucc_lt_last _).ne (hc h₄)

theorem height_val_eq (n : ℕ) : height (Fin.val : Fin n → ℕ) = n := by
  refine le_antisymm (Finset.sup_le fun i _ => i.2) ?_
  cases n with
  | zero => exact Nat.zero_le _
  | succ n => exact lt_height Fin.val (Fin.last n)

theorem pathWeight_eq_prod {E : Type*} (u : E → ℝ≥0∞) (y : ℕ → E) (n : ℕ) :
    pathWeight u y (Fin.val : Fin n → ℕ) = ∏ j : Fin n, tailMass u y j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : height (fun i : Fin n => (i.castSucc : ℕ)) = n := height_val_eq n
    rw [Fin.prod_univ_castSucc]
    unfold pathWeight
    rw [h]
    exact congrArg₂ _ ih (by simp)

/-- Weights that satisfy the condition for exchanges of neighbors are in size-biased order. -/
theorem SwapInvariant.isSizeBiased [IsProbabilityMeasure ρ] (hs : SwapInvariant ρ id) (h₁ : ∀ᵐ w ∂ρ, ∑' i, w i = 1) : IsSizeBiased ρ := by
  intro k g hg
  let G : Measure unitInterval := volume
  let D (x : Fin k → ℝ≥0∞) : ℝ≥0∞ := ∏ j, residual x j
  have hD : Measurable D := Finset.measurable_fun_prod _ fun j _ => measurable_residual j
  let A : Set (Fin k → unitInterval) := {t | Function.Injective t}
  have hA : MeasurableSet A := by
    have h : A = ⋂ i, ⋂ j, {t : Fin k → unitInterval | t i = t j → i = j} := by
      ext t
      simp only [mem_iInter]
      exact Iff.rfl
    rw [h]
    refine .iInter fun i => .iInter fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    · have h₂ : {t : Fin k → unitInterval | t i = t j → i = j} = {t | t i = t j}ᶜ := by
        ext t
        exact ⟨fun h h' => hij (h h'),fun h h' => absurd h' h⟩
      rw [h₂]
      exact (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl
  let H (x : Fin k → ℝ≥0∞) : ℝ≥0∞ := (D x)⁻¹*g x
  have hH : Measurable H := hD.inv.mul hg
  let F (_ : ℕ → ℝ≥0∞ × unitInterval) (x : Fin k → ℝ≥0∞ × unitInterval) : ℝ≥0∞ := A.indicator 1 (fun i => (x i).2)*H fun i => (x i).1
  have hF : Measurable (Function.uncurry F) := by
    have h₂ : Measurable fun p : (ℕ → ℝ≥0∞ × unitInterval) × (Fin k → ℝ≥0∞ × unitInterval) => fun i => (p.2 i).2 :=
      Measurable.of_eval fun i => ((measurable_pi_apply i).comp measurable_snd).snd
    have h₃ : Measurable fun p : (ℕ → ℝ≥0∞ × unitInterval) × (Fin k → ℝ≥0∞ × unitInterval) => fun i => (p.2 i).1 :=
      Measurable.of_eval fun i => ((measurable_pi_apply i).comp measurable_snd).fst
    exact ((measurable_one.indicator hA).comp h₂).mul (hH.comp h₃)
  have h :=
      sequential_picks_eq (swapInvariant_map_attach hs G) measurable_fst
        (lintegral_map_attach_ne_top h₁ G) hF fun _ _ _ => rfl
  have hinj : ∀ᵐ z ∂ρ.prod (locations G), Function.Injective z.2 := by
    refine Measure.quasiMeasurePreserving_snd.ae ?_
    filter_upwards [Exchangeable.ae_measure_singleton_ne_zero G] with θ hθ i j h
    by_contra hij
    exact hθ i j hij h (measure_singleton _)
  have hval (W : (ℕ → ℝ≥0∞) → ℝ≥0∞) (hW : Measurable W) (W' : (ℕ → ℝ≥0∞ × unitInterval) → ℝ≥0∞) (hW' : Measurable W') (he : ∀ z : (ℕ → ℝ≥0∞) × (ℕ → unitInterval), W' (attach z) = W z.1) (c : Fin k → ℕ) :
      ∫⁻ y, W' y*F y (fun i => y (c i)) ∂(ρ.prod (locations G)).map attach = if Function.Injective c then ∫⁻ w, W w*H (fun i => w (c i)) ∂ρ else 0 := by
    have hc : Measurable fun y : ℕ → ℝ≥0∞ × unitInterval => W' y*F y (fun i => y (c i)) :=
      hW'.mul (hF.comp (measurable_id.prodMk (Measurable.of_eval fun i => measurable_pi_apply (c i))))
    rw [lintegral_map hc measurable_attach]
    split_ifs with hci
    · have hm : Measurable fun w : ℕ → ℝ≥0∞ => W w*H (fun i => w (c i)) := hW.mul (hH.comp (Measurable.of_eval fun i => measurable_pi_apply (c i)))
      have hm' : Measurable fun z : (ℕ → ℝ≥0∞) × (ℕ → unitInterval) => W z.1*H (fun i => z.1 (c i)) := hm.comp measurable_fst
      have h₂ : ∫⁻ z, W z.1*H (fun i => z.1 (c i)) ∂ρ.prod (locations G) = ∫⁻ w, W w*H (fun i => w (c i)) ∂ρ := by
        rw [lintegral_prod _ hm'.aemeasurable]
        exact lintegral_congr fun w => by simp
      refine (lintegral_congr_ae ?_).trans h₂
      filter_upwards [hinj] with z hz
      have h₃ : (fun i => z.2 (c i)) ∈ A := hz.comp hci
      exact congrArg₂ _ (he z) ((congrArg (· * _) (indicator_of_mem h₃ _)).trans (one_mul _))
    · refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [hinj] with z hz
      have h₃ : (fun i => z.2 (c i)) ∉ A := fun h₃ => hci fun i j h => h₃ (congrArg z.2 h)
      exact (congrArg _ ((congrArg (· * _) (indicator_of_notMem h₃ _)).trans (zero_mul _))).trans (mul_zero _)
  have hl (J : Fin k → ℕ) := hval (fun w => ∏ i, w (J i)) (Finset.measurable_fun_prod _ fun i _ => measurable_pi_apply (J i)) (fun y => ∏ i, (y (J i)).1)
    (Finset.measurable_fun_prod _ fun i _ => (measurable_pi_apply (J i)).fst) (fun _ => rfl) J
  have hr (c : Fin k → ℕ) := hval (fun w => pathWeight id w c) (measurable_pathWeight measurable_id c) (fun y => pathWeight Prod.fst y c) (measurable_pathWeight measurable_fst c)
    (fun z => pathWeight_attach_eq z c) c
  simp only [hl,hr] at h
  have hleft : ∑' J : Fin k ↪ ℕ, ∫⁻ w, (∏ j, w (J j)/residual (fun i => w (J i)) j)*g (fun j => w (J j)) ∂ρ =
      ∑' J : Fin k → ℕ, if Function.Injective J then ∫⁻ w, (∏ i, w (J i))*H (fun i => w (J i)) ∂ρ else 0 := by
    refine Eq.trans (tsum_congr fun J => ?_) (Function.Injective.tsum_eq (g := fun J : Fin k ↪ ℕ => (J : Fin k → ℕ)) DFunLike.coe_injective fun J hJ => ?_)
    · rw [ite_eq_left J.injective]
      refine lintegral_congr fun w => ?_
      unfold H D
      rw [← mul_assoc]
      refine congrArg (· * _) ?_
      simp only [div_eq_mul_inv]
      have h₂ : (∏ j, residual (fun i => w (J i)) j)⁻¹ = ∏ j, (residual (fun i => w (J i)) j)⁻¹ :=
        ENNReal.prod_inv_distrib fun i _ j _ _ => .inr (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
      rw [Finset.prod_mul_distrib,h₂]
    · by_contra h₂
      refine hJ (ite_eq_right fun h₃ => h₂ ⟨⟨J,h₃⟩,rfl⟩)
  rw [hleft,h,tsum_eq_single Fin.val fun c hc => ?_]
  · rw [ite_eq_left Fin.val_injective]
    refine lintegral_congr_ae ?_
    filter_upwards [h₁] with w hw
    have h₂ : D (fun i : Fin k => w i) = ∏ j : Fin k, tailMass id w j :=
        Finset.prod_congr rfl fun j _ => residual_eq_tailMass hw j
    have h₄ : D (fun i : Fin k => w i) ≠ ∞ := ENNReal.prod_ne_top fun j _ => residual_ne_top _ _
    rw [pathWeight_eq_prod,← h₂]
    change D (fun i : Fin k => w i)*((D fun i : Fin k => w i)⁻¹*g fun j => w j) = _
    split_ifs with h₃
    · rw [← mul_assoc,ENNReal.mul_inv_cancel (Finset.prod_ne_zero_iff.mpr fun j _ => h₃ j) h₄,one_mul]
    · push Not at h₃
      obtain ⟨j,hj⟩ := h₃
      have h₅ : D (fun i : Fin k => w i) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) hj
      rw [h₅,zero_mul]
  · split_ifs with h₂
    · have h₃ : ¬IsPath c := fun h₃ => hc (h₃.eq_val h₂)
      exact (lintegral_congr fun w => by rw [pathWeight_eq_zero id w h₃,zero_mul]).trans lintegral_zero
    · rfl

/-- Lemma 14.15. For weights with sum one, size-biased order is equivalent to the symmetry of the laws with the density `∏ j, residual j`. -/
theorem isSizeBiased_iff_pickSymmetric [IsProbabilityMeasure ρ] (h₁ : ∀ᵐ w ∂ρ, ∑' i, w i = 1) : IsSizeBiased ρ ↔ IsPickSymmetric ρ :=
  ⟨fun h => h.pickSymmetric h₁,fun h => (h.swapInvariant h₁).isSizeBiased h₁⟩

/-- For weights with sum one, size-biased order is equivalent to the condition for exchanges of neighbors. -/
theorem isSizeBiased_iff [IsProbabilityMeasure ρ] (h₁ : ∀ᵐ w ∂ρ, ∑' i, w i = 1) : IsSizeBiased ρ ↔ SwapInvariant ρ id :=
  ⟨fun h => (h.pickSymmetric h₁).swapInvariant h₁,fun h => h.isSizeBiased h₁⟩

/-- Theorem 14.18 for weights in size-biased order in the sense of Definition 14.12. The number of species can be finite or infinite. -/
theorem IsSizeBiased.posterior {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [IsProbabilityMeasure ρ] (h : IsSizeBiased ρ) (h₁ : ∀ᵐ w ∂ρ, ∑' i, w i = 1)
    (G : Measure S) [IsProbabilityMeasure G] [NullSingletonClass G] (n : ℕ) :
    IsPosterior (speciesLaw ρ G) (finiteExperiment fun _ : Fin n => sampleOnce S) (speciesPosterior ρ G n) :=
  species_posterior ((isSizeBiased_iff h₁).mp h) h₁ G n

end NonparametricBayes.SpeciesSampling
