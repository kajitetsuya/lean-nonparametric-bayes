/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.MixtureData
public import Mathlib.MeasureTheory.Measure.Support

/-! # A fixed concentration parameter
Ascolani, Lijoi, Rebaudo, and Zanella, arXiv:2205.12924v1, Theorem 1, the case of a fixed concentration parameter, which is the result of Miller and Harrison. The posterior probability of every given number of clusters is bounded away from one. The bound holds for almost every sample of a larger size, and it does not depend on the sample.
-/
@[expose] public section
noncomputable section
open MeasureTheory Finset
open scoped ENNReal Nat Classical
namespace NonparametricBayes.FixedConcentration
open BlockSums PartitionSums BlockMeans ShiftKernel ClusterPosterior ClusterOdds MixtureData

section general
variable {ι Θ : Type*} [Fintype ι] [MeasurableSpace Θ] {r : ι → Θ → ℝ≥0∞} {Q : Measure Θ}

omit [Fintype ι] in
theorem weight_erase_le {M : ℝ≥0∞} (hr : ∀ i, Measurable (r i)) (hM : ∀ i θ, r i θ ≤ M)
    (B : Finset ι) (hB : 1 < #B) : weight r Q B ≤ M*∑ i ∈ B, weight r Q (B.erase i) := by
  set I := ∫⁻ θ, ∏ i ∈ B, r i θ ∂Q
  have hB₀ : B ≠ ∅ := fun h => by simp [h] at hB
  have h₁ (i : ι) (hi : i ∈ B) : ((#B-2)! : ℝ≥0∞)*I ≤ M*weight r Q (B.erase i) := by
    have hc : #(B.erase i) = #B-1 := card_erase_of_mem hi
    have hne : B.erase i ≠ ∅ := fun h => by
      rw [h,card_empty] at hc
      omega
    rw [weight,ite_eq_right hne,hc,show #B-1-1 = #B-2 by omega,mul_left_comm]
    refine mul_le_mul' le_rfl ?_
    rw [← lintegral_const_mul _ (Finset.measurable_fun_prod _ fun i _ => hr i)]
    refine lintegral_mono fun θ => ?_
    rw [← mul_prod_erase B (fun i => r i θ) hi]
    exact mul_le_mul' (hM i θ) le_rfl
  calc weight r Q B = ((#B-1)! : ℝ≥0∞)*I := by rw [weight,ite_eq_right hB₀]
    _ ≤ (#B : ℝ≥0∞)*(((#B-2)! : ℝ≥0∞)*I) := by
        rw [← mul_assoc]
        refine mul_le_mul' ?_ le_rfl
        have : (#B-1)! ≤ #B*(#B-2)! := by
          obtain ⟨k,hk⟩ : ∃ k, #B = k+2 := ⟨#B-2,by omega⟩
          rw [hk,show k+2-1 = k+1 by omega,show k+2-2 = k by omega,Nat.factorial_succ]
          exact Nat.mul_le_mul_right _ (by omega)
        exact_mod_cast this
    _ = ∑ _i ∈ B, ((#B-2)! : ℝ≥0∞)*I := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ B, M*weight r Q (B.erase i) := sum_le_sum h₁
    _ = _ := (mul_sum _ _ _).symm

/-- One more cluster has at least a fixed share of the evidence. -/
theorem evidence_next_le {M u : ℝ≥0∞} (hr : ∀ i, Measurable (r i)) (hM : ∀ i θ, r i θ ≤ M)
    (hu : ∀ i, u ≤ ∫⁻ θ, r i θ ∂Q) {α : ℝ} (hα : 0 < α) {s : ℕ} (hs : s < Fintype.card ι) :
    ENNReal.ofReal α*u*evidence (Measure.dirac α) r Q s ≤ s*M*((s+1 : ℕ) : ℝ≥0∞)*evidence (Measure.dirac α) r Q (s+1) := by
  have hone (i : ι) : u ≤ weight r Q {i} := by
    refine (hu i).trans (le_of_eq ?_)
    rw [weight,ite_eq_right (singleton_nonempty i).ne_empty]
    simp
  have h₁ :=
      blocks_succ_ge (weight_empty r Q) (weight_erase_le (Q := Q) hr hM) (S := univ) (s := s)
        (by rwa [card_univ]) fun i _ => hone i
  have hc : concentration (Measure.dirac α) (Fintype.card ι) (s+1) = ENNReal.ofReal α*concentration (Measure.dirac α) (Fintype.card ι) s := by
    unfold concentration
    rw [lintegral_dirac,lintegral_dirac,← ENNReal.ofReal_mul hα.le]
    congr 1
    ring
  have hf : (((s+1)! : ℕ) : ℝ≥0∞) = ((s+1 : ℕ) : ℝ≥0∞)*(s ! : ℝ≥0∞) := by exact_mod_cast Nat.factorial_succ s
  have h₂ : ((s+1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero s)
  set A := concentration (Measure.dirac α) (Fintype.card ι) s
  rw [evidence,evidence,partitionSum_div,partitionSum_div,hc,hf]
  calc _ = ENNReal.ofReal α*A*(u*blocks (weight r Q) s univ)*(s ! : ℝ≥0∞)⁻¹ := by rw [div_eq_mul_inv]; ring
    _ ≤ ENNReal.ofReal α*A*(s*M*blocks (weight r Q) (s+1) univ)*(s ! : ℝ≥0∞)⁻¹ := mul_le_mul' (mul_le_mul' le_rfl h₁) le_rfl
    _ = ENNReal.ofReal α*A*(s*M*blocks (weight r Q) (s+1) univ)*(((s+1 : ℕ) : ℝ≥0∞)*((s+1 : ℕ) : ℝ≥0∞)⁻¹*(s ! : ℝ≥0∞)⁻¹) := by rw [ENNReal.mul_inv_cancel h₂ (ENNReal.natCast_ne_top _),one_mul]
    _ = _ := by
        rw [div_eq_mul_inv,ENNReal.mul_inv (Or.inl h₂) (Or.inl (ENNReal.natCast_ne_top _))]
        ring

/-- The upper bound for the posterior probability of s clusters. -/
def ceiling (M u : ℝ≥0∞) (α : ℝ) (s : ℕ) : ℝ≥0∞ := (1+ENNReal.ofReal α*u/(s*M*((s+1 : ℕ) : ℝ≥0∞)))⁻¹

theorem ceiling_lt {M u : ℝ≥0∞} (hM : M ≠ ∞) (hu : u ≠ 0) {α : ℝ} (hα : 0 < α) (s : ℕ) : ceiling M u α s < 1 := by
  refine ENNReal.inv_lt_one.mpr (ENNReal.lt_add_right ENNReal.one_ne_top ?_)
  exact (ENNReal.div_pos (mul_ne_zero (ENNReal.ofReal_pos.mpr hα).ne' hu) (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hM) (ENNReal.natCast_ne_top _))).ne'

/-- With a fixed concentration parameter, no number of clusters has a posterior probability close to one. -/
theorem posterior_le {M u : ℝ≥0∞} (hr : ∀ i, Measurable (r i)) (hM : ∀ i θ, r i θ ≤ M) (hM₀ : M ≠ 0) (hM' : M ≠ ∞) (hu' : u ≠ ∞) (hu : ∀ i, u ≤ ∫⁻ θ, r i θ ∂Q) {α : ℝ} (hα : 0 < α) {s : ℕ} (hs₀ : 0 < s) (hs : s < Fintype.card ι) :
    posterior (Measure.dirac α) r Q s ≤ ceiling M u α s := by
  set D := (s : ℝ≥0∞)*M*((s+1 : ℕ) : ℝ≥0∞)
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hs₀.ne') hM₀) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero s))
  have hD' : D ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hM') (ENNReal.natCast_ne_top _)
  set ρ := ENNReal.ofReal α*u/D
  have hρ : ρ ≠ ∞ := ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu') hD
  have h₁ : ρ*evidence (Measure.dirac α) r Q s ≤ evidence (Measure.dirac α) r Q (s+1) := by
    have h₂ := evidence_next_le (Q := Q) hr hM hu hα hs
    calc _ = (ENNReal.ofReal α*u*evidence (Measure.dirac α) r Q s)/D := by simp only [ρ,div_eq_mul_inv]; ring
      _ ≤ _ := ENNReal.div_le_of_le_mul' h₂
  have h₃ : (1+ρ)*evidence (Measure.dirac α) r Q s ≤ ∑ k ∈ range (Fintype.card ι+1), evidence (Measure.dirac α) r Q k := by
    calc _ = evidence (Measure.dirac α) r Q s+ρ*evidence (Measure.dirac α) r Q s := by ring
      _ ≤ evidence (Measure.dirac α) r Q s+evidence (Measure.dirac α) r Q (s+1) := add_le_add le_rfl h₁
      _ = ∑ k ∈ {s,s+1}, evidence (Measure.dirac α) r Q k := (sum_pair (by omega)).symm
      _ ≤ _ := sum_le_sum_of_subset fun k hk => by
          rw [mem_insert,mem_singleton] at hk
          exact mem_range.mpr (by omega)
  have h₄ : (1+ρ) ≠ 0 := (zero_lt_one.trans_le le_self_add).ne'
  have h₅ : (1+ρ) ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,hρ⟩
  refine ENNReal.div_le_of_le_mul ?_
  calc evidence (Measure.dirac α) r Q s = ((1+ρ)⁻¹*(1+ρ))*evidence (Measure.dirac α) r Q s := by rw [ENNReal.inv_mul_cancel h₄ h₅,one_mul]
    _ = (1+ρ)⁻¹*((1+ρ)*evidence (Measure.dirac α) r Q s) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul' le_rfl h₃

end general

variable {κ : Type*} [Fintype κ] {g : ℝ → ℝ} {a b m M H : ℝ} {τ : κ → ℝ} {Q : Measure ℝ} {w : κ → ℝ}

theorem open_pos {x : ℝ} (hx : x ∈ interior Q.support) {V : Set ℝ} (hV : IsOpen V) (hc : x ∈ closure V) : 0 < Q V := by
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp hc _ isOpen_interior hx
  exact (Measure.mem_support_iff_forall y).mp (interior_subset hy) V (hV.mem_nhds hy')

/-- The evidence of a single observation has a positive lower bound. -/
theorem exists_evidence (h : ShiftKernel.Kernel g a b m M H) [IsProbabilityMeasure Q] {x : ℝ}
    (hx : x ∈ interior Q.support) :
    ∃ u : ℝ≥0∞, u ≠ 0 ∧ ∀ y ∈ support a b x, u ≤ ∫⁻ θ, ENNReal.ofReal (g (y-θ)) ∂Q := by
  set d := (b-a)/2
  have hd : 0 < d := by have := h.lt; simp only [d]; linarith
  have h₁ : 0 < Q (Set.Ioo (x-d) x) := open_pos hx isOpen_Ioo (by rw [closure_Ioo (by linarith)]; exact ⟨by linarith,le_rfl⟩)
  have h₂ : 0 < Q (Set.Ioo x (x+d)) := open_pos hx isOpen_Ioo (by rw [closure_Ioo (by linarith)]; exact ⟨le_rfl,by linarith⟩)
  refine ⟨ENNReal.ofReal m*min (Q (Set.Ioo (x-d) x)) (Q (Set.Ioo x (x+d))),mul_ne_zero (ENNReal.ofReal_pos.mpr h.pos).ne' (lt_min h₁ h₂).ne',fun y hy => ?_⟩
  have key {V : Set ℝ} (hV : MeasurableSet V) (hs : ∀ θ ∈ V, y-θ ∈ Set.Icc a b) : ENNReal.ofReal m*Q V ≤ ∫⁻ θ, ENNReal.ofReal (g (y-θ)) ∂Q := by
    rw [← setLIntegral_const]
    exact (setLIntegral_mono' hV fun θ hθ => ENNReal.ofReal_le_ofReal (h.lower _ (hs θ hθ))).trans (setLIntegral_le_lintegral _ _)
  obtain ⟨hy₁,hy₂⟩ := hy
  by_cases hm : y ≤ x+a+d
  · exact (mul_le_mul' le_rfl (min_le_left _ _)).trans (key measurableSet_Ioo fun θ hθ => ⟨by linarith [hθ.2],by simp only [d] at hm hθ; linarith [hθ.1]⟩)
  · exact (mul_le_mul' le_rfl (min_le_right _ _)).trans (key measurableSet_Ioo fun θ hθ => ⟨by linarith [hθ.2],by linarith [hθ.1]⟩)

theorem mixture_support (h : ShiftKernel.Kernel g a b m M H) : ∀ᵐ y ∂mixture w (fun j => law g (τ j)), ∃ j, y ∈ support a b (τ j) := by
  rw [ae_iff,mixture,sum_apply]
  refine sum_eq_zero fun j _ => ?_
  rw [smul_apply,smul_eq_mul]
  refine mul_eq_zero_of_right _ (measure_mono_null (t := (Set.Icc (τ j+a) (τ j+b-0))ᶜ) (fun y hy hy' => hy ⟨j,by simpa [support] using hy'⟩) ?_)
  have := AllocationLimit.strip_le h 0 (τ j)
  simpa using this

/-- With a fixed concentration parameter, the posterior probability of s clusters stays below a constant less than one, for almost every sample of a larger size. -/
theorem inconsistency [IsProbabilityMeasure Q] [Nonempty κ] (hw : Weights w) (h : ShiftKernel.Kernel g a b m M H) (hQ : ∀ j, τ j ∈ interior Q.support) {α : ℝ} (hα : 0 < α) {s : ℕ} (hs : 0 < s) :
    ∃ q : ℝ≥0∞, q < 1 ∧ ∀ n : ℕ, s ≤ n → ∀ᵐ x ∂Measure.pi (fun _ : Fin (n+1) => mixture w fun j => law g (τ j)), posterior (Measure.dirac α) (likelihood g x) Q s ≤ q := by
  have hM : 0 < M := h.pos.trans_le ((h.lower a ⟨le_rfl,h.lt.le⟩).trans (h.upper a ⟨le_rfl,h.lt.le⟩))
  have hl (j : κ) : IsProbabilityMeasure (law g (τ j)) := h.isProbabilityMeasure_law _
  have hP := hw.isProbabilityMeasure_mixture fun j => law g (τ j)
  choose u hu hu' using fun j => exists_evidence h (hQ j)
  obtain ⟨j₀,hj₀⟩ := Finite.exists_min u
  refine ⟨ceiling (ENNReal.ofReal M) (min (u j₀) 1) α s,ceiling_lt ENNReal.ofReal_ne_top (lt_min (pos_iff_ne_zero.mpr (hu j₀)) zero_lt_one).ne' hα s,fun n hn => ?_⟩
  have hx : ∀ᵐ x ∂Measure.pi (fun _ : Fin (n+1) => mixture w fun j => law g (τ j)), ∀ i, ∃ j, x i ∈ support a b (τ j) :=
    ae_all_iff.mpr fun i => (measurePreserving_eval (fun _ : Fin (n+1) => mixture w fun j => law g (τ j)) i).quasiMeasurePreserving.ae (mixture_support h)
  filter_upwards [hx] with x hx
  refine posterior_le (fun i => (h.measurable.comp (measurable_const.sub measurable_id)).ennreal_ofReal) (fun i θ => ENNReal.ofReal_le_ofReal (h.le_upper _)) (ENNReal.ofReal_pos.mpr hM).ne' ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)) (fun i => ?_) hα hs (by rw [Fintype.card_fin]; omega)
  obtain ⟨j,hj⟩ := hx i
  exact (min_le_left _ _).trans ((hj₀ j).trans (hu' j _ hj))

end NonparametricBayes.FixedConcentration
end
