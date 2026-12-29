/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.PartitionSums
public import NonparametricBayes.Mixture.GroupBounds
public import NonparametricBayes.Contraction.Product
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Means of sums over partitions
The weight of a block of a Dirichlet process mixture is a factorial times the integral over the location of the block of the product of the likelihoods. For independent data, the mean of the sum over the ordered partitions is the same sum for the means of the likelihoods. If the data come from groups, the sum of the mean weights is at most a constant to the power of the number of blocks times the reference value of the groups.
-/
@[expose] public section
noncomputable section
open MeasureTheory Finset
open scoped ENNReal Nat Classical
namespace NonparametricBayes.BlockMeans
open BlockSums PartitionSums GroupBounds

variable {ι X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]

/-- The weight of a block for the likelihoods r i, integrated over the location of the block. -/
def weight (r : ι → Θ → ℝ≥0∞) (Q : Measure Θ) (B : Finset ι) : ℝ≥0∞ := if B = ∅ then 0 else ((#B-1)! : ℝ≥0∞)*∫⁻ θ, ∏ i ∈ B, r i θ ∂Q

theorem weight_empty (r : ι → Θ → ℝ≥0∞) (Q : Measure Θ) : weight r Q ∅ = 0 := ite_eq_left rfl

/-- The factor of a block that does not depend on the likelihoods. -/
def factor (B : Finset ι) : ℝ≥0∞ := if B = ∅ then 0 else ((#B-1)! : ℝ≥0∞)

theorem weight_eq (r : ι → Θ → ℝ≥0∞) (Q : Measure Θ) (B : Finset ι) : weight r Q B = factor B*∫⁻ θ, ∏ i ∈ B, r i θ ∂Q := by
  unfold weight factor
  split_ifs <;> simp

variable [Fintype ι] {Q : Measure Θ} [IsProbabilityMeasure Q]

/-- The product of the weights of the blocks of a labeling is an integral over the locations of all blocks. -/
theorem labeling_weight_eq {r : ι → Θ → ℝ≥0∞} (hr : ∀ i, Measurable (r i)) {s : ℕ} (f : ι → Fin s) :
    ∏ k, weight r Q (univ.filter fun i => f i = k) =
      (∏ k, factor (univ.filter fun i => f i = k))*∫⁻ θ : Fin s → Θ, ∏ i,
        r i (θ (f i)) ∂Measure.pi fun _ => Q := by
  simp only [weight_eq]
  rw [prod_mul_distrib]
  congr 1
  rw [← lintegral_pi_prod (P := fun _ : Fin s => Q) (f := fun k y => ∏ i ∈ univ.filter (fun i => f i = k), r i y) fun k => Finset.measurable_fun_prod _ fun i _ => hr i]
  refine lintegral_congr fun θ => ?_
  rw [← prod_fiberwise univ f]
  exact prod_congr rfl fun k _ => prod_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

/-- The mean of the sum over the ordered partitions for independent data. -/
theorem lintegral_blocks {μ : ι → Measure X} [∀ i, IsProbabilityMeasure (μ i)] {h : ι → X → Θ → ℝ≥0∞} (hh : ∀ i, Measurable (Function.uncurry (h i))) (s : ℕ) :
    ∫⁻ x, blocks (weight (fun i => h i (x i)) Q) s univ ∂Measure.pi μ = blocks (weight (fun i θ => ∫⁻ y, h i y θ ∂μ i) Q) s univ := by
  have m₁ (i : ι) : Measurable fun θ => ∫⁻ y, h i y θ ∂μ i := (hh i).lintegral_prod_left'
  have m₂ (f : ι → Fin s) : Measurable fun p : (ι → X) × (Fin s → Θ) => ∏ i, h i (p.1 i) (p.2 (f i)) := by
    refine Finset.measurable_fun_prod _ fun i _ => ?_
    have : Measurable fun p : (ι → X) × (Fin s → Θ) => (p.1 i,p.2 (f i)) := ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply (f i)).comp measurable_snd)
    exact (hh i).comp this
  simp only [blocks_eq_sum]
  have e (x : ι → X) (f : ι → Fin s) :=
      labeling_weight_eq (Q := Q) (r := fun i => h i (x i)) (fun i => (hh i).of_uncurry_left) f
  simp only [e,labeling_weight_eq m₁]
  rw [lintegral_finsetSum _ fun f _ => ((m₂ f).lintegral_prod_right').const_mul _]
  refine sum_congr rfl fun f _ => ?_
  rw [lintegral_const_mul _ (m₂ f).lintegral_prod_right',lintegral_lintegral_swap (m₂ f).aemeasurable]
  congr 1
  refine lintegral_congr fun θ => ?_
  exact lintegral_pi_prod (P := μ) (f := fun i y => h i y (θ (f i))) fun i => (hh i).of_uncurry_right

omit [Fintype ι] [IsProbabilityMeasure Q] in
/-- The weights are homogeneous in the likelihood of every index. -/
theorem weight_mul (c : ι → ℝ≥0∞) {r : ι → Θ → ℝ≥0∞} (hr : ∀ i, Measurable (r i)) (B : Finset ι) : weight (fun i θ => c i*r i θ) Q B = (∏ i ∈ B, c i)*weight r Q B := by
  rw [weight_eq,weight_eq]
  simp only [prod_mul_distrib]
  rw [lintegral_const_mul _ (Finset.measurable_fun_prod _ fun i _ => hr i)]
  ring

omit [Fintype ι] in
theorem blocks_mul (c : ι → ℝ≥0∞) {w : Finset ι → ℝ≥0∞} (s : ℕ) : ∀ S : Finset ι, blocks (fun B => (∏ i ∈ B, c i)*w B) s S = (∏ i ∈ S, c i)*blocks w s S := by
  induction s with
  | zero =>
    intro S
    unfold blocks
    split_ifs with h
    · simp [h]
    · simp
  | succ s ih =>
    intro S
    rw [blocks_succ,blocks_succ,mul_sum]
    refine sum_congr rfl fun B hB => ?_
    rw [ih,← prod_sdiff (mem_powerset.mp hB)]
    ring

omit [Fintype ι] in
theorem measurable_weight {h : ι → X → Θ → ℝ≥0∞} (hh : ∀ i, Measurable (Function.uncurry (h i))) (B : Finset ι) : Measurable fun x : ι → X => weight (fun i => h i (x i)) Q B := by
  have m : Measurable fun p : (ι → X) × Θ => ∏ i ∈ B, h i (p.1 i) p.2 := by
    refine Finset.measurable_fun_prod _ fun i _ => ?_
    have : Measurable fun p : (ι → X) × Θ => (p.1 i,p.2) := ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
    exact (hh i).comp this
  simp only [weight_eq]
  exact m.lintegral_prod_right'.const_mul _

omit [Fintype ι] in
theorem measurable_blocks {h : ι → X → Θ → ℝ≥0∞} (hh : ∀ i, Measurable (Function.uncurry (h i))) (s : ℕ) : ∀ S : Finset ι, Measurable fun x : ι → X => blocks (weight (fun i => h i (x i)) Q) s S := by
  induction s with
  | zero => exact fun S => measurable_const
  | succ s ih =>
    intro S
    simp only [blocks_succ]
    exact Finset.measurable_fun_sum _ fun B _ => (measurable_weight hh B).mul (ih _)

omit [Fintype ι] in
theorem blocks_ne_top {r : ι → Θ → ℝ≥0∞} {A : ℝ≥0∞} (hA : A ≠ ∞) (hr : ∀ i θ, r i θ ≤ A) (s : ℕ) : ∀ S : Finset ι, blocks (weight r Q) s S ≠ ∞ := by
  have hw (B : Finset ι) : weight r Q B ≠ ∞ := by
    unfold weight
    split_ifs
    · exact ENNReal.zero_ne_top
    · refine ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ne_top_of_le_ne_top (ENNReal.pow_ne_top hA (n := #B)) ?_)
      calc ∫⁻ θ, ∏ i ∈ B, r i θ ∂Q ≤ ∫⁻ _, A^#B ∂Q := lintegral_mono fun θ => prod_le_pow_card _ _ _ fun i _ => hr i θ
        _ = A^#B := by rw [lintegral_const,measure_univ,mul_one]
  induction s with
  | zero =>
    intro S
    unfold blocks
    split_ifs <;> simp
  | succ s ih =>
    intro S
    rw [blocks_succ]
    exact ENNReal.sum_ne_top.mpr fun B _ => ENNReal.mul_ne_top (hw B) (ih _)

section groups
variable {κ : Type*} [Fintype κ] {J : ι → κ} {ρ : κ → Θ → ℝ} {q U : ℝ}

/-- The constant of the bound for the removal of one block. -/
def constant (κ : Type*) [Fintype κ] (q U : ℝ) : ℝ := series (2*Fintype.card κ) q+Fintype.card κ*(13*U)

omit [Fintype ι] in
/-- The sum over all blocks that can be removed. Every location θ meets at most one group, or the sum of the probabilities of the groups is at most q. -/
theorem removal_le (hm : ∀ j, Measurable (ρ j)) (h₀ : ∀ j θ, 0 ≤ ρ j θ) (hq₀ : 0 ≤ q) (hq : q < 1) (hc : ∀ θ, (∃ j, ∀ i, i ≠ j → ρ i θ = 0) ∨ ∑ j, ρ j θ ≤ q)
    (hU₀ : 0 ≤ U) (hU : ∀ j (a : ℕ), ∫⁻ θ, ENNReal.ofReal (ρ j θ^(a+1)) ∂Q ≤ ENNReal.ofReal (U*((a : ℝ)+2)⁻¹)) (S : Finset ι) :
    ∑ B ∈ S.powerset, weight (fun i θ => ENNReal.ofReal (ρ (J i) θ)) Q B*ENNReal.ofReal (reference J (S \ B)) ≤ ENNReal.ofReal (constant κ q U)*ENNReal.ofReal (reference J S) := by
  have hR := (reference_pos (J := J) S).le
  have hs : 0 ≤ series (2*Fintype.card κ) q := tsum_nonneg fun k => by positivity
  let b : κ → ℕ → ℝ := fun j a => cost (count J S j) (a+1)*((a : ℝ)+1)⁻¹
  have hb (j : κ) (a : ℕ) : 0 ≤ b j a := mul_nonneg (cost_nonneg _ _) (by positivity)
  have e₁ (B : Finset ι) : weight (fun i θ => ENNReal.ofReal (ρ (J i) θ)) Q B*ENNReal.ofReal (reference J (S \ B)) = ∫⁻ θ, ENNReal.ofReal (term J (fun j => ρ j θ) S B) ∂Q := by
    unfold weight term
    split_ifs with h
    · simp
    · have hR' := (reference_pos (J := J) (S \ B)).le
      rw [← lintegral_const_mul _ (Finset.measurable_fun_prod _ fun i _ => (hm (J i)).ennreal_ofReal),← lintegral_mul_const _ ((Finset.measurable_fun_prod _ fun i _ => (hm (J i)).ennreal_ofReal).const_mul _)]
      refine lintegral_congr fun θ => ?_
      have hp : 0 ≤ ∏ i ∈ B, ρ (J i) θ := prod_nonneg fun i _ => h₀ _ _
      rw [ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) hp),ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,ENNReal.ofReal_prod_of_nonneg fun i _ => h₀ _ _]
  have mt (B : Finset ι) : Measurable fun θ => ENNReal.ofReal (term J (fun j => ρ j θ) S B) := by
    refine Measurable.ennreal_ofReal ?_
    unfold term
    split_ifs
    · exact measurable_const
    · exact ((Finset.measurable_fun_prod _ fun i _ => hm (J i)).const_mul _).mul_const _
  have e₂ (θ : Θ) : ∑ B ∈ S.powerset, term J (fun j => ρ j θ) S B ≤ (series (2*Fintype.card κ) q+∑ j, ∑ a ∈ range (count J S j), b j a*ρ j θ^(a+1))*reference J S := by
    have hn (j : κ) : 0 ≤ ∑ a ∈ range (count J S j), b j a*ρ j θ^(a+1) := sum_nonneg fun a _ => mul_nonneg (hb j a) (pow_nonneg (h₀ j θ) _)
    rcases hc θ with ⟨j,hj⟩ | h
    · refine (pure_le hj S).trans (mul_le_mul_of_nonneg_right ?_ hR)
      exact (single_le_sum (f := fun j => ∑ a ∈ range (count J S j), b j a*ρ j θ^(a+1)) (fun j _ => hn j) (mem_univ j)).trans (le_add_of_nonneg_left hs)
    · exact (mixed_le (fun j => h₀ j θ) h hq S).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sum_nonneg fun j _ => hn j)) hR)
  have e₃ (j : κ) : ∫⁻ θ, ENNReal.ofReal (∑ a ∈ range (count J S j), b j a*ρ j θ^(a+1)) ∂Q ≤ ENNReal.ofReal (13*U) := by
    have m₁ (a : ℕ) : Measurable fun θ => ENNReal.ofReal (ρ j θ^(a+1)) := ((hm j).pow_const _).ennreal_ofReal
    have h₁ (θ : Θ) : ENNReal.ofReal (∑ a ∈ range (count J S j), b j a*ρ j θ^(a+1)) = ∑ a ∈ range (count J S j), ENNReal.ofReal (b j a)*ENNReal.ofReal (ρ j θ^(a+1)) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun a _ => mul_nonneg (hb j a) (pow_nonneg (h₀ j θ) _)]
      exact sum_congr rfl fun a _ => ENNReal.ofReal_mul (hb j a)
    simp only [h₁]
    rw [lintegral_finsetSum _ fun a _ => (m₁ a).const_mul _]
    calc ∑ a ∈ range (count J S j), ∫⁻ θ, ENNReal.ofReal (b j a)*ENNReal.ofReal (ρ j θ^(a+1)) ∂Q ≤ ∑ a ∈ range (count J S j), ENNReal.ofReal (b j a*(U*((a : ℝ)+2)⁻¹)) := by
          refine sum_le_sum fun a _ => ?_
          rw [lintegral_const_mul _ (m₁ a),ENNReal.ofReal_mul (hb j a)]
          exact mul_le_mul' le_rfl (hU j a)
      _ = ENNReal.ofReal (∑ a ∈ range (count J S j), b j a*(U*((a : ℝ)+2)⁻¹)) := (ENNReal.ofReal_sum_of_nonneg fun a _ => mul_nonneg (hb j a) (by positivity)).symm
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h₂ : ∑ a ∈ range (count J S j), b j a*(U*((a : ℝ)+2)⁻¹) = (∑ a ∈ range (count J S j), cost (count J S j) (a+1)*(((a : ℝ)+1)*((a : ℝ)+2))⁻¹)*U := by
            rw [sum_mul]
            refine sum_congr rfl fun a _ => ?_
            rw [mul_inv]
            ring
          rw [h₂]
          exact mul_le_mul_of_nonneg_right (sum_cost_le _) hU₀
  simp only [e₁]
  rw [← lintegral_finsetSum _ fun B _ => mt B]
  have m₂ (j : κ) : Measurable fun θ => ENNReal.ofReal (∑ a ∈ range (count J S j), b j a*ρ j θ^(a+1)) := (Finset.measurable_fun_sum _ fun a _ => ((hm j).pow_const _).const_mul _).ennreal_ofReal
  calc ∫⁻ θ, ∑ B ∈ S.powerset, ENNReal.ofReal (term J (fun j => ρ j θ) S B) ∂Q ≤ ∫⁻ θ, (ENNReal.ofReal (series (2*Fintype.card κ) q)+∑ j, ENNReal.ofReal (∑ a ∈ range (count J S j), b j a*ρ j θ^(a+1)))*ENNReal.ofReal (reference J S) ∂Q := by
        refine lintegral_mono fun θ => ?_
        have hn (j : κ) : 0 ≤ ∑ a ∈ range (count J S j), b j a*ρ j θ^(a+1) := sum_nonneg fun a _ => mul_nonneg (hb j a) (pow_nonneg (h₀ j θ) _)
        beta_reduce
        rw [← ENNReal.ofReal_sum_of_nonneg fun B _ => term_nonneg (fun j => h₀ j θ) S B,← ENNReal.ofReal_sum_of_nonneg fun j _ => hn j,← ENNReal.ofReal_add hs (sum_nonneg fun j _ => hn j),← ENNReal.ofReal_mul (add_nonneg hs (sum_nonneg fun j _ => hn j))]
        exact ENNReal.ofReal_le_ofReal (e₂ θ)
    _ = (ENNReal.ofReal (series (2*Fintype.card κ) q)+∑ j, ∫⁻ θ, ENNReal.ofReal (∑ a ∈ range (count J S j), b j a*ρ j θ^(a+1)) ∂Q)*ENNReal.ofReal (reference J S) := by
        have m₃ : Measurable fun θ => ∑ j, ENNReal.ofReal (∑ a ∈ range (count J S j), b j a*ρ j θ^(a+1)) := Finset.measurable_fun_sum _ fun j _ => m₂ j
        have m₄ : Measurable fun θ => ENNReal.ofReal (series (2*Fintype.card κ) q)+∑ j, ENNReal.ofReal (∑ a ∈ range (count J S j), b j a*ρ j θ^(a+1)) := measurable_const.add m₃
        rw [lintegral_mul_const _ m₄,lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,lintegral_finsetSum _ fun j _ => m₂ j]
    _ ≤ _ := by
        refine mul_le_mul' ?_ le_rfl
        rw [constant,ENNReal.ofReal_add hs (by positivity)]
        refine add_le_add le_rfl ((sum_le_sum fun j _ => e₃ j).trans (le_of_eq ?_))
        rw [sum_const,card_univ,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]

/-- The sum over the ordered partitions into s blocks for the mean weights. -/
theorem blocks_mean_le (hm : ∀ j, Measurable (ρ j)) (h₀ : ∀ j θ, 0 ≤ ρ j θ) (hq₀ : 0 ≤ q) (hq : q < 1) (hc : ∀ θ, (∃ j, ∀ i, i ≠ j → ρ i θ = 0) ∨ ∑ j, ρ j θ ≤ q)
    (hU₀ : 0 ≤ U) (hU : ∀ j (a : ℕ), ∫⁻ θ, ENNReal.ofReal (ρ j θ^(a+1)) ∂Q ≤ ENNReal.ofReal (U*((a : ℝ)+2)⁻¹)) (s : ℕ) :
    blocks (weight (fun i θ => ENNReal.ofReal (ρ (J i) θ)) Q) s univ ≤ ENNReal.ofReal (constant κ q U)^s*ENNReal.ofReal (reference J univ) :=
  blocks_le (Φ := fun S => ENNReal.ofReal (reference J S)) (by rw [reference_empty,ENNReal.ofReal_one]) (fun S => removal_le hm h₀ hq₀ hq hc hU₀ hU S) s univ

end groups
end NonparametricBayes.BlockMeans
end
