/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Variational.GridChoice

/-! # A deterministic comparator on every design
Nieman and Szabó, arXiv:2504.03321v1, equation (19), PDF p. 8.
The grid uses stronger shrinkage than the reciprocal sample
size, so even a worst-case design has small quadratic cost.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter
open scoped NNReal ENNReal Topology Classical
namespace NonparametricBayes.SpikeSlabGrid

attribute [local instance] design_probability truth_probability coeffLaw_probability
  pathComponent_probability pathPrior_probability

variable {m n : ℕ}

theorem index_le (i : Axis m) : index i ≤ m+1 := by
  cases i with
  | none => exact le_rfl
  | some i => exact Nat.add_le_add_right i.isLt.le _

theorem base_prediction (S : Label m) (n : ℕ) (x : Point) :
    predictionVariance S (fun _ => shrink n) x ≤
      (shrink n:ℝ)*(4*((m:ℝ)+1)^8) := by
  by_cases he : ∃ i, x ∈ site S i
  · obtain ⟨i,hi⟩ := he
    rw [predictionVariance,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),
      indicator_of_mem hi,div_eq_mul_inv]
    · refine mul_le_mul_of_nonneg_left ((weight_inverse i).trans ?_) (NNReal.coe_nonneg _)
      have hu : (index i:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast index_le i
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hu 8) (by norm_num)
    exact fun j _ hj => indicator_of_notMem (fun hx => hj ((site_frame S).2.2.2 j i x hx hi)) _
  push Not at he
  simp [predictionVariance,he]
  positivity

theorem base_dataCost (d : Data n) (hn : 1 ≤ n) :
    dataCost d (special (stage n)) (fun _ => shrink n) ≤ 2048 := by
  let k := dimension n
  have hk : 1 ≤ k := dimension_one n
  have hu : k^8 ≤ 1024*(n:ℝ) :=
    (pow_le_pow_right₀ hk (by decide : 8 ≤ 10)).trans (dimension_upper hn)
  have hb : ∀ i, predictionVariance (special (stage n)) (fun _ => shrink n) (d.1 i)/2 ≤
      (shrink n:ℝ)*(4*k^8)/2 :=
    fun _ => div_le_div_of_nonneg_right (base_prediction _ _ _) zero_le_two
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  refine hh.trans ?_
  have he : (shrink n:ℝ) = 1/((n:ℝ)+1)^2 := by rw [one_div];exact inv_pow _ _
  rw [he]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n)]

theorem shrink_charge_upper (n : ℕ) :
    varianceCharge (shrink n) ≤ log ((n:ℝ)+1) := by
  have hh : (shrink n:ℝ) ≤ 1 := by
    have ht : ((n:ℝ)+1)⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).mpr (by simp)
    exact pow_le_one₀ (by positivity : 0 ≤ ((n:ℝ)+1)⁻¹) ht
  rw [varianceCharge_shrink,show (shrink n:ℝ) = ((n:ℝ)+1)⁻¹^2 from rfl,
    log_pow,log_inv]
  change ((n:ℝ)+1)⁻¹^2 ≤ 1 at hh
  push_cast
  linarith

theorem base_charge (n : ℕ) :
    (∑ _ : Axis (stage n), varianceCharge (shrink n)) ≤ 10*dimension n ^ 2 := by
  have ht := sample_lt n
  have he : (n:ℝ)+1 ≤ dimension n ^ 10 := by
    have hn : n < (stage n+1)^10 := by unfold dimension at ht; exact_mod_cast ht
    unfold dimension
    exact_mod_cast Nat.succ_le_of_lt hn
  have hp := dimension_pos n
  have h := (shrink_charge_upper n).trans (log_le_log (by positivity) he)
  rw [log_pow] at h
  push_cast at h
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,axis_card]
  have hh := log_le_sub_one_of_pos hp
  exact (mul_le_mul_of_nonneg_left (h.trans
    (show 10*log (dimension n) ≤ 10*dimension n by linarith)) hp.le).trans_eq (by ring)

def price (n : ℕ) := 2069 * dimension n ^ 5

theorem price_pos (n : ℕ) : 0 < price n := by
  have := dimension_pos n
  unfold price
  positivity

theorem price_bound (d : Data n) (hn : 1 ≤ n) :
    dataCost d (special (stage n)) (fun _ => shrink n) +
      (∑ _ : Axis (stage n), varianceCharge (shrink n)) +
      log (Fintype.card (Label (stage n))) ≤ price n := by
  have h : log (Fintype.card (Label (stage n))) ≤ 11*dimension n^5 := log_grid _
  unfold price
  linarith [base_dataCost d hn,base_charge n,one_le_pow₀ (dimension_one n) (n := 5),
    pow_le_pow_right₀ (dimension_one n) (by decide : 2 ≤ 5)]

theorem price_negligible :
    Tendsto (fun n : ℕ => (1+price n)/information n) atTop (𝓝 0) := by
  have ht := (tendsto_pow_atTop (α := ℝ) (by decide : 3 ≠ 0)).comp dimension_diverges
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := (2070:ℝ)*1024)).div_atTop ht) ?_ ?_
  · exact .of_forall fun n => div_nonneg (add_nonneg zero_le_one (price_pos _).le)
      (by unfold information;positivity)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp := dimension_pos n
  have hu : 1+price n ≤ 2070*dimension n^5 := by
    unfold price
    linarith [one_le_pow₀ (dimension_one n) (n := 5)]
  refine le_trans (div_le_div₀ (by positivity) hu (by positivity) (information_lower hn)) ?_
  change 2070*dimension n^5/(dimension n^8/1024) ≤ 2070*1024/(dimension n)^3
  exact le_of_eq (by field_simp)

end NonparametricBayes.SpikeSlabGrid
