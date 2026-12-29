/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.SpikeTreeLimit
public import NonparametricBayes.PolyaTree.SpikeTreeLaw
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Weight schedules for spike-and-slab trees
Castillo and Mismer, arXiv:1911.12106v2, (11), (12), (28), and (29), pp. 6–9 and 12 of the PDF. The depth of the tree is the largest l with 2^l l² ≤ n. A split at a parent of depth k has a label of length k+1. The first schedule normalizes exponential weights. The second one has weight one at the first levels and exponential weights without normalization below them.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal unitInterval Topology
namespace NonparametricBayes

/-- A tree with zero slab weight from some depth on has fair splits there. -/
theorem finiteDepth_spikeTree {w : ℕ → I} {D : ℕ} (h : ∀ k, D ≤ k → w k = 0)
    (ν : Measure (Bool → ℝ)) [IsProbabilityMeasure ν] :
    FiniteDepth (spikeTree w ν) D := by
  intro l hl
  rw [spikeTree,h _ hl,spikeSlab]
  simp only [Icc.coe_zero,sub_zero,ENNReal.ofReal_one,ENNReal.ofReal_zero,zero_smul,add_zero,one_smul]
  have : MeasurableSingletonClass (Bool → ℝ) := inferInstance
  rw [ae_dirac_eq]
  exact rfl

/-- The depth is at least almost the logarithm of the sample size with base two. -/
def DeepEnough (L : ℕ → ℕ) : Prop := ∀ β < (1:ℝ), ∀ᶠ n : ℕ in atTop, (n:ℝ)^β < 2^L n

/-- The largest depth l with 2^l l² ≤ n. -/
def balancedDepth (n : ℕ) : ℕ := Nat.findGreatest (fun l => 2^l*l^2 ≤ n) n

theorem deepEnough_balancedDepth : DeepEnough balancedDepth := by
  intro β hβ
  let ε := (1-β)/2
  have hε : 0 < ε := by simp only [ε]; linarith
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h₁ := (((isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero).comp hn).pow 2 |>.const_mul 32
  norm_num at h₁
  have hl : Tendsto (fun n : ℕ => log n) atTop atTop := tendsto_log_atTop.comp hn
  filter_upwards [h₁.eventually (gt_mem_nhds one_pos),hl.eventually_ge_atTop 1,eventually_ge_atTop 1] with n h₂ h₃ h₄
  have hn₀ : (0:ℝ) < n := by exact_mod_cast h₄
  let L := balancedDepth n
  have h₅ : n < 2^(L+1)*(L+1)^2 := by
    by_cases h : L+1 ≤ n
    · exact not_le.mp (Nat.findGreatest_is_greatest (P := fun l => 2^l*l^2 ≤ n) (Nat.lt_succ_self L) h)
    · have h' : n < L+1 := not_le.mp h
      calc n < L+1 := h'
        _ ≤ 2^(L+1)*(L+1)^2 := by nlinarith [Nat.one_le_two_pow (n := L+1),Nat.zero_le L]
  have h₆ : (L:ℝ) ≤ 2*log n := by
    rcases Nat.eq_zero_or_pos L with h | h
    · rw [h,Nat.cast_zero]
      linarith
    have h₇ : 2^L*L^2 ≤ n := Nat.findGreatest_spec (P := fun l => 2^l*l^2 ≤ n) (m := 0) (Nat.zero_le _) (by simp)
    have h₈ : (2:ℝ)^L ≤ n := by
      exact_mod_cast (Nat.le_mul_of_pos_right _ (pow_pos h 2)).trans h₇
    have h₉ := log_le_log (by positivity) h₈
    rw [log_pow] at h₉
    nlinarith [log_two_gt_d9,Nat.cast_nonneg (α := ℝ) L]
  have h₇ : (n:ℝ) < 2^(L+1)*(L+1)^2 := by exact_mod_cast h₅
  have h₈ : ((L:ℝ)+1)^2 ≤ 16*log n^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) L]
  have h₉ : 32*log n^2 < ((n:ℝ)^ε)^2 := by
    have h : 0 < ((n:ℝ)^ε)^2 := by positivity
    rw [div_pow,mul_div_assoc',div_lt_one h] at h₂
    exact h₂
  have ha : (n:ℝ)^β*((n:ℝ)^ε)^2 = n := by
    rw [← rpow_mul_natCast hn₀.le,← rpow_add hn₀,show β+ε*(2:ℕ) = 1 by simp only [ε]; push_cast; ring,rpow_one]
  have hb : (0:ℝ) < (n:ℝ)^β := by positivity
  change (n:ℝ)^β < 2^L
  have hc : (n:ℝ) < 2^L*(32*log n^2) := by
    rw [pow_succ] at h₇
    have h : (0:ℝ) < 2^L := by positivity
    nlinarith
  have hd : 0 < 32*log n^2 := by positivity
  by_contra hh
  have hh := not_lt.mp hh
  nlinarith [mul_le_mul_of_nonneg_right hh hd.le,mul_lt_mul_of_pos_left h₉ hb]

section Schedules

variable {κ : ℝ}

/-- The normalized exponential weights. -/
def normalizedWeight (κ : ℝ) (L k : ℕ) : I :=
  ⟨if k < L then exp (-(κ*(k+1)))/∑ h ∈ Finset.range (L+1), exp (-(κ*h)) else 0,by
    split
    · rename_i hk
      have h₁ : exp (-(κ*(k+1))) ≤ ∑ h ∈ Finset.range (L+1), exp (-(κ*h)) := by
        have h := Finset.single_le_sum (f := fun h : ℕ => exp (-(κ*h))) (fun _ _ => (exp_pos _).le)
          (Finset.mem_range.mpr (by lia : k+1 < L+1))
        push_cast at h
        exact h
      have h₂ := (exp_pos (-(κ*(k+1)))).trans_le h₁
      exact ⟨by positivity,(div_le_one h₂).mpr h₁⟩
    · exact ⟨le_rfl,zero_le_one⟩⟩

/-- Weight one at the first levels and exponential weights below them. -/
def flatWeight (κ : ℝ) (hκ : 0 ≤ κ) (m L k : ℕ) : I :=
  ⟨if k < L then if k ≤ m then 1 else exp (-(κ*(k+1))) else 0,by
    split
    · split
      · exact ⟨zero_le_one,le_rfl⟩
      · exact ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩
    · exact ⟨le_rfl,zero_le_one⟩⟩

theorem normalizedWeight_zero {L k : ℕ} (h : L ≤ k) : normalizedWeight κ L k = 0 :=
  Subtype.ext (ite_eq_right (not_lt.mpr h))

theorem flatWeight_zero {hκ : 0 ≤ κ} {m L k : ℕ} (h : L ≤ k) : flatWeight κ hκ m L k = 0 :=
  Subtype.ext (ite_eq_right (not_lt.mpr h))

/-- Exponential weights are at least polynomial in the sample size. -/
theorem weight_lower (hκ : 0 < κ) {a : ℝ} (ha : 0 < a) {L : ℕ → ℕ} (hL : DeepEnough L) :
    ∀ β < (1:ℝ), ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (2:ℝ)^k ≤ (n:ℝ)^β →
      k < L n ∧ (n:ℝ)^(-(κ/log 2+1)) ≤ a*exp (-(κ*(k+1))) := by
  intro β hβ
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : 0 < log 2 := log_pos one_lt_two
  filter_upwards [hL β hβ,hn.eventually_ge_atTop (a*exp (-κ))⁻¹,eventually_ge_atTop 1] with n h₁ h₂ h₃ k hk
  have hn₀ : (0:ℝ) < n := by exact_mod_cast h₃
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast h₃
  refine ⟨(pow_lt_pow_iff_right₀ (one_lt_two (α := ℝ))).mp (hk.trans_lt h₁),?_⟩
  have h₄ : (2:ℝ)^k ≤ n := hk.trans (by simpa using rpow_le_rpow_of_exponent_le hn₁ hβ.le)
  have h₅ := log_le_log (by positivity) h₄
  rw [log_pow] at h₅
  have h₆ : (n:ℝ)^(-(κ/log 2)) ≤ exp (-(κ*k)) := by
    rw [rpow_def_of_pos hn₀]
    refine exp_le_exp.mpr ?_
    have h := mul_le_mul_of_nonneg_left h₅ (by positivity : 0 ≤ κ/log 2)
    have h' : κ/log 2*(k*log 2) = κ*k := by field_simp
    rw [h'] at h
    linarith
  have h₇ : (n:ℝ)⁻¹ ≤ a*exp (-κ) := inv_le_of_inv_le₀ (by positivity) h₂
  rw [neg_add,rpow_add hn₀,rpow_neg_one,show -(κ*(k+1)) = -(κ*k)+-κ by ring,exp_add]
  calc _ ≤ exp (-(κ*k))*(a*exp (-κ)) := by gcongr
    _ = _ := by ring

theorem decayingWeights_normalizedWeight (hκ : 0 < κ) {L : ℕ → ℕ} (hL : DeepEnough L) :
    DecayingWeights (fun n => normalizedWeight κ (L n)) κ := by
  have hr : exp (-κ) < 1 := exp_lt_one_iff.mpr (by linarith)
  have hs (m : ℕ) : 1 ≤ ∑ h ∈ Finset.range (m+1), exp (-(κ*h)) ∧
      ∑ h ∈ Finset.range (m+1), exp (-(κ*h)) ≤ (1-exp (-κ))⁻¹ := by
    have h₁ (h : ℕ) : exp (-(κ*h)) = exp (-κ)^h := by
      rw [← exp_natCast_mul]
      congr 1
      ring
    simp only [h₁]
    refine ⟨?_,?_⟩
    · have h := Finset.single_le_sum (f := fun h : ℕ => exp (-κ)^h) (fun _ _ => by positivity)
        (Finset.mem_range.mpr m.succ_pos)
      simpa using h
    · rw [← tsum_geometric_of_lt_one (exp_pos _).le hr]
      exact (summable_geometric_of_lt_one (exp_pos _).le hr).sum_le_tsum _ fun _ _ => by positivity
  refine ⟨⟨1,one_pos,fun δ _ => Eventually.of_forall fun n k _ => ?_⟩,⟨κ/log 2+1,by positivity,fun β hβ => ?_⟩⟩
  · change (if k < L n then _ else (0:ℝ)) ≤ _
    split
    · rw [one_mul]
      refine (div_le_self (exp_pos _).le (hs _).1).trans (exp_le_exp.mpr ?_)
      linarith
    · positivity
  · filter_upwards [weight_lower hκ (by linarith : 0 < 1-exp (-κ)) hL β hβ] with n h k hk
    obtain ⟨h₁,h₂⟩ := h k hk
    refine h₂.trans ?_
    change _ ≤ (if k < L n then _ else (0:ℝ))
    rw [ite_eq_left h₁,le_div_iff₀ (one_pos.trans_le (hs _).1)]
    have h₃ := mul_le_mul_of_nonneg_left (hs (L n)).2 (by linarith : 0 ≤ 1-exp (-κ))
    rw [mul_inv_cancel₀ (by linarith)] at h₃
    calc _ = exp (-(κ*(k+1)))*((1-exp (-κ))*∑ h ∈ Finset.range (L n+1), exp (-(κ*h))) := by ring
      _ ≤ _ := mul_le_of_le_one_right (exp_pos _).le h₃

theorem decayingWeights_flatWeight (hκ : 0 < κ) {L m : ℕ → ℕ} (hL : DeepEnough L)
    (hm : Tendsto (fun n : ℕ => (m n:ℝ)/log n) atTop (𝓝 0)) :
    DecayingWeights (fun n => flatWeight κ hκ.le (m n) (L n)) κ := by
  have hl : Tendsto (fun n : ℕ => log n) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨⟨1,one_pos,fun δ hδ => ?_⟩,⟨κ/log 2+1,by positivity,fun β hβ => ?_⟩⟩
  · filter_upwards [hm.eventually (gt_mem_nhds hδ),hl.eventually_gt_atTop 0] with n h₁ h₂ k hk
    have h₃ : m n < k := by exact_mod_cast ((div_lt_iff₀ h₂).mp h₁).trans_le hk
    change (if k < L n then if k ≤ m n then 1 else _ else (0:ℝ)) ≤ _
    rw [ite_eq_right (not_le.mpr h₃),one_mul]
    split
    · refine exp_le_exp.mpr ?_
      linarith
    · positivity
  · filter_upwards [weight_lower hκ one_pos hL β hβ] with n h k hk
    obtain ⟨h₁,h₂⟩ := h k hk
    rw [one_mul] at h₂
    refine h₂.trans ?_
    change _ ≤ (if k < L n then if k ≤ m n then 1 else _ else (0:ℝ))
    rw [ite_eq_left h₁]
    split
    · exact exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    · exact le_rfl

end Schedules

end NonparametricBayes
