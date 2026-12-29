/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.RegularityEstimate

/-! # The diameter of the credible set
Castillo and Mismer, arXiv:1911.12106v2, (41), p. 15 of the PDF. Two laws that are close in the multiscale norm and satisfy the regularity constraint have densities whose uniform distance is of the optimal order up to the bound of the constraint.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes

variable {Q R : Measure (ℕ → Bool)} [IsProbabilityMeasure Q] [IsProbabilityMeasure R]

theorem abs_dyadicMean_le_sum_range (j : ℕ) (x : ℕ → Bool) :
    |dyadicMean Q j x-dyadicMean R j x| ≤ ∑ i ∈ Finset.range j, (√2)^i*|haarMass (binaryMass Q) (pathNode x i)-haarMass (binaryMass R) (pathNode x i)| := by
  rw [dyadicMean_eq,dyadicMean_eq,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← sub_mul,abs_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (√2)^i),mul_comm]
  refine le_of_eq ?_
  split <;> simp

theorem tail_geometric_le {b : ℝ} (hb₀ : 0 < b) (hb₁ : b < 1) (j m : ℕ) :
    ∑ i ∈ Finset.range j, (if m ≤ i then b^i else 0) ≤ b^m/(1-b) := by
  have hs : Summable fun i : ℕ => if m ≤ i then b^i else 0 :=
    (summable_geometric_of_lt_one hb₀.le hb₁).of_nonneg_of_le (fun i => by split <;> positivity) fun i => by
      split
      · exact le_rfl
      · positivity
  refine (hs.sum_le_tsum _ fun i _ => by split <;> positivity).trans (le_of_eq ?_)
  rw [← hs.sum_add_tsum_nat_add m,Finset.sum_eq_zero fun i hi => ite_eq_right (not_le.mpr (Finset.mem_range.mp hi)),zero_add,
    tsum_congr fun i => (ite_eq_left (Nat.le_add_left m i)).trans ((pow_add b i m).trans (mul_comm _ _)),tsum_mul_left,
    tsum_geometric_of_lt_one hb₀.le hb₁,div_eq_mul_inv]

/-- A deterministic bound for the uniform distance of two laws in the credible set. -/
theorem abs_dyadicMean_le_sqrt {α α₀ β T M V u : ℝ} (hα : 0 < α) (hα₀ : 0 < α₀) (hu : 0 ≤ u)
    (hM : 0 ≤ M) (hV : 0 ≤ V)
    {n m J : ℕ} (hn : 0 < n) (hβ : ∀ k : ℕ, (k:ℝ) ≤ m/α₀ → k*|β-α| ≤ T)
    (h₁ : ∀ l : List Bool, l.length < J → √n*|haarMass (binaryMass Q) l-haarMass (binaryMass R) l| ≤ M*V)
    (hQ : HaarBounded (binaryMass Q) α₀ m β u) (hR : HaarBounded (binaryMass R) α₀ m β u) (j : ℕ) (x : ℕ → Bool) :
    |dyadicMean Q j x-dyadicMean R j x| ≤ 3*M*V*√(2^J/n)+2*u*2^T*(((2:ℝ)^(-α))^J/(1-(2:ℝ)^(-α)))+2*u*((1/2)^m/(1-(2:ℝ)^(-α₀))) := by
  obtain ⟨hb₀,hb₁⟩ : (2:ℝ)^(-α) ∈ Ioo (0:ℝ) 1 := dyadic_decay_mem_Ioo hα
  obtain ⟨hd₀,hd₁⟩ : (2:ℝ)^(-α₀) ∈ Ioo (0:ℝ) 1 := dyadic_decay_mem_Ioo hα₀
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n:ℝ) := sqrt_pos.mpr hn₀
  let N := ⌊m/α₀⌋₊+1
  let g := fun i : ℕ => (if i < J then M*V/√n*√(2^i:ℝ) else 0)+2*u*2^T*(if J ≤ i then ((2:ℝ)^(-α))^i else 0)+
    2*u*(if N ≤ i then ((2:ℝ)^(-α₀))^i else 0)
  have hg (i : ℕ) : (√2)^i*|haarMass (binaryMass Q) (pathNode x i)-haarMass (binaryMass R) (pathNode x i)| ≤ g i := by
    let l := pathNode x i
    have hl : l.length = i := length_pathNode_eq x i
    have hsq : (√2)^i = (2:ℝ)^((i:ℝ)*(1/2)) := by rw [sqrt_eq_rpow,← rpow_mul_natCast two_pos.le,mul_comm]
    have t₁ : 0 ≤ if i < J then M*V/√n*√(2^i:ℝ) else 0 := by split <;> positivity
    have t₂ : 0 ≤ 2*u*2^T*(if J ≤ i then ((2:ℝ)^(-α))^i else 0) := mul_nonneg (by positivity) (by split <;> positivity)
    have t₃ : 0 ≤ 2*u*(if N ≤ i then ((2:ℝ)^(-α₀))^i else 0) := mul_nonneg (by positivity) (by split <;> positivity)
    by_cases hi : i < J
    · have h₂ := h₁ l (hl.trans_lt hi)
      have h₃ : (√2)^i*|haarMass (binaryMass Q) l-haarMass (binaryMass R) l| ≤ M*V/√n*√(2^i:ℝ) := by
        have e : √(2^i:ℝ) = (√2)^i := by
          rw [← sqrt_sq (by positivity : (0:ℝ) ≤ (√2)^i),← pow_mul,mul_comm i,pow_mul,sq_sqrt two_pos.le]
        rw [e,mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rwa [le_div_iff₀ hs,mul_comm]
      simp only [g,ite_eq_left hi] at t₂ t₃ ⊢
      linarith
    · have key (E : ℝ) (hE : regularityIndex α₀ m β i = E) :
          (√2)^i*|haarMass (binaryMass Q) l-haarMass (binaryMass R) l| ≤ 2*u*2^(-((i:ℝ)*E)) := by
        have q₁ := hQ l
        have q₂ := hR l
        rw [hl,hE] at q₁ q₂
        have q₃ : (2:ℝ)^((i:ℝ)*(E+1/2))*|haarMass (binaryMass Q) l-haarMass (binaryMass R) l| ≤ 2*u := by
          have := mul_le_mul_of_nonneg_left (abs_sub (haarMass (binaryMass Q) l) (haarMass (binaryMass R) l))
            (by positivity : (0:ℝ) ≤ 2^((i:ℝ)*(E+1/2)))
          linarith
        have e : (√2)^i = 2^((i:ℝ)*(E+1/2))*2^(-((i:ℝ)*E)) := by
          rw [hsq,← rpow_add two_pos]
          congr 1
          ring
        rw [e]
        have := mul_le_mul_of_nonneg_right q₃ (by positivity : (0:ℝ) ≤ 2^(-((i:ℝ)*E)))
        linarith
      by_cases hk : (i:ℝ) ≤ m/α₀
      · have h₂ := key β (ite_eq_left hk)
        have h₃ : (2:ℝ)^(-((i:ℝ)*β)) ≤ 2^T*((2:ℝ)^(-α))^i := by
          rw [← rpow_mul_natCast two_pos.le,← rpow_add two_pos]
          refine rpow_le_rpow_of_exponent_le one_le_two ?_
          have := mul_le_mul_of_nonneg_left (neg_abs_le (β-α)) i.cast_nonneg (a := (i:ℝ))
          linarith [hβ i hk]
        have h₄ : 2*u*(2:ℝ)^(-((i:ℝ)*β)) ≤ 2*u*(2^T*((2:ℝ)^(-α))^i) := by gcongr
        simp only [g,ite_eq_right hi,ite_eq_left (not_lt.mp hi)] at t₃ ⊢
        linarith
      · have h₂ := key α₀ (ite_eq_right hk)
        have h₃ : N ≤ i := Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).mpr (not_le.mp hk))
        have h₄ : (2:ℝ)^(-((i:ℝ)*α₀)) = ((2:ℝ)^(-α₀))^i := by
          rw [← rpow_mul_natCast two_pos.le]
          congr 1
          ring
        rw [h₄] at h₂
        simp only [g,ite_eq_left h₃] at t₁ t₂ ⊢
        linarith
  refine (abs_dyadicMean_le_sum_range j x).trans ((Finset.sum_le_sum fun i _ => hg i).trans ?_)
  simp only [g]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  have s₁ : ∑ i ∈ Finset.range j, (if i < J then M*V/√n*√(2^i:ℝ) else 0) ≤ 3*M*V*√(2^J/n) := by
    rw [← Finset.sum_filter]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range J)
      (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2) fun _ _ _ => by positivity).trans ?_
    rw [← Finset.mul_sum,sqrt_div' _ hn₀.le]
    calc _ ≤ M*V/√n*(3*√(2^J:ℝ)) := mul_le_mul_of_nonneg_left (root_sum_le J) (by positivity)
      _ = _ := by ring
  have s₂ := tail_geometric_le hb₀ hb₁ j J
  have s₃ : ∑ i ∈ Finset.range j, (if N ≤ i then ((2:ℝ)^(-α₀))^i else 0) ≤ (1/2)^m/(1-(2:ℝ)^(-α₀)) := by
    refine (tail_geometric_le hd₀ hd₁ j N).trans
        (div_le_div_of_nonneg_right ?_ (sub_pos.mpr hd₁).le)
    have h₂ : (m:ℝ)/α₀ ≤ N := by simp only [N]; push_cast; exact (Nat.lt_floor_add_one _).le
    rw [one_div,inv_pow,← rpow_natCast 2 m,← rpow_neg two_pos.le,← rpow_mul_natCast two_pos.le]
    refine rpow_le_rpow_of_exponent_le one_le_two ?_
    have := (div_le_iff₀ hα₀).mp h₂
    linarith
  have r₂ := mul_le_mul_of_nonneg_left s₂ (by positivity : 0 ≤ 2*u*2^T)
  have r₃ := mul_le_mul_of_nonneg_left s₃ (by positivity : 0 ≤ 2*u)
  linarith

end NonparametricBayes
