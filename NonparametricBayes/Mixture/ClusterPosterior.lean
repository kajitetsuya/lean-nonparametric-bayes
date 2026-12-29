/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.PartitionSums
public import NonparametricBayes.Mixture.BlockMeans
public import NonparametricBayes.Mixture.ConcentrationRatio

/-! # The posterior law of the number of clusters
Ascolani, Lijoi, Rebaudo, and Zanella, arXiv:2205.12924v1, (2) to (4). In a Dirichlet process mixture with a prior law on the concentration parameter, the joint density of the data and of the number of clusters s is the product of an integral over the concentration parameter and a sum over the partitions with s blocks. If the prior law satisfies the assumptions A1 to A3, then the integrals for more than t clusters are of a smaller order than the one for t clusters.
-/
@[expose] public section
noncomputable section
open MeasureTheory Finset
open scoped ENNReal Nat Classical
namespace NonparametricBayes.ClusterPosterior
open PartitionSums BlockMeans ConcentrationRatio

/-- The integral over the concentration parameter for s clusters among n observations. -/
def concentration (π₀ : Measure ℝ) (n s : ℕ) : ℝ≥0∞ := ∫⁻ α, ENNReal.ofReal (α^s/∏ i ∈ range n, (α+i)) ∂π₀

variable {ι Θ : Type*} [Fintype ι] [MeasurableSpace Θ]

/-- The joint density of the data and of the number of clusters s. The likelihood of the location θ for observation i is r i θ. -/
def evidence (π₀ : Measure ℝ) (r : ι → Θ → ℝ≥0∞) (Q : Measure Θ) (s : ℕ) : ℝ≥0∞ := concentration π₀ (Fintype.card ι) s*partitionSum (weight r Q) s

/-- The posterior probability of s clusters. -/
def posterior (π₀ : Measure ℝ) (r : ι → Θ → ℝ≥0∞) (Q : Measure Θ) (s : ℕ) : ℝ≥0∞ := evidence π₀ r Q s/∑ k ∈ range (Fintype.card ι+1), evidence π₀ r Q k

theorem partitionSum_div (r : ι → Θ → ℝ≥0∞) (Q : Measure Θ) (s : ℕ) : partitionSum (weight r Q) s = BlockSums.blocks (weight r Q) s univ/(s ! : ℝ≥0∞) := by
  have h : (s ! : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [ENNReal.eq_div_iff h (ENNReal.natCast_ne_top _)]
  exact partitionSum_eq (weight_empty r Q) s

/-- If fewer than t clusters are impossible, then the posterior probability of t clusters is at least one minus the odds of more than t clusters. -/
theorem one_le_posterior {π₀ : Measure ℝ} {r : ι → Θ → ℝ≥0∞} {Q : Measure Θ} {t : ℕ} (h₀ : ∀ s < t, evidence π₀ r Q s = 0) (h₁ : evidence π₀ r Q t ≠ 0) (hf : ∑ k ∈ range (Fintype.card ι+1), evidence π₀ r Q k ≠ ∞) (ht : t ≤ Fintype.card ι) :
    1 ≤ posterior π₀ r Q t+(∑ k ∈ range (Fintype.card ι-t), evidence π₀ r Q (t+1+k))/evidence π₀ r Q t := by
  set S := ∑ k ∈ range (Fintype.card ι-t), evidence π₀ r Q (t+1+k)
  have e : ∑ k ∈ range (Fintype.card ι+1), evidence π₀ r Q k = evidence π₀ r Q t+S := by
    have e₁ : Fintype.card ι+1 = (t+1)+(Fintype.card ι-t) := by lia
    rw [e₁,sum_range_add,sum_range_succ,sum_eq_zero fun k hk => h₀ k (mem_range.mp hk),zero_add]
  rw [e] at hf
  have h₃ : evidence π₀ r Q t+S ≠ 0 := fun h => h₁ (add_eq_zero.mp h).1
  rw [posterior,e]
  calc (1 : ℝ≥0∞) = evidence π₀ r Q t/(evidence π₀ r Q t+S)+S/(evidence π₀ r Q t+S) := by rw [ENNReal.div_add_div_same,ENNReal.div_self h₃ hf]
    _ ≤ _ := add_le_add le_rfl (ENNReal.div_le_div_left le_self_add _)

/-- The prior law with the density p on the positive half-line. -/
def priorLaw (p : ℝ → ℝ) : Measure ℝ := (volume.restrict (Set.Ioi 0)).withDensity fun α => ENNReal.ofReal (p α)

theorem prod_range_eq_factorial (n : ℕ) (α : ℝ) : ∏ i ∈ range (n+1), (α+i) = α*n !/decay n α := by
  have h₁ : ∏ i ∈ range n, (α+((i+1 : ℕ) : ℝ)) = n !/decay n α := by
    rw [decay,prod_inv_distrib,div_inv_eq_mul,← prod_range_add_one_eq_factorial]
    push_cast
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have : (0 : ℝ) < (i : ℝ)+1 := by positivity
    field_simp
    ring
  rw [prod_range_succ',h₁]
  push_cast
  ring

variable {p : ℝ → ℝ} {β ε δ C : ℝ}

theorem concentration_eq (h : Prior p β ε δ C) (n s : ℕ) : concentration (priorLaw p) (n+1) (s+1) = ENNReal.ofReal ((n ! : ℝ)⁻¹*∫ α in Set.Ioi 0, α^s*decay n α*p α) := by
  have m₁ : Measurable fun α : ℝ => ENNReal.ofReal (α^(s+1)/∏ i ∈ range (n+1), (α+i)) := ((measurable_id.pow_const _).div (Finset.measurable_fun_prod _ fun i _ => measurable_id.add_const _)).ennreal_ofReal
  rw [concentration,priorLaw,
      lintegral_withDensity_eq_lintegral_mul _ h.measurable.ennreal_ofReal m₁,←
        integral_const_mul,ofReal_integral_eq_lintegral_ofReal
          ((h.integrableOn_pow_mul_decay_mul s n).const_mul _)]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun α hα => ?_
    have hα' : 0 < α := hα
    have hd := decay_pos n hα'.le
    have hf : (0 : ℝ) < n ! := Nat.cast_pos.mpr (Nat.factorial_pos _)
    change ENNReal.ofReal (p α)*ENNReal.ofReal (α^(s+1)/∏ i ∈ range (n+1), (α+i)) = _
    rw [← ENNReal.ofReal_mul (h.nonneg α),prod_range_eq_factorial n α]
    congr 1
    field_simp
    ring
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun α hα => ?_)
    exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt hα) _) (decay_nonneg n (le_of_lt hα))) (h.nonneg α))

theorem concentration_ne_zero (h : Prior p β ε δ C) {n : ℕ} (hn : 0 < n) (s : ℕ) :
    concentration (priorLaw p) (n+1) (s+1) ≠ 0 := by
  rw [concentration_eq h]
  have hf : (0 : ℝ) < n ! := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hs : 0 < (s : ℝ)+β+1 := by linarith [h.exponent,(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
  have hH : (0 : ℝ) < ((harmonic n : ℚ) : ℝ) := one_pos.trans_le (one_le_harmonic hn)
  have hδ := h.constant_pos
  have hε := h.range_pos
  have := h.le_denominator s hn
  exact (ENNReal.ofReal_pos.mpr (mul_pos (inv_pos.mpr hf) (lt_of_lt_of_le (by positivity) this))).ne'

theorem sum_exp_le {y : ℝ} (hy : 0 ≤ y) (t R : ℕ) : ∑ k ∈ range R, y^(k+1)*((t ! : ℝ)/(t+1+k)!) ≤ y*Real.exp y := by
  calc ∑ k ∈ range R, y^(k+1)*((t ! : ℝ)/(t+1+k)!) ≤ ∑ k ∈ range R, y*(y^k/k !) := by
        refine sum_le_sum fun k _ => ?_
        have h₁ : (t ! : ℝ)*k ! ≤ (t+1+k)! := by
          have := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add t k)
          exact_mod_cast this.trans (Nat.factorial_le (by lia))
        have h₂ : (0 : ℝ) < k ! := Nat.cast_pos.mpr (Nat.factorial_pos _)
        have h₃ : (0 : ℝ) < (t+1+k)! := Nat.cast_pos.mpr (Nat.factorial_pos _)
        have h₄ : (t ! : ℝ)/(t+1+k)! ≤ 1/k ! := by
          rw [div_le_div_iff₀ h₃ h₂]
          linarith
        calc y^(k+1)*((t ! : ℝ)/(t+1+k)!) ≤ y^(k+1)*(1/k !) := mul_le_mul_of_nonneg_left h₄ (by positivity)
          _ = _ := by ring
    _ = y*∑ k ∈ range R, y^k/k ! := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hy R) hy

/-- The integrals for more than t+1 clusters, where every further cluster has the price C. -/
theorem exists_concentration_sum (h : Prior p β ε δ C) (t : ℕ) : ∃ G, 0 ≤ G ∧ ∀ n : ℕ, 0 < n → ∀ R :
    ℕ,
    ∑ k ∈ range R, ENNReal.ofReal (C^(k+1)*(((t+1)! : ℝ)/(t+1+1+k)!))*concentration (priorLaw p) (n+1) (t+1+1+k) ≤ ENNReal.ofReal (G*((harmonic n : ℝ))⁻¹)*concentration (priorLaw p) (n+1) (t+1) := by
  obtain ⟨G,hG,h₁⟩ := h.exists_ratio t
  have hC := h.moment_nonneg
  refine ⟨C*G,mul_nonneg hC hG,fun n hn R => ?_⟩
  have hf : (0 : ℝ) < n ! := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hH : (0 : ℝ) < ((harmonic n : ℚ) : ℝ) := one_pos.trans_le (one_le_harmonic hn)
  let c : ℕ → ℝ := fun k => C^(k+1)*(((t+1)! : ℝ)/(t+1+1+k)!)
  have hc (k : ℕ) : 0 ≤ c k := by positivity
  let I : ℕ → ℝ := fun s => ∫ α in Set.Ioi 0, α^s*decay n α*p α
  have hI (s : ℕ) : 0 ≤ I s := setIntegral_nonneg measurableSet_Ioi fun α hα => mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt hα) _) (decay_nonneg n (le_of_lt hα))) (h.nonneg α)
  have e₁ (k : ℕ) : ENNReal.ofReal (c k)*concentration (priorLaw p) (n+1) (t+1+1+k) = ENNReal.ofReal (c k*((n ! : ℝ)⁻¹*I (t+1+k))) := by
    rw [show t+1+1+k = t+1+k+1 by ring,concentration_eq h,← ENNReal.ofReal_mul (hc k)]
  rw [sum_congr rfl fun k _ => e₁ k,← ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (hc k) (mul_nonneg (by positivity) (hI _)),concentration_eq h,← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e₂ : ∑ k ∈ range R, c k*((n ! : ℝ)⁻¹*I (t+1+k)) = (n ! : ℝ)⁻¹*∫ α in Set.Ioi 0, ∑ k ∈ range R, c k*(α^(t+1+k)*decay n α*p α) := by
    rw [integral_finsetSum _ fun k _ => (h.integrableOn_pow_mul_decay_mul (t+1+k) n).const_mul _,
        mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [integral_const_mul]
    ring
  have h₂ : ∫ α in Set.Ioi 0, ∑ k ∈ range R, c k*(α^(t+1+k)*decay n α*p α) ≤ ∫ α in Set.Ioi 0, C*(α^(t+1)*Real.exp (C*α)*decay n α*p α) := by
    refine setIntegral_mono_on
        (integrable_finsetSum _ fun k _ => (h.integrableOn_pow_mul_decay_mul (t+1+k) n).const_mul _)
          ((h.integrableOn_pow_mul_exp (t+1) n).const_mul _) measurableSet_Ioi fun α hα => ?_
    have hα' : 0 < α := hα
    have h₃ := sum_exp_le (mul_nonneg hC hα'.le) (t+1) R
    have h₄ := decay_nonneg n hα'.le
    have h₅ := h.nonneg α
    calc ∑ k ∈ range R, c k*(α^(t+1+k)*decay n α*p α) = α^t*decay n α*p α*∑ k ∈ range R, (C*α)^(k+1)*(((t+1)! : ℝ)/(t+1+1+k)!) := by
          rw [mul_sum]
          refine sum_congr rfl fun k _ => ?_
          simp only [c]
          rw [mul_pow]
          ring
      _ ≤ α^t*decay n α*p α*(C*α*Real.exp (C*α)) := mul_le_mul_of_nonneg_left h₃ (by positivity)
      _ = _ := by ring
  rw [integral_const_mul] at h₂
  rw [e₂]
  calc (n ! : ℝ)⁻¹*∫ α in Set.Ioi 0, ∑ k ∈ range R, c k*(α^(t+1+k)*decay n α*p α) ≤ (n ! : ℝ)⁻¹*(C*(G*((harmonic n : ℝ))⁻¹*I t)) := mul_le_mul_of_nonneg_left (h₂.trans (mul_le_mul_of_nonneg_left (h₁ n hn) hC)) (by positivity)
    _ = _ := by ring

end NonparametricBayes.ClusterPosterior
end
