/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.PrefixFactor
public import NonparametricBayes.DirichletLimit.EnvelopeLaw
public import Mathlib.Data.Fintype.CardEmbedding

/-! # Moments of exchangeable sequences
A sequence is exchangeable if the law of each prefix is invariant under permutations. The mean of a product of functions at distinct coordinates then does not depend on the coordinates. Averages over a long prefix therefore have nearly the same product moments as separate coordinates. This is the first step of de Finetti's theorem, which Ghosal and van der Vaart (2017) use for Theorem 14.7, p. 440.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes.Exchangeable

variable {S : Type*} [MeasurableSpace S]

/-- The law of a sequence is exchangeable if the law of each prefix is invariant under permutations. -/
def IsExchangeable (μ : Measure (ℕ → S)) : Prop :=
  ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), (μ.map (prefixSample n)).map (fun x => x ∘ σ) = μ.map (prefixSample n)

theorem exists_castLE_eq {n N : ℕ} (i : Fin n → Fin N) (hi : Function.Injective i) (h : n ≤ N) :
    ∃ σ : Equiv.Perm (Fin N), ∀ j, σ (Fin.castLE h j) = i j := by
  let e : {x // x ∈ range (Fin.castLE h)} ≃ {x // x ∈ range i} :=
    (Equiv.ofInjective _ (Fin.castLE_injective h)).symm.trans (Equiv.ofInjective _ hi)
  refine ⟨e.extendSubtype,fun j => ?_⟩
  rw [e.extendSubtype_apply_of_mem _ (mem_range_self j)]
  have h₁ : (Equiv.ofInjective _ (Fin.castLE_injective h)).symm ⟨Fin.castLE h j,mem_range_self j⟩ = j :=
    (Equiv.symm_apply_eq _).mpr rfl
  change ((Equiv.ofInjective _ hi) ((Equiv.ofInjective _ (Fin.castLE_injective h)).symm ⟨Fin.castLE h j,mem_range_self j⟩) : Fin N) = i j
  rw [h₁]
  rfl

theorem permuted_integral {μ : Measure (ℕ → S)} (hμ : IsExchangeable μ) {N : ℕ} (σ : Equiv.Perm (Fin N)) {g : (Fin N → S) → ℝ} (hg : Measurable g) :
    ∫ x, g (fun j => x (σ j)) ∂μ = ∫ x, g (fun j => x j) ∂μ := by
  have hp := measurable_prefixSample S N
  have hs : Measurable fun x : Fin N → S => x ∘ σ := Measurable.of_eval fun j => measurable_pi_apply (σ j)
  have h₁ := integral_map (μ := μ) hp.aemeasurable (f := fun x => g (x ∘ σ)) (hg.comp hs).aestronglyMeasurable
  have h₂ := integral_map (μ := μ) hp.aemeasurable (f := g) hg.aestronglyMeasurable
  have h₃ := integral_map (μ := μ.map (prefixSample N)) hs.aemeasurable (f := g) hg.aestronglyMeasurable
  rw [hμ N σ] at h₃
  exact h₁.symm.trans (h₃.symm.trans h₂)

theorem distinct_moments_eq {μ : Measure (ℕ → S)} (hμ : IsExchangeable μ) {n N : ℕ}
    {f : Fin n → S → ℝ} (hf : ∀ j, Measurable (f j))
    {i : Fin n → Fin N} (hi : Function.Injective i) : ∫ x, ∏ j, f j (x (i j)) ∂μ = ∫ x, ∏ j, f j (x j) ∂μ := by
  have h : n ≤ N := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective i hi
  obtain ⟨σ,hσ⟩ := exists_castLE_eq i hi h
  have h₁ := permuted_integral hμ σ (g := fun y => ∏ j, f j (y (Fin.castLE h j)))
    (Finset.measurable_fun_prod _ fun j _ => (hf j).comp (measurable_pi_apply _))
  simp only [hσ] at h₁
  exact h₁

omit [MeasurableSpace S] in
theorem product_averages_eq {n N : ℕ} (f : Fin n → S → ℝ) (x : Fin N → S) :
    ∏ j, BridgeLimit.empirical (f j) x = ((N : ℝ)^n)⁻¹*∑ i : Fin n → Fin N, ∏ j, f j (x (i j)) := by
  simp only [BridgeLimit.empirical]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,inv_pow,Finset.prod_univ_sum,Fintype.piFinset_univ]

/-- The product moments of averages over a prefix differ from the product moments of separate coordinates by at most `2*C^n` times the fraction of index vectors with a repetition. -/
theorem average_moments_le {μ : Measure (ℕ → S)} [IsProbabilityMeasure μ] (hμ : IsExchangeable μ)
    {n N : ℕ} (hN : 0 < N) {f : Fin n → S → ℝ} (hf : ∀ j, Measurable (f j))
    {C : ℝ} (hC : ∀ j s, abs (f j s) ≤ C) :
    abs (∫ x, ∏ j, BridgeLimit.empirical (f j) (prefixSample N x) ∂μ - ∫ x, ∏ j, f j (x j) ∂μ) ≤ 2*C^n*(1-(N.descFactorial n : ℝ)/(N : ℝ)^n) := by
  classical
  have hp : (0 : ℝ) < (N : ℝ)^n := pow_pos (Nat.cast_pos.mpr hN) n
  have hb (i : Fin n → ℕ) (x : ℕ → S) : ‖∏ j, f j (x (i j))‖ ≤ C^n := by
    rw [norm_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => hC j _).trans_eq ?_
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hm (i : Fin n → ℕ) : Integrable (fun x : ℕ → S => ∏ j, f j (x (i j))) μ :=
    .of_bound (Finset.measurable_fun_prod _ fun j _ => (hf j).comp (measurable_pi_apply _)).aestronglyMeasurable (C^n) (ae_of_all _ (hb i))
  let c := ∫ x, ∏ j, f j (x j) ∂μ
  let d (i : Fin n → Fin N) := ∫ x, ∏ j, f j (x (i j)) ∂μ
  have hc (i : Fin n → ℕ) : abs (∫ x, ∏ j, f j (x (i j)) ∂μ) ≤ C^n := by
    have h := norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ (hb i))
    rwa [probReal_univ,mul_one] at h
  have h₁ : ∫ x, ∏ j, BridgeLimit.empirical (f j) (prefixSample N x) ∂μ = ((N : ℝ)^n)⁻¹*∑ i, d i := by
    simp only [product_averages_eq]
    rw [integral_const_mul]
    congr 1
    exact integral_finsetSum _ fun i _ => hm fun j => i j
  have h₂ : ((N : ℝ)^n)⁻¹*∑ i, d i - c = ((N : ℝ)^n)⁻¹*∑ i, (d i-c) := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
    field_simp
  have h₃ (i : Fin n → Fin N) : abs (d i-c) ≤ if Function.Injective i then 0 else 2*C^n := by
    split_ifs with hi
    · rw [show d i = c from distinct_moments_eq hμ hf hi,sub_self,abs_zero]
    · refine (abs_sub _ _).trans ?_
      have h₄ := hc fun j => i j
      have h₅ := hc fun j => j
      change abs (d i)+abs c ≤ _
      change abs (d i) ≤ _ at h₄
      change abs c ≤ _ at h₅
      linarith
  have h₄ : ∑ i : Fin n → Fin N, (if Function.Injective i then (0 : ℝ) else 2*C^n) = 2*C^n*((N : ℝ)^n-N.descFactorial n) := by
    have h₅ : (Finset.univ.filter fun i : Fin n → Fin N => Function.Injective i).card = N.descFactorial n := by
      have h₆ := Fintype.card_embedding_eq (α := Fin n) (β := Fin N)
      rw [Fintype.card_fin,Fintype.card_fin] at h₆
      rw [← h₆,← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _)
    have h₆ := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n → Fin N))) (fun i => Function.Injective i)
    rw [h₅,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at h₆
    have h₇ : ((N.descFactorial n : ℕ) : ℝ)+((Finset.univ.filter fun i : Fin n → Fin N => ¬Function.Injective i).card : ℝ) = (N : ℝ)^n := by exact_mod_cast h₆
    rw [Finset.sum_ite,Finset.sum_const_zero,zero_add,Finset.sum_const,nsmul_eq_mul,← h₇]
    ring
  rw [h₁,h₂,abs_mul,abs_of_pos (inv_pos.mpr hp)]
  calc
    _ ≤ ((N : ℝ)^n)⁻¹*(2*C^n*((N : ℝ)^n-N.descFactorial n)) := by
      refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hp).le
      exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h₃ i).trans_eq h₄)
    _ = _ := by field_simp

theorem tendsto_descFactorial_div_pow (n : ℕ) :
    Tendsto (fun N : ℕ => (N.descFactorial n : ℝ)/(N : ℝ)^n) atTop (𝓝 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ : Tendsto (fun N : ℕ => 1-(n : ℝ)/N) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_div_atTop_nhds_zero_nat (n : ℝ)).const_sub 1
    have h₂ := h₁.mul ih
    rw [one_mul] at h₂
    refine h₂.congr' ?_
    filter_upwards [eventually_ge_atTop (n+1)] with N hN
    have h₃ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
    rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub (by lia),pow_succ]
    field_simp

/-- The product moments of averages over long prefixes converge to the product moments of separate coordinates. -/
theorem tendsto_average {μ : Measure (ℕ → S)} [IsProbabilityMeasure μ] (hμ : IsExchangeable μ)
    {n : ℕ} {f : Fin n → S → ℝ} (hf : ∀ j, Measurable (f j))
    {C : ℝ} (hC : ∀ j s, abs (f j s) ≤ C) :
    Tendsto (fun N : ℕ => ∫ x, ∏ j, BridgeLimit.empirical (f j) (prefixSample N x) ∂μ) atTop (𝓝 (∫ x, ∏ j, f j (x j) ∂μ)) := by
  have h := ((tendsto_descFactorial_div_pow n).const_sub 1).const_mul (2*C^n)
  rw [sub_self,mul_zero] at h
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h)
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact average_moments_le hμ hN hf hC

end NonparametricBayes.Exchangeable
