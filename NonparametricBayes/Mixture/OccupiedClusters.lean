/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.AtomMatching

/-! # Small extra weight and the number of occupied clusters
Used for the interpretation of Ascolani (2026), arXiv:2606.29109v1, Corollary 1, PDF p. 8. Convergence of the mixing measure does not bound the number of clusters. If an extra atom has the weight `ε n` with `ε n → 0` and `n*ε n → ∞`, then the Wasserstein distance from the true mixing measure is at most a multiple of `ε n`, but `n` draws occupy all `K+2` atoms with a probability that converges to one. The draws are independent draws from the mixing measure, not the allocations of the posterior law.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.OccupiedClusters
open StickMixture AtomicMixture ProcessEvidence TransportDistance AtomMatching

section Draws
variable {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y] {P : Measure Y} [IsProbabilityMeasure P]

/-- The probability that `n` draws miss an atom. -/
theorem miss_le (y : Y) {p : ℝ} (hp : p ≤ P.real {y}) (n : ℕ) : (Measure.pi fun _ : Fin n => P).real {x | ∀ i, x i ≠ y} ≤ Real.exp (-(n*p)) := by
  have h₁ : {x : Fin n → Y | ∀ i, x i ≠ y} = univ.pi fun _ => {y}ᶜ := by
    ext x
    simp
  rw [h₁,measureReal_def,Measure.pi_pi,Finset.prod_const,Finset.card_univ,Fintype.card_fin,ENNReal.toReal_pow]
  change P.real {y}ᶜ^n ≤ _
  rw [probReal_compl_eq_one_sub (measurableSet_singleton y),show -(n*p) = (n : ℝ)*(-p) by ring,Real.exp_natCast_mul]
  refine pow_le_pow_left₀ (sub_nonneg.mpr measureReal_le_one) ?_ n
  linarith [Real.add_one_le_exp (-p)]

/-- **All atoms are occupied with high probability.** The number of occupied clusters is the number of distinct values. -/
theorem occupied_le {J : Type*} [Fintype J] {y : J → Y} (hy : Function.Injective y) {p : ℝ} (hp : ∀ j, p ≤ P.real {y j}) (n : ℕ) :
    (Measure.pi fun _ : Fin n => P).real {x | (range x).ncard < Fintype.card J} ≤ Fintype.card J*Real.exp (-(n*p)) := by
  have h₁ : {x : Fin n → Y | (range x).ncard < Fintype.card J} ⊆ ⋃ j, {x | ∀ i, x i ≠ y j} := fun x hx => by
    by_contra h₂
    simp only [mem_iUnion,mem_ofPred_eq] at h₂
    push Not at h₂
    have h₃ : range y ⊆ range x := by
      rintro _ ⟨j,rfl⟩
      exact h₂ j
    have h₄ := ncard_le_ncard h₃ (finite_range x)
    rw [← image_univ,ncard_image_of_injective _ hy,ncard_univ,Nat.card_eq_fintype_card] at h₄
    exact absurd (show (range x).ncard < Fintype.card J from hx) (not_lt.mpr h₄)
  refine (measureReal_mono h₁).trans ((measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun j _ => miss_le (y j) (hp j) n).trans (le_of_eq ?_)))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
end Draws

universe v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The mixing measure with one extra atom `b` of weight `ε`. -/
def contaminate (Q : Measure E) (b : E) (ε : ℝ) : Measure E := ENNReal.ofReal (1-ε) • Q+ENNReal.ofReal ε • Measure.dirac b

variable {Q : Measure E} [IsProbabilityMeasure Q] {K : ℕ} {w : ℕ → ℝ} {a : ℕ → E}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem isProbabilityMeasure_contaminate (b : E) {ε : ℝ} (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1) :
    IsProbabilityMeasure (contaminate Q b ε) := ⟨by
  rw [contaminate,add_apply,smul_apply,smul_apply,measure_univ,measure_univ,smul_eq_mul,smul_eq_mul,mul_one,mul_one,← ENNReal.ofReal_add (sub_nonneg.mpr h₁) h₀,sub_add_cancel,ENNReal.ofReal_one]⟩

/-- The Wasserstein distance is at most the extra weight times the diameter. -/
theorem wasserstein_le (hQ : Truth Q K w a) {Θ : Set E} (hΘ : MeasurableSet Θ)
    (ha : ∀ k ≤ K, a k ∈ Θ) {b : E} (hb : b ∈ Θ) {C : ℝ} (hC : ∀ x ∈ Θ, ∀ y ∈ Θ, ‖x-y‖ ≤ C) {ε : ℝ}
      (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1) :
    wasserstein 1 (contaminate Q b ε) Q ≤ ENNReal.ofReal (ε*C) := by
  have := isProbabilityMeasure_contaminate (Q := Q) b h₀ h₁
  have hw (k : Fin (K+1)) : 0 ≤ w k := (hQ.pos k (Nat.lt_succ_iff.mp k.2)).le
  have hsum : ∑ k : Fin (K+1), w k = 1 := by rw [← hQ.total,Finset.sum_range]
  have hE : Q = ∑ k : Fin (K+1), ENNReal.ofReal (w k) • Measure.dirac (a k) := by
    refine Measure.ext fun S hS => ?_
    rw [hQ.eq,Finset.sum_range]
  have hs : ∑ k : Fin (K+1), ENNReal.ofReal ((1-ε)*w k) • Measure.dirac (a k) = ENNReal.ofReal (1-ε) • Q := by
    conv_rhs => rw [hE]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [smul_smul,ENNReal.ofReal_mul (sub_nonneg.mpr h₁)]
  have hQS := hQ.series.ae fun k => ha k (Nat.lt_succ_iff.mp k.2)
  have h₂ :=
      transport_le (c := edist) (P := contaminate Q b ε) (Q := Q) measurable_edist
        (v := fun k : Fin (K+1) => ENNReal.ofReal ((1-ε)*w k)) (x := fun k => a k)
          (y := fun k => a k) (fun k => ENNReal.ofReal_ne_top)
    (by rw [hs]; exact Measure.le_add_right le_rfl)
    (by
      rw [hs]
      refine Measure.le_iff.mpr fun S _ => ?_
      rw [smul_apply,smul_eq_mul]
      exact mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr (by linarith)))
    (by
      rw [contaminate,ae_add_measure_iff]
      exact ⟨Measure.ae_smul_measure hQS _,Measure.ae_smul_measure ((ae_dirac_iff hΘ).mpr hb) _⟩) hQS (C := ENNReal.ofReal C) fun x hx y hy => by
      rw [edist_dist,dist_eq_norm]; exact ENNReal.ofReal_le_ofReal (hC x hx y hy)
  refine h₂.trans (le_of_eq ?_)
  simp only [edist_self,mul_zero,Finset.sum_const_zero,zero_add]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (sub_nonneg.mpr h₁) (hw k),← Finset.mul_sum,hsum,mul_one,← ENNReal.ofReal_one,← ENNReal.ofReal_sub _ (sub_nonneg.mpr h₁),sub_sub_cancel,← ENNReal.ofReal_mul h₀]

/-- **Small extra weight does not give a small number of clusters.** The mixing measures converge to the true one at the rate `ε n`, and the draws from them occupy at least `K+2` clusters with probability converging to one. -/
theorem clusters_exceed (hQ : Truth Q K w a) (hd : ∀ j ≤ K, ∀ k ≤ K, j ≠ k → a j ≠ a k) {b : E} (hb : ∀ k ≤ K, a k ≠ b) {ε : ℕ → ℝ} (h₀ : ∀ n, 0 ≤ ε n) (h₁ : ∀ n, ε n ≤ 1) (h₂ : Tendsto ε atTop (𝓝 0)) (h₃ : Tendsto (fun n : ℕ => n*ε n) atTop atTop) :
    (∃ C : ℝ, ∀ n, wasserstein 1 (contaminate Q b (ε n)) Q ≤ ENNReal.ofReal (C*ε n)) ∧
      Tendsto (fun n => (Measure.pi fun _ : Fin n => contaminate Q b (ε n)).real {θ | (range θ).ncard < K+2}) atTop (𝓝 0) := by
  constructor
  · let S : Set E := insert b (range fun k : Fin (K+1) => a k)
    have hS : S.Finite := (finite_range _).insert b
    obtain ⟨C,hC⟩ := hS.isBounded.exists_norm_le
    refine ⟨C+C,fun n => ?_⟩
    rw [mul_comm]
    exact wasserstein_le hQ hS.measurableSet (fun k hk => Or.inr ⟨⟨k,Nat.lt_succ_iff.mpr hk⟩,rfl⟩)
        (Or.inl rfl) (fun x hx y hy => (norm_sub_le x y).trans (add_le_add (hC x hx) (hC y hy)))
          (h₀ n) (h₁ n)
  · obtain ⟨c,hc,hcw⟩ : ∃ c > 0, ∀ k : Fin (K+1), c ≤ w k :=
      ⟨Finset.univ.inf' ⟨0,Finset.mem_univ 0⟩ fun k : Fin (K+1) => w k,(Finset.lt_inf'_iff _).mpr fun k _ => hQ.pos k (Nat.lt_succ_iff.mp k.2),fun k => Finset.inf'_le _ (Finset.mem_univ k)⟩
    let y : Option (Fin (K+1)) → E := fun o => o.elim b fun k => a k
    have hy : Function.Injective y := by
      rintro (_ | j) (_ | k) h
      · rfl
      · exact (hb k (Nat.lt_succ_iff.mp k.2) h.symm).elim
      · exact (hb j (Nat.lt_succ_iff.mp j.2) h).elim
      · by_contra h₄
        exact hd j (Nat.lt_succ_iff.mp j.2) k (Nat.lt_succ_iff.mp k.2) (fun h₅ => h₄ (congrArg some (Fin.ext h₅))) h
    have hcard : Fintype.card (Option (Fin (K+1))) = K+2 := by rw [Fintype.card_option,Fintype.card_fin]
    have h₄ : Tendsto (fun n : ℕ => ((K+2 : ℕ) : ℝ)*Real.exp (-(n*ε n))) atTop (𝓝 0) := by
      have h₅ := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h₃).const_mul ((K+2 : ℕ) : ℝ)
      rwa [mul_zero] at h₅
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₄ (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [h₂.eventually_le_const (show (0 : ℝ) < min (1/2) (c/2) by positivity)] with n hn
    have hn₁ := hn.trans (min_le_left _ _)
    have hn₂ := hn.trans (min_le_right _ _)
    have := isProbabilityMeasure_contaminate (Q := Q) b (h₀ n) (h₁ n)
    have hp (o : Option (Fin (K+1))) : ε n ≤ (contaminate Q b (ε n)).real {y o} := by
      refine (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp ?_
      rw [contaminate,add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
      rcases o with _ | k
      · refine le_trans (le_of_eq ?_) le_add_self
        rw [show y none = b from rfl,Measure.dirac_apply_of_mem (mem_singleton b),mul_one]
      · refine le_trans ?_ le_self_add
        have h₅ : ENNReal.ofReal (w k) ≤ Q {a k} := by
          rw [hQ.eq,Finset.sum_range,sum_apply]
          refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun j : Fin (K+1) => (ENNReal.ofReal (w j) • Measure.dirac (a j)) {(a k : E)}) (fun _ _ => zero_le) (Finset.mem_univ k))
          rw [smul_apply,Measure.dirac_apply_of_mem (mem_singleton _),smul_eq_mul,mul_one]
        refine le_trans ?_ (mul_le_mul_right h₅ _)
        rw [← ENNReal.ofReal_mul (by linarith)]
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [hcw k]
    have h₆ := occupied_le hy hp n
    rwa [hcard] at h₆

/-- The case of the rate `n^(-1/2+γ)` of the posterior. -/
theorem clusters_exceed_rate (hQ : Truth Q K w a) (hd : ∀ j ≤ K, ∀ k ≤ K, j ≠ k → a j ≠ a k) {b : E} (hb : ∀ k ≤ K, a k ≠ b) {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1/2) :
    (∃ C : ℝ, ∀ n : ℕ, wasserstein 1 (contaminate Q b ((n : ℝ)^(-(1/2-γ)))) Q ≤ ENNReal.ofReal (C*(n : ℝ)^(-(1/2-γ)))) ∧
      Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => contaminate Q b ((n : ℝ)^(-(1/2-γ)))).real {θ | (range θ).ncard < K+2}) atTop (𝓝 0) := by
  refine clusters_exceed hQ hd hb (ε := fun n : ℕ => (n : ℝ)^(-(1/2-γ))) (fun n => by positivity) (fun n => ?_) ((tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop) ?_
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Nat.cast_zero,Real.zero_rpow (by linarith)]
      exact zero_le_one
    · exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by linarith)
  · refine ((tendsto_rpow_atTop (show 0 < 1/2+γ by linarith)).comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    change (n : ℝ)^(1/2+γ) = n*(n : ℝ)^(-(1/2-γ))
    rw [← Real.rpow_one_add' hn'.le (by linarith)]
    congr 1
    ring

end NonparametricBayes.OccupiedClusters
end
