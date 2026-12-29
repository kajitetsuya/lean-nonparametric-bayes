/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SieveLimit

/-! # Source forms of the sieve hypotheses and conclusions
Rousseau and Szabó, arXiv:1609.05067v4, the dominated model, PDF p. 4, condition H, (10), p. 8, Remark 2, p. 9, and Theorems 1 and 2, pp. 11–14. The filter of large sample sizes and truths in a class turns a row bound into the uniform limit inferior of the paper. Condition H supplies the oracle weight when the oracle label is at most the sample size. It supplies the hyperprior tail when the cutoff is large relative to the decay constant, which the printed cutoff does not ensure. A dominated model supplies weights with a common normalization.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical Topology
namespace NonparametricBayes.SieveCoverage

section Uniform
variable {T : ℕ → Type*}

/-- Large sample sizes, with any truth in the class. -/
def uniformly (Θ₀ : ∀ n, Set (T n)) : Filter (Σ n, T n) :=
  comap Sigma.fst atTop ⊓ 𝓟 {q | q.2 ∈ Θ₀ q.1}

theorem uniformly_iff {Θ₀ : ∀ n, Set (T n)} {p : (Σ n, T n) → Prop} :
    (∀ᶠ q in uniformly Θ₀, p q) ↔ ∀ᶠ n in atTop, ∀ θ ∈ Θ₀ n, p ⟨n,θ⟩ := by
  rw [uniformly,eventually_inf_principal,eventually_comap]
  exact eventually_congr (Eventually.of_forall fun n =>
    ⟨fun h θ ht => h ⟨n,θ⟩ rfl ht,by rintro h ⟨_,θ⟩ rfl ht;exact h θ ht⟩)

/-- A row bound along `uniformly` is a uniform lower bound for the coverage. -/
theorem uniform_coverage {Θ₀ : ∀ n, Set (T n)} {Y : (Σ n, T n) → Type*} [∀ q, MeasurableSpace (Y q)]
    {P : ∀ q, Measure (Y q)} [∀ q, IsProbabilityMeasure (P q)] {A : ∀ q, Set (Y q)} {η : ℝ≥0∞}
    (h : ∀ᶠ q in uniformly Θ₀, P q (A q)ᶜ ≤ η) :
    1-η ≤ liminf (fun n => ⨅ θ ∈ Θ₀ n, P ⟨n,θ⟩ (A ⟨n,θ⟩)) atTop := by
  refine le_liminf_of_le (by isBoundedDefault) ((uniformly_iff.mp h).mono fun n hn => ?_)
  refine le_iInf₂ fun θ ht => tsub_le_iff_right.mpr ?_
  calc 1 = P ⟨n,θ⟩ univ := measure_univ.symm
    _ ≤ P ⟨n,θ⟩ (A ⟨n,θ⟩) + P ⟨n,θ⟩ (A ⟨n,θ⟩)ᶜ := by
      rw [← union_compl_self (A ⟨n,θ⟩)]
      exact measure_union_le _ _
    _ ≤ _ := add_le_add le_rfl (hn θ ht)

end Uniform

section Hyperprior
variable {ι : Type*} {l : Filter ι} {c₁ c₂ D a : ℝ}

/-- The lower part of H gives the weight of the oracle label, at any larger exponent. -/
theorem eventually_oracle_weight_le {ω : ι → ℕ → ℝ≥0∞} {K : ι → ℕ} {n s : ι → ℝ} {η : ℝ}
    (ha : 0 < a)
    (hη : 0 < η) (hc : 0 ≤ c₂) (hs : Tendsto s l atTop)
    (h : ∀ᶠ i in l, ENNReal.ofReal (a*exp (-(c₂*K i*log (K i)))) ≤ ω i (K i))
    (hK : ∀ᶠ i in l, 0 < K i ∧ (K i:ℝ) ≤ n i ∧ K i*log (n i) ≤ s i) :
    ∀ᶠ i in l, ENNReal.ofReal (exp (-((c₂+η)*s i))) ≤ ω i (K i) := by
  filter_upwards [h,hK,(hs.const_mul_atTop hη).eventually
    (eventually_ge_atTop (-log a))] with i h ⟨h₀,h₁,h₂⟩ h₃
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) h
  rw [← exp_log ha,← exp_add]
  refine exp_le_exp.mpr ?_
  have := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
    (log_le_log (Nat.cast_pos.mpr h₀) h₁) (Nat.cast_nonneg (K i))).trans h₂) hc
  linarith

theorem geometric_tail_eq (hc : 0 < c₁) (ha : 0 ≤ a) :
    (∑' k : ℕ, ENNReal.ofReal (a*exp (-c₁)^k)) = ENNReal.ofReal (a*(1-exp (-c₁))⁻¹) := by
  have hq : exp (-c₁) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
  have hg := (hasSum_geometric_of_lt_one (exp_pos (-c₁)).le hq).mul_left a
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hg.summable,hg.tsum_eq]

theorem tsum_eq {v : ℕ → ℝ≥0∞} (m : ℕ) (h : ∀ k ∈ Finset.range m, v k = 0) :
    (∑' k, v k) = ∑' k, v (k+m) := by
  have he := Summable.sum_add_tsum_nat_add' (f := v) (k := m) CompleteLattice.summable
  rw [Finset.sum_eq_zero h,zero_add] at he
  exact he.symm

/-- The price of the constant and of the geometric sum in the hyperprior tail. -/
def tailCost (a c₁ : ℝ) := log a-log (1-exp (-c₁))

theorem cutoff_exponent_le (hc : 0 < c₁) (ha : 0 < a) {t b : ℝ} (h : b+tailCost a c₁ ≤ t) :
    a*exp (-t)*(1-exp (-c₁))⁻¹ ≤ exp (-b) := by
  have hp : 0 < 1-exp (-c₁) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
  have he : (1-exp (-c₁))⁻¹ = exp (-log (1-exp (-c₁))) := by
    rw [exp_neg (log _),exp_log hp]
  rw [he]
  nth_rw 1 [← exp_log ha]
  rw [← exp_add,← exp_add]
  unfold tailCost at h
  exact exp_le_exp.mpr (by linarith)

/-- The upper part of H gives the tail beyond a cutoff that dominates the leakage exponent. -/
theorem hyper_tail_le {ω : ℕ → ℝ≥0∞} {s : ℝ} {N : ℕ} (h₀ : ω 0 = 0) (ha : 0 < a)
    (h : ∀ i, N < i → ω i ≤ ENNReal.ofReal (a*exp (-(c₁*i)))) (hc : 0 < c₁)
    (hN : D*s+tailCost a c₁ ≤ c₁*N) :
    (∑' k, if k ∈ Finset.Icc 1 N then 0 else ω k) ≤ ENNReal.ofReal (exp (-(D*s))) := by
  rw [tsum_eq (N+1) fun k hk => ?_]
  · refine (tsum_le_tsum fun k => ?_).trans ((geometric_tail_eq hc
      (by positivity : 0 ≤ a*exp (-(c₁*N)))).trans_le
        (ENNReal.ofReal_le_ofReal (cutoff_exponent_le hc ha hN)))
    rw [ite_eq_right fun hi => by have := (Finset.mem_Icc.mp hi).2;omega]
    refine (h _ (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ha.le
    rw [← exp_natCast_mul,← exp_add]
    refine exp_le_exp.mpr ?_
    push_cast
    linarith
  · by_cases hi : k ∈ Finset.Icc 1 N
    · exact ite_eq_left hi
    rw [ite_eq_right hi]
    rw [Finset.mem_Icc] at hi
    have := Finset.mem_range.mp hk
    rw [show k = 0 by omega,h₀]

/-- The rounded cutoff `⌊A K log n⌋` suffices eventually when `2D < c₁A`. -/
theorem eventually_add_tailCost_le {s m : ι → ℝ} {N : ι → ℕ} {A : ℝ}
    (hs : Tendsto s l atTop) (hc : 0 < c₁) (hA : 0 < A) (hD : 2*D < c₁*A)
    (hm : ∀ᶠ i in l, s i ≤ 2*m i) (hN : ∀ᶠ i in l, A*m i < N i+1) :
    ∀ᶠ i in l, D*s i+tailCost a c₁ ≤ c₁*N i := by
  have hd : 0 < c₁*A/2-D := by linarith
  filter_upwards [hm,hN,(hs.const_mul_atTop hd).eventually
    (eventually_ge_atTop (tailCost a c₁+c₁))] with i h₁ h₂ h₃
  have h₄ := mul_le_mul_of_nonneg_left h₂.le hc.le
  have h₅ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ c₁*A/2)
  linarith

/-- A geometric hyperprior with `c₁ ≤ 1` violates the tail condition at the printed cutoff. -/
theorem eventually_lt_tsum_geometric_tail {ω : ι → ℕ → ℝ≥0∞} {s m : ι → ℝ} {N : ι → ℕ} {A : ℝ}
    (ha : 0 < a)
    (hc : c₁ ≤ 1) (hA : 0 ≤ A) (hD : A < D) (hs : Tendsto s l atTop)
    (hm : ∀ᶠ i in l, m i ≤ s i) (hN : ∀ᶠ i in l, (N i:ℝ) ≤ A*m i)
    (h : ∀ i, ∀ k : ℕ, 0 < k → ENNReal.ofReal (a*exp (-(c₁*k))) ≤ ω i k) :
    ∀ᶠ i in l, ENNReal.ofReal (exp (-(D*s i))) <
      ∑' k, if k ∈ Finset.Icc 1 (N i) then 0 else ω i k := by
  filter_upwards [hm,hN,(hs.const_mul_atTop (sub_pos.mpr hD)).eventually
    (eventually_gt_atTop (1-log a))] with i h₁ h₂ h₃
  refine lt_of_lt_of_le ?_ (le_tsum _ (N i+1))
  rw [ite_eq_right (by simp)]
  refine lt_of_lt_of_le ?_ (h i (N i+1) (Nat.succ_pos _))
  refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
  rw [← exp_log ha,← exp_add]
  refine exp_lt_exp.mpr ?_
  push_cast
  have h₅ : (N i:ℝ) ≤ A*s i := h₂.trans (mul_le_mul_of_nonneg_left h₁ hA)
  have h₆ : c₁*(N i+1) ≤ N i+1 := mul_le_of_le_one_left (by positivity) hc
  linarith

/-- The printed leakage exponent, with its constant, exceeds the evidence exponent of the
hierarchical posterior. -/
theorem evidence_exponent_lt_leakage_exponent {s : ι → ℝ} (hs : Tendsto s l atTop) {c₃ c₄ : ℝ}
    (A : ℝ) :
    c₂+(c₃+c₄+1) < c₂+c₃+c₄+3/2 ∧
    ∀ᶠ i in l, A*exp (-((c₂+c₃+c₄+2)*s i)) ≤ exp (-((c₂+c₃+c₄+3/2)*s i)) := by
  refine ⟨by linarith,?_⟩
  filter_upwards [hs.eventually (eventually_ge_atTop (2*|A|))] with i hi
  have h₁ : A ≤ exp (s i/2) := by
    have := add_one_le_exp (s i/2)
    linarith [le_abs_self A]
  refine (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

/-- A polynomial search has the exponent of its degree. -/
theorem search_size_le {I : Finset ℕ} {H n s : ℝ} (hH : 0 ≤ H) (hn : 0 < n) (hs : log n ≤ s)
    (h : (I.card:ℝ) ≤ n^H) : (I.card:ℝ) ≤ exp (H*s) := by
  refine h.trans ?_
  rw [rpow_def_of_pos hn,mul_comm]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs hH)

end Hyperprior

section Dominated
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure Y}
    {p : Y → X → ℝ≥0∞} {x : X}

/-- The likelihood ratio against the truth. -/
def truthRatio (p : Y → X → ℝ≥0∞) (x : X) (y : Y) (z : X) := p y z/p y x

theorem ratio_measurable (hp : Measurable (Function.uncurry p)) :
    Measurable (Function.uncurry (truthRatio p x)) :=
  hp.div (hp.comp (measurable_fst.prodMk measurable_const))

theorem ratio_mean_le (hp : Measurable (Function.uncurry p)) {z : X} (hz : (∫⁻ y, p y z ∂μ) ≤ 1) :
    (∫⁻ y, truthRatio p x y z ∂μ.withDensity fun y => p y x) ≤ 1 := by
  have hs (z) : Measurable fun y => p y z := hp.comp measurable_prodMk_right
  refine (lintegral_withDensity_eq_lintegral_mul μ (hs x)
    (show Measurable fun y => truthRatio p x y z from (hs z).div (hs x))).trans_le ?_
  exact (lintegral_mono fun y => ENNReal.mul_div_le).trans hz

theorem ae_truth_positive_mem_Ioo (hp : Measurable (Function.uncurry p)) (hx : (∫⁻ y, p y x ∂μ) ≠ ∞)
    :
    ∀ᵐ y ∂μ.withDensity (fun y => p y x), p y x ∈ Ioo (0:ℝ≥0∞) ∞ := by
  have hs : Measurable fun y => p y x := hp.comp measurable_prodMk_right
  have h₁ : ∀ᵐ y ∂μ.withDensity (fun y => p y x), p y x ≠ 0 := by
    rw [ae_withDensity_iff hs]
    exact Eventually.of_forall fun _ h => h
  have h₂ : ∀ᵐ y ∂μ.withDensity (fun y => p y x), p y x < ∞ :=
    (withDensity_absolutelyContinuous μ _).ae_le (ae_lt_top hs hx)
  filter_upwards [h₁,h₂] with y ha hb
  exact ⟨pos_iff_ne_zero.mpr ha,hb⟩

/-- The law used for the tests is at most the law of the model. -/
theorem ratio_law_le (hp : Measurable (Function.uncurry p)) (z : X) :
    ((μ.withDensity fun y => p y x).withDensity fun y => truthRatio p x y z) ≤
      μ.withDensity fun y => p y z := by
  have hs (z) : Measurable fun y => p y z := hp.comp measurable_prodMk_right
  rw [← withDensity_mul μ (hs x)
    (show Measurable fun y => truthRatio p x y z from (hs z).div (hs x))]
  exact withDensity_mono (Eventually.of_forall fun y => ENNReal.mul_div_le)

/-- Tests in the model are tests for the likelihood ratios. -/
theorem testable_withDensity (hp : Measurable (Function.uncurry p)) {A : Set X} {α β : ℝ≥0∞}
    (h : Testable (μ.withDensity fun y => p y x) (fun z => μ.withDensity fun y => p y z) A α β) :
    Testable (μ.withDensity fun y => p y x)
      (fun z => (μ.withDensity fun y => p y x).withDensity fun y => truthRatio p x y z) A α β := by
  obtain ⟨φ,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨φ,h₁,h₂,h₃,fun z hz => (lintegral_mono' (ratio_law_le hp z) le_rfl).trans (h₄ z hz)⟩

/-- The posteriors and the maximizers of the likelihood are those of the ratio. -/
theorem ratio_posterior (hp : Measurable (Function.uncurry p)) (hx : (∫⁻ y, p y x ∂μ) ≠ ∞)
    (ρ : ℕ → Measure X) :
    ∀ᵐ y ∂μ.withDensity (fun y => p y x),
      (∀ π₀ F : Measure X, weightedUpdate π₀ (p y) F = weightedUpdate π₀ (truthRatio p x y) F) ∧
      ∀ I k, best ρ (fun _ => p) I y k ↔ best ρ (fun _ => truthRatio p x) I y k := by
  filter_upwards [ae_truth_positive_mem_Ioo hp hx] with y hy
  have he (z) : p y z = p y x*truthRatio p x y z :=
    (ENNReal.mul_div_cancel hy.1.ne' hy.2.ne).symm
  have hq (i) : evidence (ρ i) p y = p y x*evidence (ρ i) (truthRatio p x) y := by
    unfold evidence
    rw [← lintegral_const_mul' _ _ hy.2.ne]
    exact lintegral_congr he
  refine ⟨fun _ _ => weightedUpdate_factor hy he,fun I k => ?_⟩
  unfold best
  simp only [hq,ENNReal.mul_le_mul_iff_right hy.1.ne' hy.2.ne]

end Dominated

end NonparametricBayes.SieveCoverage
