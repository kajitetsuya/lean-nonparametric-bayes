/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.CredibleTheorem

/-! # The two choices of the weights and the flat depth
Castillo and Mismer, arXiv:1911.12106v2, Theorem 4, p. 15 of the PDF. The envelope is √l log l with flat depth log n/log log n, or √l u_l with a flat depth that depends on u. The values of the envelope at finitely many levels are arbitrary positive numbers, since the printed formulas vanish at the first levels. The sequence u diverges, as (39) requires. The upper bounds on u in the source are not needed. The results are uniform over the class for each α, and the priors, the posteriors, and the credible sets do not depend on α. Uniformity over a range of α and the other depth in Remark 4 of the source are not claimed. The regularity α can be any number that is at least α₀. The condition κ > 2 log 2 replaces a large constant, and the slab is any beta law.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes

variable {b u v : ℕ → ℝ} {m : ℕ → ℕ}

theorem tendsto_log_sample_atTop : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- The conditions on the flat depth `m` for the envelope √l b_l. -/
structure FlatSchedule (b : ℕ → ℝ) (m : ℕ → ℕ) : Prop where
  deep : Tendsto m atTop atTop
  small : Tendsto (fun n : ℕ => (m n:ℝ)/log n) atTop (𝓝 0)
  gap : Tendsto (fun n : ℕ => √(m n)*b (m n)/√(log n)) atTop atTop

/-- A slowly growing divisor of log n gives a flat depth. -/
theorem flatSchedule_floor_log_div_of_divisor (hb : Monotone b) {c : ℕ → ℝ}
    (hc : Tendsto c atTop atTop) (hc₁ : ∀ᶠ n : ℕ in atTop, c n ≤ √(log n)/2)
    {A : ℝ} (hA : 0 < A) (hc₂ : ∀ᶠ n : ℕ in atTop, c n ≤ A*b ⌊√(log n)⌋₊) : FlatSchedule b fun n => ⌊log n/c n⌋₊ := by
  have key : ∀ᶠ n : ℕ in atTop, √(log n) ≤ ⌊log n/c n⌋₊ ∧ log n ≤ 2*c n*⌊log n/c n⌋₊ := by
    filter_upwards [hc.eventually_ge_atTop 1,hc₁,tendsto_log_sample_atTop.eventually_ge_atTop 1]
      with n h₁ h₂ h₃
    have hs : 1 ≤ √(log n) := Real.one_le_sqrt.mpr h₃
    have hq : √(log n)^2 = log n := sq_sqrt (by linarith)
    have hc₀ : 0 < c n := by linarith
    have h₄ : 2*√(log n) ≤ log n/c n := by
      rw [le_div_iff₀ hc₀]
      nlinarith
    have h₅ := (Nat.lt_floor_add_one (log n/c n)).le
    have h₆ : log n/c n ≤ 2*⌊log n/c n⌋₊ := by linarith
    refine ⟨by linarith,?_⟩
    have := (div_le_iff₀ hc₀).mp h₆
    linarith
  refine ⟨?_,?_,?_⟩
  · refine tendsto_natCast_atTop_iff.mp (tendsto_atTop_mono' _ (key.mono fun n h => h.1) ?_)
    exact tendsto_sqrt_atTop.comp tendsto_log_sample_atTop
  · refine squeeze_zero' (Eventually.of_forall fun n => by have := log_natCast_nonneg n; positivity) ?_ (tendsto_inv_atTop_zero.comp hc)
    filter_upwards [hc.eventually_ge_atTop 1,tendsto_log_sample_atTop.eventually_ge_atTop 1] with n
      h₁ h₂
    have hx : 0 < log n := by linarith
    refine (div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) hx.le).trans (le_of_eq ?_)
    change log n/c n/log n = (c n)⁻¹
    field_simp
  · have hd : Tendsto (fun n => A⁻¹*√(c n/2)) atTop atTop :=
      (tendsto_sqrt_atTop.comp (hc.atTop_div_const two_pos)).const_mul_atTop (inv_pos.mpr hA)
    refine tendsto_atTop_mono' _ ?_ hd
    filter_upwards [key,hc.eventually_ge_atTop 1,hc₂,tendsto_log_sample_atTop.eventually_ge_atTop 1]
      with n h₁ h₂ h₃ h₄
    have hx : 0 < log n := by linarith
    have h₅ : c n ≤ A*b ⌊log n/c n⌋₊ := by
      refine h₃.trans (mul_le_mul_of_nonneg_left (hb ?_) hA.le)
      exact Nat.cast_le.mp ((Nat.floor_le (sqrt_nonneg _)).trans h₁.1)
    have h₆ : √(c n/2)*√(log n) ≤ √(⌊log n/c n⌋₊:ℝ)*c n := by
      rw [← sqrt_mul (by positivity)]
      refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
      rw [mul_pow,sq_sqrt (Nat.cast_nonneg _)]
      nlinarith [h₁.2]
    rw [le_div_iff₀ (sqrt_pos.mpr hx),mul_assoc,inv_mul_le_iff₀ hA]
    calc _ ≤ √(⌊log n/c n⌋₊:ℝ)*c n := h₆
      _ ≤ √(⌊log n/c n⌋₊:ℝ)*(A*b ⌊log n/c n⌋₊) := mul_le_mul_of_nonneg_left h₅ (sqrt_nonneg _)
      _ = _ := by ring

/-- The first choice in the source: flat depth log n/log log n for the envelope √l log l. -/
theorem flat_schedule_log : FlatSchedule (fun k => log k) fun n => ⌊log n/log (log n)⌋₊ := by
  have hm : Monotone fun k : ℕ => log k := fun i j h => by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simpa using log_natCast_nonneg j
    · exact log_le_log (by exact_mod_cast hi) (by exact_mod_cast h)
  refine flatSchedule_floor_log_div_of_divisor hm (tendsto_log_atTop.comp tendsto_log_sample_atTop)
      ?_ (A := 4) (by norm_num) ?_
  · have h :=
      (((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero).comp
        tendsto_log_sample_atTop).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
    filter_upwards [h,tendsto_log_sample_atTop.eventually_ge_atTop 1] with n h₁ h₂
    have hs : 0 < √(log n) := sqrt_pos.mpr (by linarith)
    change log (log n)/(log n)^(1/2:ℝ) < 1/2 at h₁
    rw [← sqrt_eq_rpow,div_lt_iff₀ hs] at h₁
    change log (log n) ≤ _
    linarith
  · filter_upwards [tendsto_log_sample_atTop.eventually_ge_atTop 16] with n h₁
    have hx : 0 < log n := by linarith
    have h₂ : 4 ≤ √(log n) := le_sqrt_of_sq_le (by linarith)
    have h₃ : √(√(log n)) ≤ √(log n)/2 := by
      refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
      nlinarith
    have h₄ := Nat.lt_floor_add_one √(log n)
    have h₅ : √(√(log n)) ≤ ⌊√(log n)⌋₊ := by linarith
    have h₆ := log_le_log (sqrt_pos.mpr (by linarith)) h₅
    rw [log_sqrt (sqrt_nonneg _),log_sqrt hx.le] at h₆
    change log (log n) ≤ 4*log ⌊√(log n)⌋₊
    linarith

/-- The second choice in the source: every nondecreasing divergent sequence has a flat depth. -/
theorem exists_flat_schedule (hb : Monotone b) (hb₁ : Tendsto b atTop atTop) : ∃ m : ℕ → ℕ, FlatSchedule b m := by
  have hs : Tendsto (fun n : ℕ => √(log n)) atTop atTop :=
      tendsto_sqrt_atTop.comp tendsto_log_sample_atTop
  have h₁ : Tendsto (fun n : ℕ => b ⌊√(log n)⌋₊) atTop atTop := hb₁.comp (tendsto_nat_floor_atTop.comp hs)
  refine ⟨_,
      flatSchedule_floor_log_div_of_divisor hb (c := fun n => min (b ⌊√(log n)⌋₊) (√(log n)/2))
        (tendsto_atTop.mpr fun A => ?_)
    (Eventually.of_forall fun n => min_le_right _ _) one_pos (Eventually.of_forall fun n => (min_le_left _ _).trans_eq (one_mul _).symm)⟩
  filter_upwards [h₁.eventually_ge_atTop A,(hs.atTop_div_const two_pos).eventually_ge_atTop A] with n h₂ h₃
  exact le_min h₂ h₃

/-- Envelopes of the form √l b_l beyond finitely many levels satisfy the gap condition. -/
theorem FlatSchedule.gapEnvelope_envelope (h : FlatSchedule b m) (hb : Monotone b)
    (hb₁ : Tendsto b atTop atTop) (hv : ∀ k, 0 < v k)
    (he : ∀ᶠ k : ℕ in atTop, v k = √k*b k) (L : ℕ → ℕ) : GapEnvelope v m L := by
  refine ⟨hv,fun A => ?_,fun A => ?_⟩
  · filter_upwards [he,hb₁.eventually_ge_atTop A] with k h₁ h₂
    rw [h₁,mul_comm]
    exact mul_le_mul_of_nonneg_left h₂ (sqrt_nonneg _)
  · obtain ⟨N,hN⟩ := eventually_atTop.mp (he.and (hb₁.eventually_ge_atTop 0))
    filter_upwards
      [h.deep.eventually_ge_atTop N,h.gap.eventually_ge_atTop A,
        tendsto_log_sample_atTop.eventually_gt_atTop 0] with n h₁ h₂ h₃ k hk _
    rw [(hN k (h₁.trans hk.le)).1]
    refine ((le_div_iff₀ (sqrt_pos.mpr h₃)).mp h₂).trans ?_
    exact mul_le_mul (sqrt_le_sqrt (Nat.cast_le.mpr hk.le)) (hb hk.le) (hN _ h₁).2 (sqrt_nonneg _)

/-- Such an envelope is at most a multiple of √(log n) u_n up to depth 2 log n. -/
theorem exists_product_envelope (he : ∀ᶠ k : ℕ in atTop, v k = √k*b k) (hu : Tendsto u atTop atTop)
    {A : ℝ} (hA : 0 < A)
    (hb : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (k:ℝ) ≤ 2*log n → b k ≤ A*u n) :
    ∃ B > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (k:ℝ) ≤ 2*log n → v k ≤ B*√(log n)*u n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  let V := ∑ k ∈ Finset.range N, |v k|
  refine ⟨√2*A+1,by positivity,?_⟩
  filter_upwards
      [hb,hu.eventually_ge_atTop (max V 0),tendsto_log_sample_atTop.eventually_ge_atTop 1] with n h₁
        h₂ h₃ k hk
  have hu₀ : 0 ≤ u n := (le_max_right _ _).trans h₂
  have hs : 1 ≤ √(log n) := Real.one_le_sqrt.mpr h₃
  have h₄ : 0 ≤ √2*A*(√(log n)*u n) := by positivity
  have h₅ : u n ≤ √(log n)*u n := le_mul_of_one_le_left hu₀ hs
  by_cases h : k < N
  · have h₆ : |v k| ≤ V := Finset.single_le_sum (f := fun k => |v k|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr h)
    have h₇ := (le_abs_self (v k)).trans (h₆.trans ((le_max_left _ _).trans h₂))
    linarith
  · rw [hN k (not_lt.mp h)]
    have h₆ : √(k:ℝ) ≤ √2*√(log n) := by
      rw [← sqrt_mul two_pos.le]
      exact sqrt_le_sqrt hk
    have h₇ : √(k:ℝ)*b k ≤ √2*√(log n)*(A*u n) :=
      (mul_le_mul_of_nonneg_left (h₁ k hk) (sqrt_nonneg _)).trans (mul_le_mul_of_nonneg_right h₆ (by positivity))
    have h₈ : 0 ≤ √(log n)*u n := by positivity
    linarith

section Code

variable {X : Type*} [mX : MeasurableSpace X] {μ : Measure X} {code : X → ℕ → Bool} {α α₀ H c C κ ε p : ℝ} {j₀ : ℕ}

/-- The three conclusions of Theorem 4 of the source for the printed depth. -/
def CredibleConclusion (μ : Measure X) (code : X → ℕ → Bool) (S : ∀ n : ℕ, Kernel (Fin n → X) (ProbabilityMeasure X)) (v u : ℕ → ℝ)
    (α₀ α H c C ε : ℝ) (j₀ : ℕ) (p : ℝ) : Prop :=
  UniformCoverage μ (SelfSimilarClass μ code α H c C ε j₀)
      (fun n y => credibleSet μ code v α₀ (balancedDepth n) p (u n) y (S n y)) p ∧
    UniformDiameter μ (SelfSimilarClass μ code α H c C ε j₀)
      (fun n y => credibleSet μ code v α₀ (balancedDepth n) p (u n) y (S n y))
      (fun n => u n*holderSupRate α n) ∧
    UniformCredibility μ (SelfSimilarClass μ code α H c C ε j₀) S
      (fun n y => credibleSet μ code v α₀ (balancedDepth n) p (u n) y (S n y)) p

variable [IsProbabilityMeasure μ] {Γ : ℕ → Measure (ProbabilityMeasure X)} [∀ n, IsProbabilityMeasure (Γ n)]
  {S : ∀ n : ℕ, Kernel (Fin n → X) (ProbabilityMeasure X)} [∀ n, IsMarkovKernel (S n)]

/-- Theorem 4 of the source for the printed prior with a flat depth that fits the envelope. -/
theorem credibleConclusion_flat_set {a : Bool → ℝ≥0} (ha : ∀ i, 0 < a i) (hc : Measurable code)
    (hg : mX = MeasurableSpace.pi.comap code) (hμ : μ.map code = uniformPaths Bool)
    (hα₀ : 0 < α₀) (hα₁ : α₀ ≤ α) (hc₀ : 0 < c) (hC : c ≤ C) (hε : 0 < ε) (hκ₀ : 0 < κ) (hκ : 2*log 2 < κ)
    (hm : FlatSchedule b m) (hb : Monotone b) (hb₁ : Tendsto b atTop atTop) (hv : ∀ k, 0 < v k) (he : ∀ᶠ k : ℕ in atTop, v k = √k*b k)
    (hu : Tendsto u atTop atTop) {A : ℝ} (hA : 0 < A) (hu₁ : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (k:ℝ) ≤ 2*log n → b k ≤ A*u n)
    (hΓ : ∀ n, (Γ n).map (lawCode code) =
      nodeLawPrior (spikeTree (flatWeight κ hκ₀.le (m n) (balancedDepth n)) (dirichletLaw a)))
    (hS : ∀ n, IsPosterior (Γ n) (sampleIID X n) (S n)) (hp : p ∈ Ioo (0:ℝ) 1) :
    CredibleConclusion μ code S v u α₀ α H c C ε j₀ p := by
  have hL := deepEnough_balancedDepth.eventually_le_log
  refine credible_set ha hc hg hμ hα₀ hα₁ hc₀ hC hε hκ
      (decayingWeights_flatWeight hκ₀ deepEnough_balancedDepth hm.small) ?_ hm.deep
    (fun n k hk => flatWeight_zero hk.le) (hm.gapEnvelope_envelope hb hb₁ hv he _) ?_
      deepEnough_balancedDepth tendsto_two_pow_balancedDepth_mul_log hu
        (exists_product_envelope he hu hA hu₁) hΓ hS hp
  · filter_upwards
      [hL,hm.small.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
        tendsto_log_sample_atTop.eventually_gt_atTop 0] with n h₁ h₂ h₃ k hk
    have h₄ : m n < balancedDepth n := by exact_mod_cast ((div_lt_iff₀ h₃).mp h₂).trans_le h₁
    refine Subtype.ext ?_
    simp only [flatWeight]
    rw [ite_eq_left (hk.trans_lt h₄),ite_eq_left hk]
    rfl
  · exact tendsto_natCast_atTop_iff.mp
      (tendsto_atTop_mono' _ hL (tendsto_log_sample_atTop.const_mul_atTop (by norm_num)))

/-- The first choice: the envelope √l log l, the flat depth log n/log log n, and any sequence u with log log n ≤ u_n. -/
theorem credibleConclusion_set_log {a : Bool → ℝ≥0} (ha : ∀ i, 0 < a i) (hc : Measurable code)
    (hg : mX = MeasurableSpace.pi.comap code) (hμ : μ.map code = uniformPaths Bool)
    (hα₀ : 0 < α₀) (hα₁ : α₀ ≤ α) (hc₀ : 0 < c) (hC : c ≤ C) (hε : 0 < ε) (hκ₀ : 0 < κ) (hκ : 2*log 2 < κ)
    (hv : ∀ k, 0 < v k) (he : ∀ᶠ k : ℕ in atTop, v k = √k*log k) (hu : ∀ᶠ n : ℕ in atTop, log (log n) ≤ u n)
    (hΓ : ∀ n, (Γ n).map (lawCode code) =
      nodeLawPrior
        (spikeTree (flatWeight κ hκ₀.le ⌊log n/log (log n)⌋₊ (balancedDepth n)) (dirichletLaw a)))
    (hS : ∀ n, IsPosterior (Γ n) (sampleIID X n) (S n)) (hp : p ∈ Ioo (0:ℝ) 1) :
    CredibleConclusion μ code S v u α₀ α H c C ε j₀ p := by
  have hl : Tendsto (fun n : ℕ => log (log n)) atTop atTop :=
      tendsto_log_atTop.comp tendsto_log_sample_atTop
  have hm : Monotone fun k : ℕ => log k := fun i j h => by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simpa using log_natCast_nonneg j
    · exact log_le_log (by exact_mod_cast hi) (by exact_mod_cast h)
  refine credibleConclusion_flat_set ha hc hg hμ hα₀ hα₁ hc₀ hC hε hκ₀ hκ flat_schedule_log hm
      tendsto_log_sample_atTop hv he
    (tendsto_atTop_mono' _ hu hl) (A := 2) two_pos ?_ hΓ hS hp
  filter_upwards [hu,hl.eventually_ge_atTop 1,tendsto_log_sample_atTop.eventually_ge_atTop 1] with n
      h₁ h₂ h₃ k hk
  rcases Nat.eq_zero_or_pos k with rfl | hk₀
  · rw [Nat.cast_zero,log_zero]
    linarith
  · have h₄ := log_le_log (by exact_mod_cast hk₀) hk
    rw [log_mul two_ne_zero (by linarith)] at h₄
    linarith [log_two_lt_d9]

/-- The second choice: the envelope √l u_l for a nondecreasing divergent sequence u, with a flat depth that fits u. -/
theorem credibleConclusion_set_slow {a : Bool → ℝ≥0} (ha : ∀ i, 0 < a i) (hc : Measurable code)
    (hg : mX = MeasurableSpace.pi.comap code) (hμ : μ.map code = uniformPaths Bool)
    (hα₀ : 0 < α₀) (hα₁ : α₀ ≤ α) (hc₀ : 0 < c) (hC : c ≤ C) (hε : 0 < ε) (hκ₀ : 0 < κ) (hκ : 2*log 2 < κ)
    (hu : Monotone u) (hu₁ : Tendsto u atTop atTop) (hm : FlatSchedule u m)
    (hv : ∀ k, 0 < v k) (he : ∀ᶠ k : ℕ in atTop, v k = √k*u k)
    (hΓ : ∀ n, (Γ n).map (lawCode code) =
      nodeLawPrior (spikeTree (flatWeight κ hκ₀.le (m n) (balancedDepth n)) (dirichletLaw a)))
    (hS : ∀ n, IsPosterior (Γ n) (sampleIID X n) (S n)) (hp : p ∈ Ioo (0:ℝ) 1) :
    CredibleConclusion μ code S v u α₀ α H c C ε j₀ p := by
  refine credibleConclusion_flat_set ha hc hg hμ hα₀ hα₁ hc₀ hC hε hκ₀ hκ hm hu hu₁ hv he hu₁
      one_pos ?_ hΓ hS hp
  filter_upwards
      [tendsto_log_sample_ratio_zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
        eventually_ge_atTop 1] with n h₁ h₂ k hk
  have hn : (0:ℝ) < n := by exact_mod_cast h₂
  rw [one_mul]
  refine hu (Nat.cast_le (α := ℝ).mp (hk.trans ?_))
  linarith [(div_lt_iff₀ hn).mp h₁]

end Code

section Interval

open scoped unitInterval

/-- The flat priors and their posteriors exist on the unit interval. -/
theorem exists_flat_posterior {a : Bool → ℝ≥0} (ha : ∀ i, 0 < a i) {κ : ℝ} (hκ₀ : 0 < κ) (m : ℕ → ℕ) :
    ∃ G : ℕ → ProbabilityMeasure (ProbabilityMeasure I),
      (∀ n, (G n : Measure _).map (lawCode dyadicCode) =
        nodeLawPrior (spikeTree (flatWeight κ hκ₀.le (m n) (balancedDepth n)) (dirichletLaw a))) ∧
      ∃ Q : ∀ n : ℕ, Kernel (Fin n → I) (ProbabilityMeasure I), ∃ _ : ∀ n, IsMarkovKernel (Q n),
        ∀ n, IsPosterior (G n : Measure _) (sampleIID I n) (Q n) := by
  have hc := measurableEmbedding_dyadicCode
  have hi (n : ℕ) :=
      interiorSplits_spikeTree (flatWeight κ hκ₀.le (m n) (balancedDepth n)) (dirichlet_interior ha)
  have hd (n : ℕ) :
      FiniteDepth (spikeTree (flatWeight κ hκ₀.le (m n) (balancedDepth n)) (dirichletLaw a))
        (balancedDepth n) :=
    finiteDepth_spikeTree (fun _ => flatWeight_zero) _
  choose G hG using fun n => exists_node_prior_eq (μ := (volume : Measure I)) (hi n) (hd n) hc
      map_dyadicCode_eq_uniformPaths
  choose Q hQ hQ₁ using fun n => exists_node_posterior (Γ := (G n : Measure _)) (hi n) (hd n) hc.measurable hc.comap_eq.symm
    map_dyadicCode_eq_uniformPaths (hG n) n
  exact ⟨G,hG,Q,hQ,hQ₁⟩

/-- Theorem 4 of the source on the unit interval, with the first choice. The priors and posteriors are chosen before the class. -/
theorem credibleSet_coverage_logDepth {a : Bool → ℝ≥0} (ha : ∀ i, 0 < a i) {κ : ℝ} (hκ₀ : 0 < κ) (hκ : 2*log 2 < κ) :
    ∃ G : ℕ → ProbabilityMeasure (ProbabilityMeasure I),
      (∀ n, (G n : Measure _).map (lawCode dyadicCode) =
        nodeLawPrior
          (spikeTree (flatWeight κ hκ₀.le ⌊log n/log (log n)⌋₊ (balancedDepth n)) (dirichletLaw a)))
            ∧
      ∃ Q : ∀ n : ℕ, Kernel (Fin n → I) (ProbabilityMeasure I), ∃ _ : ∀ n, IsMarkovKernel (Q n),
        (∀ n, IsPosterior (G n : Measure _) (sampleIID I n) (Q n)) ∧
        ∀ (v u : ℕ → ℝ) (α₀ α H c C ε p : ℝ) (j₀ : ℕ), 0 < α₀ → α₀ ≤ α → 0 < c → c ≤ C → 0 < ε → p ∈ Ioo (0:ℝ) 1 →
          (∀ k, 0 < v k) → (∀ᶠ k : ℕ in atTop, v k = √k*log k) → (∀ᶠ n : ℕ in atTop, log (log n) ≤ u n) →
          CredibleConclusion (volume : Measure I) dyadicCode Q v u α₀ α H c C ε j₀ p := by
  have hc := measurableEmbedding_dyadicCode
  obtain ⟨G,hG,Q,hQ,hQ₁⟩ := exists_flat_posterior ha hκ₀ fun n => ⌊log n/log (log n)⌋₊
  exact ⟨G,hG,Q,hQ,hQ₁,fun v u α₀ α H c C ε p j₀ hα₀ hα₁ hc₀ hC hε hp hv he hu =>
    credibleConclusion_set_log ha hc.measurable hc.comap_eq.symm map_dyadicCode_eq_uniformPaths hα₀
      hα₁ hc₀ hC hε hκ₀ hκ hv he hu hG hQ₁ hp⟩

/-- Theorem 4 of the source on the unit interval, with the second choice. The flat depth is chosen together with the priors, before the class of densities. -/
theorem credibleSet_coverage_slowDepth {a : Bool → ℝ≥0} (ha : ∀ i, 0 < a i) {κ : ℝ} (hκ₀ : 0 < κ) (hκ : 2*log 2 < κ)
    (hu : Monotone u) (hu₁ : Tendsto u atTop atTop) :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧ Tendsto (fun n : ℕ => (m n:ℝ)/log n) atTop (𝓝 0) ∧
      ∃ G : ℕ → ProbabilityMeasure (ProbabilityMeasure I),
        (∀ n, (G n : Measure _).map (lawCode dyadicCode) =
          nodeLawPrior (spikeTree (flatWeight κ hκ₀.le (m n) (balancedDepth n)) (dirichletLaw a))) ∧
        ∃ Q : ∀ n : ℕ, Kernel (Fin n → I) (ProbabilityMeasure I), ∃ _ : ∀ n, IsMarkovKernel (Q n),
          (∀ n, IsPosterior (G n : Measure _) (sampleIID I n) (Q n)) ∧
          ∀ (v : ℕ → ℝ) (α₀ α H c C ε p : ℝ) (j₀ : ℕ), 0 < α₀ → α₀ ≤ α → 0 < c → c ≤ C → 0 < ε → p ∈ Ioo (0:ℝ) 1 →
            (∀ k, 0 < v k) → (∀ᶠ k : ℕ in atTop, v k = √k*u k) →
            CredibleConclusion (volume : Measure I) dyadicCode Q v u α₀ α H c C ε j₀ p := by
  have hc := measurableEmbedding_dyadicCode
  obtain ⟨m,hm⟩ := exists_flat_schedule hu hu₁
  obtain ⟨G,hG,Q,hQ,hQ₁⟩ := exists_flat_posterior ha hκ₀ m
  exact ⟨m,hm.deep,hm.small,G,hG,Q,hQ,hQ₁,fun v α₀ α H c C ε p j₀ hα₀ hα₁ hc₀ hC hε hp hv he =>
    credibleConclusion_set_slow ha hc.measurable hc.comap_eq.symm map_dyadicCode_eq_uniformPaths hα₀
      hα₁ hc₀ hC hε hκ₀ hκ hu hu₁ hm hv he hG hQ₁ hp⟩

end Interval

end NonparametricBayes
