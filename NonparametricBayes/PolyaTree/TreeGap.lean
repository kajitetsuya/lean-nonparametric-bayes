/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.TreeTails
public import NonparametricBayes.PolyaTree.TreeCuts

/-! # Negligible deep levels of spike-and-slab trees
Castillo and Mismer, arXiv:1911.12106v2, Theorem 5 and proof of Theorem 3, pp. 21–24 of the PDF. The Haar coefficients of the posterior and of the sample are close to those of the truth beyond a fixed level, relative to an envelope. The envelope grows faster than the square root of the depth, and faster than √(log n) at all levels between the last one with weight one and the depth of the tree. The bounds are uniform over the class of truths.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal unitInterval Topology
namespace NonparametricBayes

/-- Envelopes for trees with weight one up to depth `m n` and total depth `L n`. -/
structure GapEnvelope (v : ℕ → ℝ) (m L : ℕ → ℕ) : Prop where
  pos : ∀ k, 0 < v k
  root : ∀ A : ℝ, ∀ᶠ k : ℕ in atTop, A*√k ≤ v k
  gap : ∀ A : ℝ, ∀ᶠ n : ℕ in atTop, ∀ k, m n < k → k ≤ L n → A*√(log n) ≤ v k

/-- Confidence levels that grow with the depth, with an additional term beyond depth `m`. -/
def gapLevel (X : ℝ) (n m k : ℕ) : ℝ := X+k+if k ≤ m then 0 else log n

theorem gapLevel_mono (X : ℝ) (n m : ℕ) : Monotone (gapLevel X n m) := by
  intro i j h
  have h₁ : (i:ℝ) ≤ j := Nat.cast_le.mpr h
  have h₂ := log_natCast_nonneg n
  simp only [gapLevel]
  split <;> split <;> linarith

theorem add_le_gapLevel (X : ℝ) (n m k : ℕ) : X+k ≤ gapLevel X n m k := by
  have h := log_natCast_nonneg n
  simp only [gapLevel]
  split <;> linarith

theorem gapLevel_le_add_log (X : ℝ) (n m k : ℕ) : gapLevel X n m k ≤ X+k+log n := by
  have h := log_natCast_nonneg n
  simp only [gapLevel]
  split <;> linarith

theorem level_sum_le (a : ℝ) (ha : 0 ≤ a) (J : ℕ) :
    ∑ k ∈ Finset.range J, 2^k*ENNReal.ofReal (a*exp (-(2*k))) ≤ ENNReal.ofReal (2*a) := by
  have h₁ (k : ℕ) : 2^k*ENNReal.ofReal (a*exp (-(2*k))) ≤ ENNReal.ofReal (a*(1/2)^k) := by
    rw [show (2:ℝ≥0∞)^k = ENNReal.ofReal (2^k) by rw [ENNReal.ofReal_pow two_pos.le,ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₂ : exp (-2) ≤ 1/4 := by
      have h₃ : exp (-2) ≤ exp (-(2*log 2)) := exp_le_exp.mpr (by linarith [log_two_lt_d9])
      refine h₃.trans_eq ?_
      rw [exp_neg,two_mul,exp_add,exp_log two_pos]
      norm_num
    have h₄ : exp (-(2*(k:ℝ))) = exp (-2)^k := by rw [← exp_natCast_mul]; ring_nf
    rw [h₄]
    calc _ = a*(2*exp (-2))^k := by rw [mul_pow]; ring
      _ ≤ _ := by gcongr; linarith
  refine (Finset.sum_le_sum fun k _ => h₁ k).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Finset.mul_sum,mul_comm 2]
  refine mul_le_mul_of_nonneg_left ?_ ha
  have h := (summable_geometric_two).sum_le_tsum (Finset.range J) fun k _ => by positivity
  rwa [tsum_geometric_two] at h

/-- Levels up to a depth `J` have small variance when 2^J log n/n tends to zero. -/
theorem gap_variance {J : ℕ → ℕ} (hJ : Tendsto (fun n : ℕ => (2:ℝ)^J n*(log n/n)) atTop (𝓝 0)) (X : ℝ)
    (m : ℕ → ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ k ≤ J n, 2^k*gapLevel X n (m n) k/n ≤ η ∧ (k:ℝ) ≤ 2*log n := by
  have hlog : Tendsto (fun n : ℕ => log n) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h₁ := hJ.const_mul 4
  rw [mul_zero] at h₁
  filter_upwards [h₁.eventually (gt_mem_nhds (lt_min hη one_pos)),hlog.eventually_ge_atTop (max X 1),
    eventually_ge_atTop 1] with n h₂ h₃ h₄ k hk
  have hn₀ : (0:ℝ) < n := by exact_mod_cast h₄
  have hl : 1 ≤ log n := (le_max_right _ _).trans h₃
  have h₅ : (2:ℝ)^k ≤ 2^J n := pow_le_pow_right₀ one_le_two hk
  have h₆ : (2:ℝ)^J n ≤ n := by
    have h := h₂.trans_le (min_le_right _ _)
    have h' : (2:ℝ)^J n*(1/n) ≤ 2^J n*(log n/n) := by gcongr
    have h'' : (2:ℝ)^J n/n < 1 := by
      have : (0:ℝ) ≤ 2^J n*(log n/n) := by positivity
      rw [div_eq_mul_one_div]
      linarith
    exact ((div_lt_one hn₀).mp h'').le
  have h₇ : (k:ℝ) ≤ 2*log n := by
    have h := log_le_log (by positivity) (h₅.trans h₆)
    rw [log_pow] at h
    have h' : (k:ℝ)*(1/2) ≤ k*log 2 := mul_le_mul_of_nonneg_left (by linarith [log_two_gt_d9]) (Nat.cast_nonneg k)
    linarith
  refine ⟨?_,h₇⟩
  have h₈ : gapLevel X n (m n) k ≤ 4*log n := by
    linarith [gapLevel_le_add_log X n (m n) k,(le_max_left X 1).trans h₃]
  calc _ ≤ 2^k*(4*log n)/n := by gcongr
    _ ≤ 2^J n*(4*log n)/n := by gcongr
    _ = 4*(2^J n*(log n/n)) := by ring
    _ ≤ _ := (h₂.trans_le (min_le_left _ _)).le

/-- An error of order `√(gapLevel)` is small relative to the envelope at all deep levels. -/
theorem GapEnvelope.exists_eventually_sqrt_gapLevel_le {v : ℕ → ℝ} {m L : ℕ → ℕ}
    (hv : GapEnvelope v m L) {X M ε : ℝ} (hX : 0 ≤ X) (hM : 0 ≤ M)
    (hε : 0 < ε) : ∃ N : ℕ, ∀ᶠ n : ℕ in atTop, ∀ k, N ≤ k → k ≤ L n → (k:ℝ) ≤ 2*log n →
      M*√(gapLevel X n (m n) k) ≤ ε*v k := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hv.root (M*√(X+1)/ε))
  refine ⟨max N 1,?_⟩
  have hlog : Tendsto (fun n : ℕ => log n) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hv.gap (M*√(X+3)/ε),hlog.eventually_ge_atTop 1] with n h₁ h₂ k hk hk₁ hk₂
  have h₃ {T s : ℝ} (hT : T/ε*s ≤ v k) : T*s ≤ ε*v k := by
    have h := mul_le_mul_of_nonneg_left hT hε.le
    calc _ = ε*(T/ε*s) := by field_simp
      _ ≤ _ := h
  by_cases h : k ≤ m n
  · have hk₀ : (1:ℝ) ≤ k := by exact_mod_cast (le_max_right _ _).trans hk
    refine le_trans ?_ (h₃ (hN k ((le_max_left _ _).trans hk)))
    rw [mul_assoc,← sqrt_mul (by positivity)]
    refine mul_le_mul_of_nonneg_left (sqrt_le_sqrt ?_) hM
    simp only [gapLevel,ite_eq_left h]
    nlinarith
  · refine le_trans ?_ (h₃ (h₁ k (not_le.mp h) hk₁))
    rw [mul_assoc,← sqrt_mul (by positivity)]
    refine mul_le_mul_of_nonneg_left (sqrt_le_sqrt ?_) hM
    have := gapLevel_le_add_log X n (m n) k
    nlinarith

variable {α c C κ : ℝ} {w : ℕ → ℕ → I} {v : ℕ → ℝ} {m L : ℕ → ℕ}

/-- The empirical Haar coefficients are uniformly close to the true ones at deep levels. -/
theorem exists_eventually_empirical_gap_le (hC : 0 < C) (hv : GapEnvelope v m L)
    (hL : Tendsto (fun n : ℕ => (2:ℝ)^L n*(log n/n)) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ n : ℕ in atTop, ∀ (P : Measure (ℕ → Bool)) [IsProbabilityMeasure P], RegularPathTruth P α c C →
      sampleLaw P n {y | ¬∀ l : List Bool, N ≤ l.length → l.length ≤ L n →
        √n*|empiricalHaar y l-haarMass (binaryMass P) l| ≤ ε*v l.length} ≤ ENNReal.ofReal ε := by
  let H := 4/√C
  have hH : 0 < H := by positivity
  have hH₁ : C*H^2 = 16 := by
    simp only [H,div_pow,sq_sqrt hC.le]
    field_simp
    norm_num
  obtain ⟨X,hX₀,hX⟩ : ∃ X : ℝ, 1 ≤ X ∧ 8*exp (-(2*X)) ≤ ε := by
    have h := (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop two_pos)).const_mul 8
    rw [mul_zero] at h
    obtain ⟨X,hX₁,hX₂⟩ := ((h.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop 1)).exists
    exact ⟨X,hX₂,hX₁.le⟩
  obtain ⟨N,hN⟩ :=
      hv.exists_eventually_sqrt_gapLevel_le (X := X) (M := 2*C*H) (by linarith) (by positivity) hε
  refine ⟨N,?_⟩
  filter_upwards [hN,gap_variance hL X m (η := (1/H)^2) (by positivity),eventually_ge_atTop 1] with n h₁ h₂ h₃ P _ hP
  have hx (k : ℕ) : 0 < gapLevel X n (m n) k := by
    have := add_le_gapLevel X n (m n) k
    have : (0:ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have h₄ := hP.empirical_levels_le hC h₃ (L := L n) hx hH fun k hk => by
    have h := sqrt_le_sqrt (h₂ k hk).1
    rw [sqrt_sq (by positivity)] at h
    calc _ ≤ H*(1/H) := mul_le_mul_of_nonneg_left h hH.le
      _ = 1 := by field_simp
  refine (measure_mono fun y hy => ?_).trans (h₄.trans ?_)
  · intro h
    exact hy fun l hl hl' => (h l hl').trans (h₁ _ hl hl' (h₂ _ hl').2)
  · refine (Finset.sum_le_sum fun k _ => ?_).trans
      ((level_sum_le (4*exp (-(2*X))) (by positivity) (L n+1)).trans
      (ENNReal.ofReal_le_ofReal (by linarith)))
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
    rw [mul_assoc 4,← exp_add,hH₁]
    have := add_le_gapLevel X n (m n) k
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)

/-- The bounds for the splits at all levels above the cutoff have a small sum. -/
theorem split_sum_le {C H D κ₀ B X : ℝ} (hC : 0 < C) (hc : 0 < c) (hκ₀ : 0 < κ₀) (hB : 0 < B)
    (hX₀ : 1 ≤ X)
    (hH₁ : C*H^2 = 16) (hD₁ : c*D^2 = B+512) {n : ℕ} (h₃ : 1 ≤ n) (m J : ℕ) :
    ∑ k ∈ Finset.range J, 2^k*ENNReal.ofReal (splitTail c C H D κ₀ ((n:ℝ)^(-B)) (gapLevel X n m) n m k) ≤
      ENNReal.ofReal (2*(8*exp (-(2*X))+2/(κ₀*(c/(4*C)))*exp 1*(n:ℝ)⁻¹)) := by
  have hn₀ : (0:ℝ) < n := by exact_mod_cast h₃
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast h₃
  let x := gapLevel X n m
  have hx (k : ℕ) : 1 ≤ x k := by
    have := add_le_gapLevel X n m k
    have : (0:ℝ) ≤ k := Nat.cast_nonneg k
    simp only [x]
    linarith
  refine (Finset.sum_le_sum fun k _ => ?_).trans (level_sum_le _ (by positivity) _)
  refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have g₁ : X+k ≤ x k := add_le_gapLevel X n m k
  have g₂ : exp (-(C*H^2*x k/8)) ≤ exp (-(2*X))*exp (-(2*k)) := by
    rw [← exp_add,hH₁]
    exact exp_le_exp.mpr (by linarith)
  have g₃ : exp (-(c*D^2*x k/256)) ≤ exp (-(2*X))*exp (-(2*k)) := by
    rw [← exp_add,hD₁]
    refine exp_le_exp.mpr ?_
    have : 0 ≤ B*x k := mul_nonneg hB.le (one_pos.le.trans (hx k))
    nlinarith
  have g₄ : (if k ≤ m then 0 else 2*√(n:ℝ)/((n:ℝ)^(-B)*κ₀*(c/(4*C)))*exp (1-c*D^2*x k)) ≤
      2/(κ₀*(c/(4*C)))*exp 1*(n:ℝ)⁻¹*exp (-(2*k)) := by
    split
    · positivity
    · next hk' =>
      have g₅ : x k = X+k+log n := by simp only [x,gapLevel,ite_eq_right hk']
      have hl : 0 ≤ log n := log_natCast_nonneg n
      have g₆ : exp (1-c*D^2*x k) ≤ exp 1*((n:ℝ)^(-B)*((n:ℝ)⁻¹*(n:ℝ)⁻¹)*exp (-(2*k))) := by
        rw [rpow_def_of_pos hn₀,← exp_log (inv_pos.mpr hn₀),log_inv,← exp_add,← exp_add,← exp_add,← exp_add,hD₁,g₅]
        refine exp_le_exp.mpr ?_
        have : 0 ≤ B*(X+k) := by positivity
        nlinarith
      have g₇ : √(n:ℝ) ≤ n := sqrt_le_iff.mpr ⟨hn₀.le,by nlinarith⟩
      calc _ ≤ 2*(n:ℝ)/((n:ℝ)^(-B)*κ₀*(c/(4*C)))*(exp 1*((n:ℝ)^(-B)*((n:ℝ)⁻¹*(n:ℝ)⁻¹)*exp (-(2*k)))) := by gcongr
        _ = _ := by field_simp
  simp only [splitTail]
  linarith

/-- The Haar coefficients of the posterior are uniformly close to the true ones at deep levels. -/
theorem exists_eventually_posterior_gap_le (hα : 0 < α) (hc : 0 < c) (hC : 0 < C) {a : Bool → ℝ≥0}
    (ha : ∀ i, 0 < a i)
    {κ₀ : ℝ} (hκ₀ : 0 < κ₀) (ht : ThickSlab (dirichletLaw a) (c/(4*C)) κ₀) (hκ : 2*log 2 < κ) (hw : DecayingWeights w κ)
    (hm : ∀ᶠ n : ℕ in atTop, ∀ k ≤ m n, w n k = 1) (hv : GapEnvelope v m L) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ n : ℕ in atTop, ∀ (P : Measure (ℕ → Bool)) [IsProbabilityMeasure P], RegularPathTruth P α c C →
      (nodePosterior (spikeTree (w n) (dirichletLaw a)) n ∘ₘ sampleLaw P n)
        {u | ¬∀ l : List Bool, N ≤ l.length → l.length ≤ L n →
          √n*|haarMass (binaryMass (dirichletTree Bool u)) l-haarMass (binaryMass P) l| ≤ ε*v l.length} ≤
        ENNReal.ofReal ε := by
  obtain ⟨B,hB,hw₂⟩ := hw.lower
  obtain ⟨J,δ,hδ,β,hβ,e,he,hJ,hJ₁⟩ := exists_cuts hα hC hκ hw
  let H := 4/√C
  have hH : 0 < H := by positivity
  have hH₁ : C*H^2 = 16 := by
    simp only [H,div_pow,sq_sqrt hC.le]
    field_simp
    norm_num
  let D := √((B+512)/c)
  have hD : 0 < D := sqrt_pos.mpr (by positivity)
  have hD₁ : c*D^2 = B+512 := by
    simp only [D]
    rw [sq_sqrt (by positivity)]
    field_simp
  let K := 4*C*H/c+2*(a false+a true)/c+D
  have hK : 0 ≤ K := by positivity
  let T := haarConstant α C K
  have hT : 0 ≤ T := by
    simp only [T,haarConstant]
    positivity
  let E := 2/(κ₀*(c/(4*C)))*exp 1
  have hE : 0 < E := by positivity
  obtain ⟨X,hX₀,hX⟩ : ∃ X : ℝ, 1 ≤ X ∧ 16*exp (-(2*X)) ≤ ε/3 := by
    have h := (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop two_pos)).const_mul 16
    rw [mul_zero] at h
    obtain ⟨X,hX₁,hX₂⟩ := ((h.eventually (gt_mem_nhds (by positivity : 0 < ε/3))).and (eventually_ge_atTop 1)).exists
    exact ⟨X,hX₂,hX₁.le⟩
  obtain ⟨N₁,hN₁⟩ := hv.exists_eventually_sqrt_gapLevel_le (X := X) (M := T) (by linarith) hT hε
  obtain ⟨N₂,hN₂⟩ := eventually_atTop.mp (hv.root (2*C^2*√(1/δ)/ε))
  let η := min 1 (min (1/H) (min (1/3) (min (1/2) (c/(4*C))/(4*C*H/c))))
  have hη : 0 < η := by
    simp only [η,lt_min_iff]
    exact ⟨one_pos,by positivity,by norm_num,div_pos (lt_min (by norm_num) (by positivity)) (by positivity)⟩
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hE₁ : ∀ᶠ n : ℕ in atTop, 2*E*(n:ℝ)⁻¹ < ε/3 := by
    have h := (tendsto_inv_atTop_zero.comp hn).const_mul (2*E)
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds (by positivity))
  have he₁ : ∀ᶠ n in atTop, e n < ENNReal.ofReal (ε/3) := he.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity)))
  refine ⟨max N₁ N₂,?_⟩
  filter_upwards [hN₁,gap_variance hJ X m (η := η^2) (by positivity),eventually_ge_atTop 1,hJ₁,hw₂ β hβ,hE₁,he₁,hm]
    with n h₁ h₂ h₃ h₄ h₅ h₆ h₇ hm P _ hP
  obtain ⟨h₈,h₉,h₁₀,h₁₁⟩ := h₄
  have hn₀ : (0:ℝ) < n := by exact_mod_cast h₃
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast h₃
  let x := gapLevel X n (m n)
  have hx (k : ℕ) : 1 ≤ x k := by
    have := add_le_gapLevel X n (m n) k
    have : (0:ℝ) ≤ k := Nat.cast_nonneg k
    simp only [x]
    linarith
  have hs (k : ℕ) (hk : k < J n) : √(2^k*x k/n) ≤ η := by
    have h := sqrt_le_sqrt (h₂ k hk.le).1
    rwa [sqrt_sq hη.le] at h
  have η₁ : η ≤ 1 := min_le_left _ _
  have η₂ : η ≤ 1/H := (min_le_right _ _).trans (min_le_left _ _)
  have η₃ : η ≤ 1/3 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have η₄ : η ≤ min (1/2) (c/(4*C))/(4*C*H/c) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hω : (0:ℝ) < (n:ℝ)^(-B) := rpow_pos_of_pos hn₀ _
  have hω₁ (k : ℕ) (hk : k < J n) : (n:ℝ)^(-B) ≤ w n k :=
    h₅ k ((pow_le_pow_right₀ one_le_two hk.le).trans h₉)
  have key := hP.accurate_splits_le hc ha hκ₀ ht h₃ hm hω hω₁ hx hH hD
    (fun k hk => (h₂ k hk.le).1.trans (pow_le_one₀ hη.le η₁))
    (fun k hk => (mul_le_mul_of_nonneg_left ((hs k hk).trans η₂) hH.le).trans_eq (by field_simp))
    (fun k hk => by
      have h := (le_div_iff₀ (by positivity : 0 < 4*C*H/c)).mp ((hs k hk).trans η₄)
      rwa [mul_comm] at h)
  have hsum := split_sum_le hC hc hκ₀ hB hX₀ hH₁ hD₁ h₃ (m n) (J n)
  refine (measure_mono_ae ?_).trans (key.trans ((add_le_add hsum (h₁₁.trans h₇.le)).trans ?_))
  · filter_upwards
      [posterior_interior (interiorSplits_spikeTree (w n) (dirichlet_interior ha)) (sampleLaw P n)]
        with u hu hb h
    refine hb fun l hl hl' => ?_
    have g :=
        hP.accurate_haar_le hα hC.le hu hK h₃ (gapLevel_mono X n (m n)) (one_pos.le.trans (hx 0))
      (fun k hk => by linarith [hs k hk]) h₁₀ h l
    refine g.trans ?_
    split
    · next hk => exact h₁ _ ((le_max_left _ _).trans hl) hl' (h₂ _ hk.le).2
    · next hk =>
      have hk₁ : log n ≤ 1/δ*l.length := by
        have : δ*log n ≤ l.length := h₈.trans (Nat.cast_le.mpr (not_lt.mp hk))
        rw [one_div,← div_eq_inv_mul,le_div_iff₀ hδ]
        linarith
      have h' := mul_le_mul_of_nonneg_left (hN₂ l.length ((le_max_right _ _).trans hl)) hε.le
      refine le_trans ?_ h'
      calc _ ≤ 2*C^2*√(1/δ*l.length) := mul_le_mul_of_nonneg_left (sqrt_le_sqrt hk₁) (by positivity)
        _ = _ := by
          rw [sqrt_mul (by positivity)]
          field_simp
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

end NonparametricBayes
