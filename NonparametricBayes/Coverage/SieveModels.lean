/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SieveHonesty
public import NonparametricBayes.Coverage.SieveSearchTests
public import NonparametricBayes.Coverage.SieveBand

/-! # From within-model conditions to the global row conditions
Rousseau and Szabó, arXiv:1609.05067v4, (6), (7), and (9), PDF pp. 6–7, and Assumptions A1–A3, pp. 8–9, for one row and one truth. The leakage and small-mass exponents are one free constant. The covers in the entropy condition have half the radius of the local tests, and their centers can lie anywhere. The radius of a label is a multiple of the oracle rate for small labels, and a multiple of the square root of its penalty for large labels. A small label outside the good set has bias beyond its radius, and a large label has small prior mass within it.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Y} {ρ : ℕ → Measure X} {w : ℕ → Y → X → ℝ≥0∞} {S : ℕ → Set X} {I : Finset ℕ}
    {b : ℕ → ℝ} {d : X → X → ℝ} {x : X} {c c₃ c₄ c₅ c₆ J₀ J₁ M₀ D n v e T M : ℝ} {K : ℕ}

/-- The within-model conditions, with `v` the unit penalty and `e` the oracle rate. The function
`b` can be any lower bound for the squared bias on the sieve. For the rate of the paper it is the
squared bias. The first crossing ranges over all positive labels. -/
structure ModelRow (c c₃ c₄ c₅ c₆ J₀ J₁ M₀ D n v e : ℝ) (K : ℕ) (P : Measure Y)
    (ρ : ℕ → Measure X) (w : ℕ → Y → X → ℝ≥0∞) (S : ℕ → Set X) (I : Finset ℕ) (b : ℕ → ℝ)
    (d : X → X → ℝ) (x : X) : Prop where
  size_pos : 0 < n
  penalty_pos : 0 < v
  rate_pos : 0 < e
  rate : e^2 = b K+K*v
  cross : crossing b v K
  labels_pos : ∀ i ∈ I, 0 < i
  oracle_mem : K ∈ I
  distance_nonneg : ∀ z, 0 ≤ d z x
  bias_nonneg : ∀ i, 0 ≤ b i
  bias : ∀ i, ∀ z ∈ S i, b i ≤ (d z x)^2
  oracle : ∃ V, MeasurableSet V ∧ ENNReal.ofReal (exp (-(c₄*(n*e^2)))) ≤ ρ K V ∧
    ∀ z ∈ V, LogWeightBudget P (fun y => w K y z) (c₃*(n*e^2)) (ENNReal.ofReal (c₅*(n*e^2)))
  leakage : ∀ i ∈ I, ρ i (S i)ᶜ ≤ ENNReal.ofReal (exp (-(D*(n*e^2))))
  local_test : ∀ i ∈ I, ∀ y ∈ S i, Testable P (fun z => P.withDensity fun o => w i o z)
    {z | z ∈ S i ∧ d y z ≤ c₆*d y x} (ENNReal.ofReal (exp (-(c*n*(d y x)^2))))
    (ENNReal.ofReal (exp (-(c*n*(d y x)^2))))
  entropy : ∀ i ∈ I, ∀ u, J₀*e ≤ u → J₁*√(i*v) ≤ u → ∃ F : Finset X,
    StrictNet {z | z ∈ S i ∧ u < d z x ∧ d z x ≤ 2*u} d (c₆*u/2) F ∧
    (F.card:ℝ) ≤ exp (c*n*u^2/2)
  small : ∀ i ∈ I, M₀*K ≤ i →
    ρ i {z | z ∈ S i ∧ d z x ≤ J₁*√(i*v)} ≤ ENNReal.ofReal (exp (-(D*(n*e^2))))

/-- The cutoff constants. Each can be chosen in turn from the ones before it. -/
structure Cutoffs (c J₀ J₁ D M₀ T M : ℝ) : Prop where
  radius_pos : 0 < T
  small_entropy : J₀ ≤ T
  small_penalty : J₁^2*M₀ ≤ T^2
  small_test : 2*D ≤ c*T^2
  large_entropy : 2*J₀^2 ≤ J₁^2*M₀
  large_test : 4*D ≤ c*(J₁^2*M₀)
  band_nonneg : 0 ≤ M
  band : M₀+T^2 < M^2

theorem exists_cutoffs (hc : 0 < c) (hJ : 0 < J₁) (B : ℝ) :
    ∃ M₀ T M, B ≤ M₀ ∧ 1 ≤ M₀ ∧ Cutoffs c J₀ J₁ D M₀ T M := by
  let M₀ := max (max B 1) (max (2*J₀^2/J₁^2) (4*D/(c*J₁^2)))
  have h₁ : 1 ≤ M₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hp : 0 < M₀ := one_pos.trans_le h₁
  have h₂ : 2*J₀^2/J₁^2 ≤ M₀ := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : 4*D/(c*J₁^2) ≤ M₀ := (le_max_right _ _).trans (le_max_right _ _)
  rw [div_le_iff₀ (by positivity)] at h₂ h₃
  let T := max (max 0 J₀) (max (J₁*√M₀) √(2*D/c))
  have h₄ : J₁*√M₀ ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have ht : 0 < T := (by positivity : 0 < J₁*√M₀).trans_le h₄
  have h₅ : 2*D/c ≤ T^2 := (sqrt_le_left ht.le).mp ((le_max_right _ _).trans (le_max_right _ _))
  rw [div_le_iff₀ hc] at h₅
  refine ⟨M₀,T,M₀+T^2+1,(le_max_left _ _).trans (le_max_left _ _),h₁,ht,
    (le_max_right _ _).trans (le_max_left _ _),?_,by linarith,by linarith,by linarith,
    by positivity,?_⟩
  · have := pow_le_pow_left₀ (by positivity) h₄ 2
    rwa [mul_pow,sq_sqrt hp.le] at this
  nlinarith [sq_nonneg T]

/-- The radius beyond which the tests separate model `i`. -/
def modelRadius (J₁ M₀ T v e : ℝ) (K i : ℕ) :=
  if (i:ℝ) < M₀*K then T*e else J₁*√(i*v)

def goodLabels (I : Finset ℕ) (b : ℕ → ℝ) (v M : ℝ) (K : ℕ) := I.filter (near b v M K)

theorem ModelRow.rate_bounds (h : ModelRow c c₃ c₄ c₅ c₆ J₀ J₁ M₀ D n v e K P ρ w S I b d x) :
    K*v ≤ e^2 ∧ e^2 ≤ 2*(K*v) := by
  have hb := h.cross.2.1
  have hs := h.rate
  exact ⟨by linarith [h.bias_nonneg K],by linarith⟩

theorem ModelRow.radius (h : ModelRow c c₃ c₄ c₅ c₆ J₀ J₁ M₀ D n v e K P ρ w S I b d x)
    (hk : Cutoffs c J₀ J₁ D M₀ T M) (hc : 0 < c) (hJ : 0 < J₁) {i : ℕ} (hi : i ∈ I) :
    0 < modelRadius J₁ M₀ T v e K i ∧ J₀*e ≤ modelRadius J₁ M₀ T v e K i ∧
      J₁*√(i*v) ≤ modelRadius J₁ M₀ T v e K i ∧
      2*D*e^2 ≤ c*(modelRadius J₁ M₀ T v e K i)^2 := by
  have he := h.rate_pos
  have hT := hk.radius_pos
  have hv := h.penalty_pos
  obtain ⟨hl,hu⟩ := h.rate_bounds
  have hp : 0 < (i:ℝ) := Nat.cast_pos.mpr (h.labels_pos i hi)
  have hK : 0 < (K:ℝ) := Nat.cast_pos.mpr h.cross.1
  unfold modelRadius
  split_ifs with hs
  · refine ⟨by positivity,mul_le_mul_of_nonneg_right hk.small_entropy he.le,?_,?_⟩
    · refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow,mul_pow,sq_sqrt (by positivity)]
      have hM : 0 < M₀ := pos_of_mul_pos_left (hp.trans hs) hK.le
      calc J₁^2*(i*v) ≤ J₁^2*(M₀*e^2) := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            calc (i:ℝ)*v ≤ M₀*K*v := mul_le_mul_of_nonneg_right hs.le hv.le
              _ = M₀*(K*v) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left hl hM.le
        _ = J₁^2*M₀*e^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hk.small_penalty (sq_nonneg _)
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hk.small_test (sq_nonneg _)
  have hs := le_of_not_gt hs
  have hq : (J₁*√(i*v))^2 = J₁^2*(i*v) := by rw [mul_pow,sq_sqrt (by positivity)]
  have hh : J₁^2*M₀*(K*v) ≤ J₁^2*(i*v) := by
    calc _ = J₁^2*(M₀*K*v) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs hv.le) (sq_nonneg _)
  have hA : 0 ≤ J₁^2*M₀ := (by positivity : 0 ≤ 2*J₀^2).trans hk.large_entropy
  have hB : J₁^2*M₀*e^2 ≤ 2*(J₁*√(i*v))^2 := by
    rw [hq]
    linarith [mul_le_mul_of_nonneg_left hu hA]
  have hE : (J₀*e)^2 ≤ (J₁*√(i*v))^2 := by
    rw [mul_pow]
    linarith [mul_le_mul_of_nonneg_right hk.large_entropy (sq_nonneg e)]
  refine ⟨by positivity,(le_abs_self _).trans (abs_le_of_sq_le_sq hE (by positivity)),le_rfl,?_⟩
  linarith [mul_le_mul_of_nonneg_right hk.large_test (sq_nonneg e),mul_le_mul_of_nonneg_left hB hc.le]

/-- One test for one model, beyond its radius. -/
theorem ModelRow.testable_withDensity
    (h : ModelRow c c₃ c₄ c₅ c₆ J₀ J₁ M₀ D n v e K P ρ w S I b d x)
    (hB : BaseRow P w S d) (hc : 0 < c) (hc₆ : 0 < c₆) {i : ℕ} (hi : i ∈ I) {t : ℝ} (ht : 0 < t)
    (h₀ : J₀*e ≤ t) (h₁ : J₁*√(i*v) ≤ t) :
    Testable P (fun z => P.withDensity fun o => w i o z) {z | z ∈ S i ∧ t < d z x}
      (ENNReal.ofReal (exp (-(c*n*t^2/2)))*(1-ENNReal.ofReal (exp (-(c*n*t^2/2))))⁻¹)
      (ENNReal.ofReal (exp (-(c*n*t^2/2)))) := by
  have hn := h.size_pos
  have hp (k : ℕ) : ENNReal.ofReal (exp (-(c*n*t^2/2)))^((k+1)^2) =
      ENNReal.ofReal (exp (-(c*n*(((k:ℝ)+1)*t)^2/2))) := by
    rw [← ENNReal.ofReal_pow (exp_pos _).le,← exp_natCast_mul]
    congr 2
    push_cast
    ring
  have hh (k : ℕ) : t ≤ ((k:ℝ)+1)*t :=
    le_mul_of_one_le_left ht.le (le_add_of_nonneg_left k.cast_nonneg)
  have hs (k : ℕ) : shell (S i) (fun z => d z x) t k ⊆
      {z | z ∈ S i ∧ ((k:ℝ)+1)*t < d z x ∧ d z x ≤ 2*(((k:ℝ)+1)*t)} := by
    refine fun z hz => ⟨hz.1,hz.2.1,hz.2.2.trans ?_⟩
    have : 0 ≤ (k:ℝ)*t := by positivity
    linarith
  have hF (k : ℕ) : ∃ F : Finset X, (↑F : Set X) ⊆ shell (S i) (fun z => d z x) t k ∧
      StrictNet (shell (S i) (fun z => d z x) t k) d (c₆*(((k:ℝ)+1)*t)) F ∧
      (F.card:ℝ) ≤ exp (c*n*(((k:ℝ)+1)*t)^2/2) := by
    obtain ⟨C,hC,hm⟩ := h.entropy i hi _ (h₀.trans (hh k)) (h₁.trans (hh k))
    obtain ⟨F,hF,hN,hl⟩ := hC.exists_recenter (hs k) fun y _ z _ z' _ => by
      rw [hB.symm y z]
      exact hB.triangle _ _ _
    rw [add_halves] at hN
    exact ⟨F,hF,hN,(Nat.cast_le.mpr hl).trans hm⟩
  choose F hF hN hm using hF
  refine testable_setOf_and_mem ht (fun k => c₆*(((k:ℝ)+1)*t))
    (ENNReal.ofReal_le_one.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))) F hF hN
    (fun k => ?_) fun k y hy => ?_
  · rw [hp,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_one.mpr ((mul_le_mul_of_nonneg_right (hm k) (exp_pos _).le).trans_eq ?_)
    rw [← exp_add,add_neg_cancel,exp_zero]
  obtain ⟨φ,hφ,ho,hu,hv⟩ := h.local_test i hi y hy.1
  have hq : ENNReal.ofReal (exp (-(c*n*(d y x)^2))) ≤
      (ENNReal.ofReal (exp (-(c*n*t^2/2)))^((k+1)^2))^2 := by
    rw [hp,← ENNReal.ofReal_pow (exp_pos _).le,← exp_natCast_mul]
    refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hy.2.1.le 2)
      (by positivity : 0 ≤ c*n)
    push_cast
    linarith
  exact ⟨φ,hφ,ho,hu.trans hq,fun z hz => (hv z ⟨hz.1.1,hz.2.le.trans
    (mul_le_mul_of_nonneg_left hy.2.1.le hc₆.le)⟩).trans hq⟩

/-- The within-model conditions give the global row, with one test for all labels. -/
theorem ModelRow.exists_global (h : ModelRow c c₃ c₄ c₅ c₆ J₀ J₁ M₀ D n v e K P ρ w S I b d x)
    (hB : BaseRow P w S d) (hk : Cutoffs c J₀ J₁ D M₀ T M) (hc : 0 < c) (hc₆ : 0 < c₆)
    (hJ : 0 < J₁) (hD : log 2 ≤ D*(n*e^2)) :
    ∃ φ : Y → ℝ≥0∞,
      GlobalRow c₃ c₄ c₅ D (n*e^2) P ρ w S I (goodLabels I b v M K) K d x φ
        (I.card*ENNReal.ofReal (2*exp (-(D*(n*e^2))))) (modelRadius J₁ M₀ T v e K) ∧
      GoodRow D (n*e^2) (max T (2*J₁*M)) e P w S (goodLabels I b v M K) d x φ
        (modelRadius J₁ M₀ T v e K) := by
  have hn := h.size_pos
  have he := h.rate_pos
  have hT := hk.radius_pos
  have hv := h.penalty_pos
  obtain ⟨hl,hu⟩ := h.rate_bounds
  let g := ENNReal.ofReal (exp (-(D*(n*e^2))))
  have hg : g ≤ 1/2 := by
    unfold g
    rw [show (1/2:ℝ≥0∞) = ENNReal.ofReal (1/2) by
      rw [ENNReal.ofReal_div_of_pos zero_lt_two];simp]
    refine ENNReal.ofReal_le_ofReal ((exp_le_exp.mpr (neg_le_neg hD)).trans_eq ?_)
    rw [exp_neg,exp_log zero_lt_two,one_div]
  have hh (i : ℕ) (hi : i ∈ I) : Testable P (fun z => P.withDensity fun o => w i o z)
      {z | z ∈ S i ∧ modelRadius J₁ M₀ T v e K i < d z x} (2*g) g := by
    obtain ⟨ht,h₀,h₁,h₂⟩ := h.radius hk hc hJ hi
    obtain ⟨φ,hφ,ho,hu,hm⟩ := h.testable_withDensity hB hc hc₆ hi ht h₀ h₁
    have hq : ENNReal.ofReal (exp (-(c*n*(modelRadius J₁ M₀ T v e K i)^2/2))) ≤ g := by
      refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
      linarith [mul_le_mul_of_nonneg_left h₂ hn.le]
    refine ⟨φ,hφ,ho,hu.trans ?_,fun z hz => (hm z hz).trans hq⟩
    rw [mul_comm 2 g]
    refine mul_le_mul' hq ?_
    rw [ENNReal.inv_le_iff_inv_le]
    refine le_trans ?_ (tsub_le_tsub_left (hq.trans hg) 1)
    rw [one_div,ENNReal.one_sub_inv_two]
  have hh' (i : ℕ) (hi : i ∈ I) : Testable P
      (fun z : ℕ × X => P.withDensity fun o => w z.1 o z.2)
      {z | z.1 = i ∧ z.2 ∈ S i ∧ modelRadius J₁ M₀ T v e K i < d z.2 x} (2*g) g := by
    obtain ⟨φ,hφ,ho,hu,hm⟩ := hh i hi
    refine ⟨φ,hφ,ho,hu,?_⟩
    rintro ⟨_,z⟩ ⟨rfl,hz⟩
    exact hm z hz
  obtain ⟨φ,hφ,_,hs,hm⟩ := exists_search_test I
    (fun i => {z : ℕ × X | z.1 = i ∧ z.2 ∈ S i ∧ modelRadius J₁ M₀ T v e K i < d z.2 x})
    (fun _ => 2*g) (fun _ => g) hh'
  have hw (i : ℕ) (hi : i ∈ I) (z : X) (hz : z ∈ S i) (hd : modelRadius J₁ M₀ T v e K i < d z x) :
      (∫⁻ y, (1-φ y)*w i y z ∂P) ≤ g := by
    refine le_of_eq_of_le ?_ (hm i hi (i,z) ⟨rfl,hz,hd⟩)
    refine Eq.trans ?_ (lintegral_withDensity_eq_lintegral_mul P
      (show Measurable fun y => w i y z from (hB.weight_measurable i).comp measurable_prodMk_right)
      (show Measurable fun y => 1-φ y from measurable_const.sub hφ)).symm
    exact lintegral_congr fun y => mul_comm _ _
  refine ⟨φ,⟨by positivity,h.oracle_mem,Finset.filter_subset _ _,h.oracle,hφ,?_,
    fun i hi _ => hw i hi,h.leakage,fun i hi hb => ?_⟩,
    ⟨fun i hi => hw i (Finset.mem_filter.mp hi).1,fun i hi => ?_⟩⟩
  · refine hs.trans_eq ?_
    rw [Finset.sum_const,nsmul_eq_mul,ENNReal.ofReal_mul zero_le_two]
    simp [g]
  · unfold modelRadius
    split_ifs with ht
    · refine le_of_eq_of_le ?_ bot_le
      refine (congrArg _ (eq_empty_of_forall_notMem fun z hz => ?_)).trans measure_empty
      have hf : ¬ near b v M K i := fun hf => hb (Finset.mem_filter.mpr ⟨hi,hf⟩)
      have hp := h.labels_pos i hi
      have hr := not_le.mp fun hx => hf ⟨hp,hx⟩
      rw [← h.rate] at hr
      have hK : 0 < (K:ℝ) := Nat.cast_pos.mpr h.cross.1
      have hM : 0 < M₀ := pos_of_mul_pos_left ((Nat.cast_pos.mpr hp).trans ht) hK.le
      have hx : (i:ℝ)*v ≤ M₀*e^2 := calc
        (i:ℝ)*v ≤ M₀*K*v := mul_le_mul_of_nonneg_right ht.le hv.le
        _ = M₀*(K*v) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hl hM.le
      have hy := (h.bias i z hz.1).trans (pow_le_pow_left₀ (h.distance_nonneg z) hz.2 2)
      rw [mul_pow] at hy
      linarith [mul_le_mul_of_nonneg_right hk.band.le (sq_nonneg e)]
    exact h.small i hi (le_of_not_gt ht)
  unfold modelRadius
  split_ifs with ht
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) he.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) he.le)
  have hM := hk.band_nonneg
  have hr := (Finset.mem_filter.mp hi).2.2
  rw [← h.rate] at hr
  have hx : √(i*v) ≤ M*e := sqrt_le_iff.mpr ⟨by positivity,by
    rw [mul_pow];linarith [h.bias_nonneg i]⟩
  have := mul_le_mul_of_nonneg_left hx hJ.le
  have : 0 ≤ J₁*(M*e) := by positivity
  linarith

/-- Under the polished tail condition the good labels form a band around the oracle. -/
theorem ModelRow.label_band_le (h : ModelRow c c₃ c₄ c₅ c₆ J₀ J₁ M₀ D n v e K P ρ w S I b d x)
    {R k₀ J m : ℕ} {τ : ℝ} (hg : geometric b R k₀ K τ) (hR : 1 < R) (ht : τ ∈ Ioo (0:ℝ) 1)
    (hk : 0 < k₀) (hJ : k₀ ≤ J) (h₀ : ∀ j, 0 < j → j < k₀ → ∃ i ∈ Icc k₀ J, b i ≤ b j)
    (hm : 2*R*M^2*τ^m < 1) :
    (∀ i ∈ goodLabels I b v M K, ((R^m*J : ℕ):ℝ)⁻¹*K ≤ i) ∧
      ((goodLabels I b v M K).card:ℝ) ≤ 2*M^2*K := by
  have hq (i : ℕ) (hi : i ∈ goodLabels I b v M K) := (Finset.mem_filter.mp hi).2
  refine ⟨fun i hi => ?_,?_⟩
  · have hl := le_near h.cross hg h.penalty_pos hR ht hk hJ h₀ hm (hq i hi)
    have hp : 0 < R^m*J := by
      have := hk.trans_le hJ
      positivity
    rw [inv_mul_le_iff₀ (Nat.cast_pos.mpr hp)]
    exact_mod_cast hl
  have hs : goodLabels I b v M K ⊆ Finset.Icc 1 ⌊2*M^2*K⌋₊ := fun i hi =>
    Finset.mem_Icc.mpr ⟨(hq i hi).1,Nat.le_floor
      (near_le h.cross h.penalty_pos (h.bias_nonneg i) (hq i hi))⟩
  have hc := Finset.card_le_card hs
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))

end NonparametricBayes.SieveCoverage
