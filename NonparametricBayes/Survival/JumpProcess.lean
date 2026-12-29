/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.Survival.MonotoneUniform
import EmpiricalProcess.Donsker.BracketingArraysPartitionExamples
import EmpiricalProcess.CubeRoot.Bootstrap

/-! # Limits of processes with independent jumps at fixed times
Used for GV (2017), Theorem 13.23, p. 417. Row n has independent jumps at fixed times. The jumps have values in [0,1] and are multiplied by a constant. If the second moments and the variances up to every time converge to continuous functions, and the sum of the fourth moments converges to zero, then the centered process converges weakly to a tight Gaussian process with independent increments. The proof uses the bracketing central limit theorem for arrays, van der Vaart and Wellner (2023), Theorem 2.11.9.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction
noncomputable section
namespace NonparametricBayes.JumpProcess
open EmpiricalProcess.CubeRoot

/-- The restriction of a value to the unit interval. -/
def clip (y : ℝ) : ℝ := max 0 (min y 1)

theorem clip_nonneg (y : ℝ) : 0 ≤ clip y := le_max_left _ _
theorem clip_le_one (y : ℝ) : clip y ≤ 1 := max_le zero_le_one (min_le_right _ _)
theorem clip_eq {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : clip y =
    y := by rw [clip,min_eq_left hy.2,max_eq_right hy.1]
theorem measurable_clip : Measurable clip := measurable_const.max (measurable_id.min measurable_const)

variable {m : ℕ → ℕ} (P : ∀ n, Fin (m n) → Measure ℝ) [∀ n i, IsProbabilityMeasure (P n i)] (x : ∀ n, Fin (m n) → ℝ) (c : ℕ → ℝ) {a b : ℝ}

/-- A scaled jump as a function of the time. -/
def jump (n : ℕ) (i : Fin (m n)) (y : ℝ) (t : ℝ) : ℝ := if x n i ≤ t then c n*clip y else 0

/-- The centered sum of the scaled jumps up to a time. -/
def path (n : ℕ) (y : Fin (m n) → ℝ) (t : ℝ) : ℝ := ∑ i, (jump x c n i (y i) t-∫ z, jump x c n i z t ∂P n i)

theorem measurable_jump (n : ℕ) (i : Fin (m n)) (t : ℝ) : Measurable fun y => jump x c n i y t := by
  unfold jump
  split_ifs
  · exact measurable_clip.const_mul _
  · exact measurable_const

variable {x c}

theorem abs_jump_le (hc : ∀ n, 0 ≤ c n) {n : ℕ} {i : Fin (m n)} {y t : ℝ} (ht : t ≤ b) : |jump x c n i y t| ≤ jump x c n i y b := by
  unfold jump
  by_cases h : x n i ≤ t
  · rw [ite_eq_left h,ite_eq_left (h.trans ht),abs_of_nonneg (mul_nonneg (hc n) (clip_nonneg y))]
  · rw [ite_eq_right h,abs_zero]
    split_ifs
    · exact mul_nonneg (hc n) (clip_nonneg y)
    · exact le_rfl

theorem jump_le (hc : ∀ n, 0 ≤ c n) (n : ℕ) (i : Fin (m n)) (y t : ℝ) : |jump x c n i y t| ≤ c n := by
  unfold jump
  split_ifs
  · rw [abs_of_nonneg (mul_nonneg (hc n) (clip_nonneg y))]
    exact mul_le_of_le_one_right (hc n) (clip_le_one y)
  · rw [abs_zero]
    exact hc n

theorem jump_mono (hc : ∀ n, 0 ≤ c n) (n : ℕ) (i : Fin (m n)) (y : ℝ) : Monotone (jump x c n i y) := by
  intro s t hst
  unfold jump
  by_cases h : x n i ≤ s
  · rw [ite_eq_left h,ite_eq_left (h.trans hst)]
  · rw [ite_eq_right h]
    split_ifs
    · exact mul_nonneg (hc n) (clip_nonneg y)
    · exact le_rfl

variable (x c)

/-- The sum of the scaled second moments up to a time. -/
def energy (n : ℕ) (t : ℝ) : ℝ := ∑ i, if x n i ≤ t then (c n)^2*∫ y, clip y^2 ∂P n i else 0

/-- The sum of the scaled variances up to a time. -/
def spread (n : ℕ) (t : ℝ) : ℝ := ∑ i, if x n i ≤ t then (c n)^2*∫ y, (clip y-∫ z, clip z ∂P n i)^2 ∂P n i else 0

/-- The sum of the scaled fourth moments up to a time. -/
def fourth (n : ℕ) (t : ℝ) : ℝ := ∑ i, if x n i ≤ t then (c n)^4*∫ y, clip y^4 ∂P n i else 0

theorem integrable_clip (Q : Measure ℝ) [IsProbabilityMeasure Q] (k : ℕ) : Integrable (fun y => clip y^k) Q :=
  Integrable.of_bound (measurable_clip.pow_const k).aestronglyMeasurable 1 (ae_of_all _ fun y => by
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (clip_nonneg y) k)]
    exact pow_le_one₀ (clip_nonneg y) (clip_le_one y))

omit [∀ n i, IsProbabilityMeasure (P n i)] in
theorem energy_mono (n : ℕ) : Monotone (energy P x c n) := fun s t hst => Finset.sum_le_sum fun i _ => by
  have h₀ : 0 ≤ (c n)^2*∫ y, clip y^2 ∂P n i := mul_nonneg (sq_nonneg _) (integral_nonneg fun y => sq_nonneg _)
  by_cases h : x n i ≤ s
  · rw [ite_eq_left h,ite_eq_left (h.trans hst)]
  · rw [ite_eq_right h]
    split_ifs
    · exact h₀
    · exact le_rfl

theorem increment_eq (n : ℕ) {s t : ℝ} (hst : s ≤ t) : ∑ i, ∫⁻ y,
    ENNReal.ofReal ((jump x c n i y s-jump x c n i y t)^2) ∂P n i =
      ENNReal.ofReal (energy P x c n t-energy P x c n s) := by
  have h₁ (i : Fin (m n)) : ∫⁻ y, ENNReal.ofReal ((jump x c n i y s-jump x c n i y t)^2) ∂P n i = ENNReal.ofReal ((if x n i ≤ t then (c n)^2*∫ y, clip y^2 ∂P n i else 0)-if x n i ≤ s then (c n)^2*∫ y, clip y^2 ∂P n i else 0) := by
    unfold jump
    by_cases h : x n i ≤ s
    · simp only [ite_eq_left h,ite_eq_left (h.trans hst),sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,ENNReal.ofReal_zero,lintegral_zero]
    · by_cases h' : x n i ≤ t
      · simp only [ite_eq_right h,ite_eq_left h',zero_sub,sub_zero,even_two,Even.neg_pow,mul_pow]
        rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_clip (P n i) 2).const_mul _) (ae_of_all _ fun y => mul_nonneg (sq_nonneg _) (sq_nonneg _)),integral_const_mul]
      · simp only [ite_eq_right h,ite_eq_right h',sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,ENNReal.ofReal_zero,lintegral_zero]
  simp only [h₁]
  rw [← ENNReal.ofReal_sum_of_nonneg,Finset.sum_sub_distrib]
  · rfl
  intro i _
  have h₀ : 0 ≤ (c n)^2*∫ y, clip y^2 ∂P n i := mul_nonneg (sq_nonneg _) (integral_nonneg fun y => sq_nonneg _)
  by_cases h : x n i ≤ s
  · rw [ite_eq_left h,ite_eq_left (h.trans hst),sub_self]
  · rw [ite_eq_right h,sub_zero]
    split_ifs
    · exact h₀
    · exact le_rfl

omit [∀ n i, IsProbabilityMeasure (P n i)] in
theorem sum_eq_spread (n : ℕ) (s t : ℝ) : ∑ i, ∫ y,
    (jump x c n i y s-∫ z, jump x c n i z s ∂P n i)*(jump x c n i y t-∫ z, jump x c n i z t ∂P n i)
      ∂P n i = spread P x c n (min s t) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold jump
  by_cases h : x n i ≤ s
  · by_cases h' : x n i ≤ t
    · simp only [ite_eq_left h,ite_eq_left h',ite_eq_left (le_min h h'),integral_const_mul]
      rw [← integral_const_mul ((c n)^2)]
      exact integral_congr_ae (ae_of_all _ fun y => by ring)
    · have h₁ : ¬x n i ≤ min s t := fun h₂ => h' (h₂.trans (min_le_right _ _))
      simp only [ite_eq_right h',ite_eq_right h₁,integral_zero,sub_self,mul_zero]
  · have h₁ : ¬x n i ≤ min s t := fun h₂ => h (h₂.trans (min_le_left _ _))
    simp only [ite_eq_right h,ite_eq_right h₁,integral_zero,sub_self,zero_mul]

theorem bddAbove_range_norm_path (hc : ∀ n, 0 ≤ c n) (n : ℕ) (y : Fin (m n) → ℝ) :
    BddAbove (range fun t : Icc a b => ‖path P x c n y t‖) := by
  refine ⟨∑ _i : Fin (m n), (c n+c n),?_⟩
  rintro _ ⟨t,rfl⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sub_le _ _).trans (add_le_add (jump_le hc n i _ _) ?_))
  have h := norm_integral_le_of_norm_le_const (μ := P n i) (f := fun z => jump x c n i z t) (ae_of_all _ fun z => jump_le hc n i z t)
  rwa [probReal_univ,mul_one] at h

/-- The centered process on a bounded interval. -/
def process (a b : ℝ) (n : ℕ) (y : Fin (m n) → ℝ) : LInf (Icc a b) := toLInf fun t : Icc a b => path P x c n y t

theorem process_apply (hc : ∀ n, 0 ≤ c n) (n : ℕ) (y : Fin (m n) → ℝ) (t : Icc a b) :
    process P x c a b n y t = path P x c n y t :=
      toLInf_apply (bddAbove_range_norm_path P x c hc n y) t

/-- The entropy condition of the bracketing central limit theorem. -/
theorem tendsto_l2BracketingIntegral_arrayMeasure (hab : a ≤ b) (hc : ∀ n, 0 ≤ c n) {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ᶠ n in atTop, energy P x c n b ≤ M) {δ : ℕ → ℝ≥0}
      (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => l2BracketingIntegral (arrayMeasure (P n)) (δ n) (arrayClass fun i y (t : Icc a b) => jump x c n i y t)) atTop (𝓝 0) := by
  have h₀ : ∫⁻ η in Ioc (0 : ℝ) 1, entropyIntegrand (((⌊2*M/η^2⌋₊+1 : ℕ) : ℕ∞)) ≠ ⊤ :=
    lintegral_entropyIntegrand_ne_top_of_le_inv_sq (G := fun η => ((⌊2*M/η^2⌋₊+1 : ℕ) : ℕ∞)) (by positivity : 0 ≤ 2*M) fun η _ _ => le_rfl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_setLIntegral_Ioc_of_tendsto_nnreal h₀ hδ) (Eventually.of_forall fun _ => zero_le) (h.mono fun n hn => ?_)
  refine setLIntegral_mono' measurableSet_Ioc fun η hη => entropyIntegrand_mono ?_
  have m₁ (t : ℝ) : Measurable fun p : Fin (m n) × ℝ => jump x c n p.1 p.2 t := measurable_from_prod_countable_right fun i => measurable_jump x c n i t
  have m₂ (t : ℝ) : MemLp (fun p : Fin (m n) × ℝ => jump x c n p.1 p.2 t) 2 (arrayMeasure (P n)) := MemLp.of_bound (m₁ t).aestronglyMeasurable (c n) (ae_of_all _ fun p => jump_le hc n p.1 p.2 t)
  have h₁ := l2BracketingNumber_monotoneOn_le (P := arrayMeasure (P n)) (Z := fun p : Fin (m n) × ℝ => jump x c n p.1 p.2) hab m₁ (fun p => (jump_mono hc n p.1 p.2).monotoneOn _) (m₂ a) (m₂ b) hη.1
  refine h₁.trans ?_
  have m₃ : Measurable fun p : Fin (m n) × ℝ => (jump x c n p.1 p.2 b-jump x c n p.1 p.2 a)^2 := ((m₁ b).sub (m₁ a)).pow_const 2
  have h₂ : ∫ p, (jump x c n p.1 p.2 b-jump x c n p.1 p.2 a)^2 ∂arrayMeasure (P n) ≤ M := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p => sq_nonneg _) m₃.aestronglyMeasurable,lintegral_arrayMeasure _ m₃.ennreal_ofReal]
    have h₃ := increment_eq P x c n hab
    have h₄ (i : Fin (m n)) : ∫⁻ y, ENNReal.ofReal ((jump x c n i y b-jump x c n i y a)^2) ∂P n i = ∫⁻ y, ENNReal.ofReal ((jump x c n i y a-jump x c n i y b)^2) ∂P n i := lintegral_congr fun y => by congr 1; ring
    simp only [h₄]
    rw [h₃,ENNReal.toReal_ofReal (sub_nonneg.mpr (energy_mono P x c n hab))]
    have h₅ : 0 ≤ energy P x c n a := Finset.sum_nonneg fun i _ => by
      split_ifs
      · exact mul_nonneg (sq_nonneg _) (integral_nonneg fun y => sq_nonneg _)
      · exact le_rfl
    linarith
  exact_mod_cast Nat.add_le_add_right (Nat.floor_mono (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ two_pos.le) (sq_nonneg η))) 1

/-- The Lindeberg condition follows from the fourth moments. -/
theorem tendsto_lindeberg (hc : ∀ n, 0 ≤ c n) (h : Tendsto (fun n => fourth P x c n b) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => ∑ i, ∫ y, {z : ℝ | η < z}.indicator (fun z => z^2) (jump x c n i y b) ∂P n i) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun n => (η^2)⁻¹*fourth P x c n b) atTop (𝓝 0) := by simpa only [mul_zero] using h.const_mul (η^2)⁻¹
  refine squeeze_zero (fun n => Finset.sum_nonneg fun i _ => integral_nonneg fun y => indicator_nonneg (fun z _ => sq_nonneg z) _) (fun n => ?_) h₁
  rw [fourth,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h₂ : (η^2)⁻¹*(if x n i ≤ b then (c n)^4*∫ y, clip y^4 ∂P n i else 0) = ∫ y, (η^2)⁻¹*(jump x c n i y b)^4 ∂P n i := by
    rw [integral_const_mul]
    unfold jump
    split_ifs
    · simp only [mul_pow,integral_const_mul]
    · simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,integral_zero]
  rw [h₂]
  have h₃ : Integrable (fun y => (η^2)⁻¹*(jump x c n i y b)^4) (P n i) := (Integrable.of_bound ((measurable_jump x c n i b).pow_const 4).aestronglyMeasurable ((c n)^4) (ae_of_all _ fun y => by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (jump_le hc n i y b) 4)).const_mul _
  refine integral_mono_of_nonneg (ae_of_all _ fun y => indicator_nonneg (fun z _ => sq_nonneg z) _) h₃ (ae_of_all _ fun y => ?_)
  change {z : ℝ | η < z}.indicator (fun z => z^2) (jump x c n i y b) ≤ (η^2)⁻¹*(jump x c n i y b)^4
  by_cases hz : η < jump x c n i y b
  · rw [indicator_of_mem (show jump x c n i y b ∈ {z : ℝ | η < z} from hz),inv_mul_eq_div,le_div_iff₀ (by positivity)]
    have h₄ : η^2 ≤ (jump x c n i y b)^2 := pow_le_pow_left₀ hη.le hz.le 2
    nlinarith [sq_nonneg (jump x c n i y b)]
  · rw [indicator_of_notMem (show jump x c n i y b ∉ {z : ℝ | η < z} from hz)]
    positivity

/-- The central limit theorem for independent jumps at fixed times. -/
theorem exists_jump (hab : a ≤ b) (hc : ∀ n, 0 ≤ c n) {W U : ℝ → ℝ} (hW : ContinuousOn W (Icc a b))
    (h₂ : ∀ t ∈ Icc a b, Tendsto (fun n => energy P x c n t) atTop (𝓝 (W t)))
    (hU : ∀ t ∈ Icc a b, Tendsto (fun n => spread P x c n t) atTop (𝓝 (U t))) (h₄ : Tendsto (fun n => fourth P x c n b) atTop (𝓝 0)) :
    ∃ ν : Measure (LInf (Icc a b)), IsProbabilityMeasure ν ∧ (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Icc a b)), IsCompact K ∧ ENNReal.ofReal (1-ε) ≤ ν K) ∧
      (∀ k (s : Fin k → Icc a b), ν.map (coordVec s) = multivariateGaussian 0 (Matrix.of fun j l => U (min (s j : ℝ) (s l)))) ∧
      WeakConv (fun n => Measure.pi (P n)) (process P x c a b) atTop ν ∧
      ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s-z t| ≤ ε := by
  have : Nonempty (Icc a b) := ⟨⟨a,le_rfl,hab⟩⟩
  have hu {ε : ℝ} (hε : 0 < ε) :=
      MonotoneUniform.eventually_polya_le hab (fun n => (energy_mono P x c n).monotoneOn _) hW h₂ hε
  have hM : ∀ᶠ n in atTop, energy P x c n b ≤ max (W b+1) 0 := ((h₂ b ⟨hab,le_rfl⟩).eventually (gt_mem_nhds (lt_add_one (W b)))).mono fun n hn => hn.le.trans (le_max_left _ _)
  have hL : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) → Tendsto (fun n => ⨆ (s : Icc a b) (t : Icc a b) (_ : dist s t < δ n), ∑ i, ∫⁻ y, ENNReal.ofReal ((jump x c n i y s-jump x c n i y t)^2) ∂P n i) atTop (𝓝 0) := by
    intro δ _ _ hδ
    refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
    obtain ⟨r,hr,hr'⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ε := by
      obtain ⟨r,hr₀,hr₁⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
      exact ⟨r,by exact_mod_cast hr₀,by rw [ENNReal.ofReal_coe_nnreal]; exact hr₁.le⟩
    obtain ⟨d,hd,hd'⟩ := Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hW) (r/3) (by positivity)
    have hδ' : ∀ᶠ n in atTop, (δ n : ℝ) < d := by
      have : Tendsto (fun n => (δ n : ℝ)) atTop (𝓝 ((0 : ℝ≥0) : ℝ)) := NNReal.tendsto_coe.mpr hδ
      exact this.eventually (gt_mem_nhds hd)
    filter_upwards [hu (show 0 < r/3 by positivity),hδ'] with n hn hn'
    refine iSup_le fun s => iSup_le fun t => iSup_le fun hst => ?_
    have key (s t : Icc a b) (hst : dist s t < δ n) (hle : (s : ℝ) ≤ t) : ∑ i, ∫⁻ y, ENNReal.ofReal ((jump x c n i y s-jump x c n i y t)^2) ∂P n i ≤ ε := by
      rw [increment_eq P x c n hle]
      refine (ENNReal.ofReal_le_ofReal ?_).trans hr'
      have e₁ := abs_le.mp (hn s s.2)
      have e₂ := abs_le.mp (hn t t.2)
      have e₃ := hd' s s.2 t t.2 (lt_trans hst hn')
      rw [Real.dist_eq] at e₃
      have e₃ := abs_lt.mp e₃
      linarith [e₁.1,e₁.2,e₂.1,e₂.2,e₃.1,e₃.2]
    rcases le_total (s : ℝ) t with hle | hle
    · exact key s t hst hle
    · refine le_trans (le_of_eq ?_) (key t s (by rwa [dist_comm]) hle)
      exact Finset.sum_congr rfl fun i _ => lintegral_congr fun y => by congr 1; ring
  have hC (s t : Icc a b) : Tendsto (fun n => ∑ i, ∫ y, (jump x c n i y s-∫ z, jump x c n i z s ∂P n i)*(jump x c n i y t-∫ z, jump x c n i z t ∂P n i) ∂P n i) atTop (𝓝 (U (min (s : ℝ) t))) := by
    simp only [sum_eq_spread]
    exact hU _ ⟨le_min s.2.1 t.2.1,(min_le_left _ _).trans s.2.2⟩
  obtain ⟨ν,hν,hK,hw,hg,hp⟩ := exists_weakConv_of_bracketing_of_lindeberg (P := P) (T := Icc a b) (𝒳 := fun _ => ℝ) (Z := fun n i y t => jump x c n i y t) (X := process P x c a b) isCompact_univ.totallyBounded
    (fun n i t => measurable_jump x c n i t) (fun n y t => process_apply P x c hc n y t) (fun n i y => jump x c n i y b) (fun n i => measurable_jump x c n i b)
    (fun n i => MemLp.of_bound (measurable_jump x c n i b).aestronglyMeasurable (c n)
      (ae_of_all _ fun y => jump_le hc n i y b)) (fun n i y t => abs_jump_le hc t.2.2)
        (fun η hη => tendsto_lindeberg P x c hc h₄ hη) hL
    (fun δ _ _ hδ => tendsto_l2BracketingIntegral_arrayMeasure P x c hab hc (le_max_right _ _) hM
      hδ) (K := fun s t => U (min (s : ℝ) t)) hC
  exact ⟨ν,hν,hK,fun k s => map_coordVec_eq (hg k s),hw,hp⟩

end NonparametricBayes.JumpProcess
end
