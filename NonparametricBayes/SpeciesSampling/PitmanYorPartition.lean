/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.SpeciesSampling.PitmanYorWeights
public import NonparametricBayes.SpeciesSampling.SizeBiased

/-! # The partition probabilities of the Pitman–Yor process
GV (2017), Definition 14.31 and Theorem 14.33, pp. 464–467. The random measure with the stick-breaking weights has the partition probabilities on p. 465, with the factors (14.20), in both parameter ranges, and its weights are in size-biased order. These are the two properties by which Definition 14.31 describes the Pitman–Yor distribution. The definition takes for granted that the partition probabilities determine the law of weights in size-biased order. This uniqueness is not proved here. For a negative discount, the case of one species is included, although Definition 14.31 starts with two.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace NonparametricBayes.SpeciesSampling
open scoped RandomPartition

/-- The ascending factorial of a real number. -/
def rising (x : ℝ) (n : ℕ) : ℝ := ∏ i ∈ Finset.range n, (x+i)

theorem rising_nonneg {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 ≤ rising x n := Finset.prod_nonneg fun i _ => by positivity

theorem gamma_add_eq_rising {x : ℝ} (hx : 0 < x) (n : ℕ) : Real.Gamma (x+n) =
    rising x n*Real.Gamma x := by
  induction n with
  | zero => simp [rising]
  | succ n ih =>
    have h : x+((n+1 : ℕ) : ℝ) = x+n+1 := by push_cast; ring
    have h' : rising x (n+1) = rising x n*(x+n) := Finset.prod_range_succ _ _
    rw [h,Real.Gamma_add_one (by positivity),ih,h']
    ring

/-- The number of observations with labels from `k` on. -/
def remainingCount {n : ℕ} (c : Fin n → ℕ) (k : ℕ) : ℕ := ∑ j ∈ Finset.Ico k (height c), labelCount c j

theorem remainingCount_zero {n : ℕ} (c : Fin n → ℕ) : remainingCount c 0 = n := by
  unfold remainingCount labelCount
  rw [← Finset.range_eq_Ico]
  have h := Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ) (t := Finset.range (height c)) fun i _ => Finset.mem_coe.mpr (Finset.mem_range.mpr (lt_height c i))
  rw [← h,Finset.card_univ,Fintype.card_fin]

theorem remainingCount_eq_labelCount {n : ℕ} (c : Fin n → ℕ) {k : ℕ} (hk : k < height c) :
    remainingCount c k = labelCount c k+remainingCount c (k+1) :=
  Finset.sum_eq_sum_Ico_succ_bot hk _

/-- The partition probability on p. 465, with the factor (14.20), for the block sizes `labelCount c`, where the labels `c` number the blocks in order of appearance. -/
def pitmanYorProbability (σ M : ℝ) {n : ℕ} (c : Fin n → ℕ) : ℝ :=
  (∏ i ∈ Finset.range (height c-1), (M+((i : ℝ)+1)*σ))/rising (M+1) (n-1)*∏ k ∈ Finset.range (height c), rising (1-σ) (labelCount c k-1)

/-- The constant of the break `l` after the change of measure by the labels. -/
def breakRatio (σ M : ℝ) {n : ℕ} (c : Fin n → ℕ) (l : ℕ) : ℝ :=
  beta (1-σ+(labelCount c l-1 : ℕ)) (M+((l : ℝ)+1)*σ+laterCount c l)/beta (1-σ) (M+((l : ℝ)+1)*σ)

theorem breakRatio_pos {σ M : ℝ} (hσ : σ < 1) {n : ℕ} (c : Fin n → ℕ) {l : ℕ} (hb : 0 < M+((l : ℝ)+1)*σ) : 0 < breakRatio σ M c l := by
  have h := sub_pos.mpr hσ
  exact div_pos (beta_pos (by positivity) (by positivity)) (beta_pos h hb)

theorem breakRatio_eq {σ M : ℝ} (hσ : σ < 1) {n : ℕ} {c : Fin n → ℕ} (hc : IsPath c) {l : ℕ} (hl : l < height c) (hb : 0 < M+((l : ℝ)+1)*σ) :
    breakRatio σ M c l = rising (1-σ) (labelCount c l-1)*Real.Gamma (M+((l : ℝ)+1)*σ+remainingCount c (l+1))*Real.Gamma (M+l*σ+1)/
      (Real.Gamma (M+l*σ+remainingCount c l)*Real.Gamma (M+((l : ℝ)+1)*σ)) := by
  have h := sub_pos.mpr hσ
  have h₀ := labelCount_pos hc hl
  have h₁ : ((labelCount c l-1 : ℕ) : ℝ) = labelCount c l-1 := by push_cast [Nat.cast_sub (Nat.succ_le_of_lt h₀)]; ring
  have h₂ : 1-σ+((labelCount c l-1 : ℕ) : ℝ)+(M+((l : ℝ)+1)*σ+laterCount c l) = M+l*σ+remainingCount c l := by
    rw [remainingCount_eq_labelCount c hl,h₁]
    change _+(_+((remainingCount c (l+1) : ℕ) : ℝ)) = _
    push_cast
    ring
  have h₃ : 1-σ+(M+((l : ℝ)+1)*σ) = M+l*σ+1 := by ring
  have h₄ := (Real.Gamma_pos_of_pos h).ne'
  have h₅ := (Real.Gamma_pos_of_pos hb).ne'
  have h₆ : Real.Gamma (M+l*σ+remainingCount c l) ≠ 0 := by
    rw [← h₂]
    exact (Real.Gamma_pos_of_pos (by positivity)).ne'
  have h₇ : Real.Gamma (M+l*σ+1) ≠ 0 := by
    rw [← h₃]
    exact (Real.Gamma_pos_of_pos (by positivity)).ne'
  unfold breakRatio beta
  rw [h₂,h₃,gamma_add_eq_rising h]
  change rising _ _*_*Real.Gamma (_+((remainingCount c (l+1) : ℕ) : ℝ))/_/_ = _
  field_simp

/-- The product of the constants of the first breaks telescopes. -/
theorem prod_breakRatio {σ M : ℝ} (hσ : σ < 1) {n : ℕ} {c : Fin n → ℕ} (hc : IsPath c) {k : ℕ} (hk : k < height c) (hb : ∀ l ≤ k, 0 < M+((l : ℝ)+1)*σ) :
    ∏ l ∈ Finset.range (k+1), breakRatio σ M c l = (∏ l ∈ Finset.range (k+1), rising (1-σ) (labelCount c l-1))*(∏ i ∈ Finset.range k, (M+((i : ℝ)+1)*σ))*
      (Real.Gamma (M+((k : ℝ)+1)*σ+remainingCount c (k+1))*Real.Gamma (M+1))/(Real.Gamma (M+n)*Real.Gamma (M+((k : ℝ)+1)*σ)) := by
  induction k with
  | zero =>
    have h := breakRatio_eq hσ hc hk (hb 0 le_rfl)
    rw [remainingCount_zero] at h
    simp only [Nat.zero_add,Finset.prod_range_one,Finset.range_zero,Finset.prod_empty,mul_one]
    rw [h]
    simp only [Nat.cast_zero,zero_mul,add_zero,Nat.zero_add]
    ring
  | succ k ih =>
    have h₁ := ih (Nat.lt_of_succ_lt hk) fun l hl => hb l (hl.trans (Nat.le_succ k))
    have hbk := hb k (Nat.le_succ k)
    have h₂ := breakRatio_eq hσ hc hk (hb (k+1) le_rfl)
    have h₃ : M+((k+1 : ℕ) : ℝ)*σ = M+((k : ℝ)+1)*σ := by push_cast; ring
    rw [h₃,Real.Gamma_add_one hbk.ne'] at h₂
    have h₄ := (Real.Gamma_pos_of_pos hbk).ne'
    have h₅ : Real.Gamma (M+((k : ℝ)+1)*σ+remainingCount c (k+1)) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have h₆ := (Real.Gamma_pos_of_pos (hb (k+1) le_rfl)).ne'
    rw [Finset.prod_range_succ,h₁,h₂,Finset.prod_range_succ (fun l => rising (1-σ) (labelCount c l-1)) (k+1),Finset.prod_range_succ (fun i : ℕ => M+((i : ℝ)+1)*σ) k]
    generalize Real.Gamma (M+((k : ℝ)+1)*σ+remainingCount c (k+1)) = A at h₅ ⊢
    generalize Real.Gamma (M+((k : ℝ)+1)*σ) = B at h₄ ⊢
    generalize Real.Gamma (M+(((k+1 : ℕ) : ℝ)+1)*σ) = C at h₆ ⊢
    field_simp

theorem height_eq_zero {n : ℕ} {c : Fin n → ℕ} (h : height c = 0) : n = 0 := by
  by_contra hn
  exact absurd (h ▸ lt_height c ⟨0,Nat.pos_of_ne_zero hn⟩) (Nat.not_lt_zero _)

theorem pos_of_height {n : ℕ} {c : Fin n → ℕ} (h : 0 < height c) : 0 < n := by
  by_contra hn
  obtain rfl : n = 0 := by omega
  exact absurd h (lt_irrefl 0)

section Infinite
variable (s : StickParameters)

theorem concentration_pos : 0 < s.concentration+1 := by linarith [s.lower,s.range.2]

theorem prod_breakRatio_infinite {n : ℕ} {c : Fin n → ℕ} (hc : IsPath c) :
    ∏ l ∈ Finset.range (height c), breakRatio s.discount s.concentration c l = pitmanYorProbability s.discount s.concentration c := by
  rcases Nat.eq_zero_or_pos (height c) with h | h
  · obtain rfl := height_eq_zero h
    simp [pitmanYorProbability,h,rising]
  · obtain ⟨k,hk⟩ : ∃ k, height c = k+1 := ⟨height c-1,by omega⟩
    have h₁ := prod_breakRatio s.range.2 hc (k := k) (by omega) fun l _ => s.second_pos l
    have hn := pos_of_height h
    have h₂ : remainingCount c (k+1) = 0 := by unfold remainingCount; rw [hk,Finset.Ico_self,Finset.sum_empty]
    have h₃ : s.concentration+(n : ℝ) = s.concentration+1+((n-1 : ℕ) : ℝ) := by push_cast [Nat.cast_sub (Nat.succ_le_of_lt hn)]; ring
    have h₄ := (Real.Gamma_pos_of_pos (s.second_pos k)).ne'
    have h₅ := (Real.Gamma_pos_of_pos (concentration_pos s)).ne'
    have h₆ : rising (s.concentration+1) (n-1) ≠ 0 := (Finset.prod_pos fun i _ => by have := concentration_pos s; positivity).ne'
    rw [h₂,h₃,gamma_add_eq_rising (concentration_pos s),Nat.cast_zero,add_zero] at h₁
    unfold pitmanYorProbability
    rw [hk,h₁,Nat.add_sub_cancel]
    generalize Real.Gamma (s.concentration+((k : ℝ)+1)*s.discount) = B at h₄ ⊢
    field_simp

/-- The laws of the breaks after the labels `c` are observed. -/
def updated_breaks {n : ℕ} (c : Fin n → ℕ) (l : ℕ) : Measure ℝ :=
  betaMeasure (1-s.discount+(labelCount c l-1 : ℕ)) (s.concentration+((l : ℝ)+1)*s.discount+laterCount c l)

instance isProbabilityMeasure_updated_breaks {n : ℕ} (c : Fin n → ℕ) (l : ℕ) :
    IsProbabilityMeasure (updated_breaks s c l) := by
  have h := sub_pos.mpr s.range.2
  have h' := s.second_pos l
  exact isProbabilityMeasureBeta (by positivity) (by positivity)

theorem lintegral_beta_breaks_eq {n : ℕ} (c : Fin n → ℕ) (l : ℕ) (g : ℝ → ℝ≥0∞) (hg : Measurable g)
    :
    ∫⁻ x, breakFactor c l x*g x ∂beta_breaks s l = ENNReal.ofReal (breakRatio s.discount s.concentration c l)*∫⁻ x, g x ∂updated_breaks s c l :=
  lintegral_betaMeasure_eq_ofReal_beta (sub_pos.mpr s.range.2) (s.second_pos l) _ _ hg

/-- The partition probabilities on p. 465 for a nonnegative discount. -/
theorem pitmanYor_pathProbability_eq {n : ℕ} {c : Fin n → ℕ} (hc : IsPath c) :
    pathProbability (pitmanYorWeights s) c = ENNReal.ofReal (pitmanYorProbability s.discount s.concentration c) := by
  have h :=
      pathProbability_eq_prod_range_height (beta_breaks_mem s) (ae_beta_breaks_total_eq_one s) hc
        fun l _ => lintegral_beta_breaks_eq s c l
  rw [← prod_breakRatio_infinite s hc,ENNReal.ofReal_prod_of_nonneg fun l _ => (breakRatio_pos s.range.2 c (s.second_pos l)).le]
  exact h

/-- Theorem 14.33(i). The stick-breaking weights are in size-biased order. -/
theorem pitmanYorWeights_isSizeBiased : IsSizeBiased (pitmanYorWeights s) :=
  (pitmanYorWeights_swapInvariant s).isSizeBiased (ae_tsum_eq_one s)

/-- Theorem 14.33(i). A sample from the Pitman–Yor process has the partition probabilities of Definition 14.31. -/
theorem pitmanYor_partition {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] (G : Measure S) [IsProbabilityMeasure G] [NullSingletonClass G] {n : ℕ} (r : Setoid (Fin n)) :
    ((finiteExperiment fun _ : Fin n => sampleOnce S) ∘ₘ s.law G) {x | Setoid.ker x = r} =
      ENNReal.ofReal (pitmanYorProbability s.discount s.concentration (blockLabels r)) := by
  rw [law_eq_speciesLaw,
      measure_bind_speciesLaw_eq_pathProbability (pitmanYorWeights_swapInvariant s)
        (ae_tsum_eq_one s) G r,pitmanYor_pathProbability_eq s (isPath_blockLabels r)]

end Infinite

section Finite
variable {σ : ℝ} (hσ : σ < 0) (m : ℕ)

/-- The law of the weights for a negative discount and `m+1` species. -/
def finiteWeights (σ : ℝ) (m : ℕ) : Measure (ℕ → ℝ≥0∞) := (Measure.infinitePi (finite_breaks σ m)).map stickMass

/-- The laws of the breaks after the labels `c` are observed, for `m+1` species. -/
def finite_updated (σ : ℝ) (m : ℕ) {n : ℕ} (c : Fin n → ℕ) (l : ℕ) : Measure ℝ :=
  if l < m then betaMeasure (1-σ+(labelCount c l-1 : ℕ)) (-((m : ℝ)+1)*σ+((l : ℝ)+1)*σ+laterCount c l) else Measure.dirac 1

include hσ in
theorem isProbabilityMeasure_finite_updated {n : ℕ} (c : Fin n → ℕ) (l : ℕ) :
    IsProbabilityMeasure (finite_updated σ m c l) := by
  unfold finite_updated
  split_ifs with h
  · have h₁ := finite_pitmanYor_shapes hσ m l
    have h₂ := h₁.1
    have h₃ := h₁.2.mpr h
    exact isProbabilityMeasureBeta (by positivity) (by positivity)
  · infer_instance

/-- The constant of the break `l` for `m+1` species. -/
def finiteRatio (σ : ℝ) (m : ℕ) {n : ℕ} (c : Fin n → ℕ) (l : ℕ) : ℝ :=
  if l < m then breakRatio σ (-((m : ℝ)+1)*σ) c l else if laterCount c l = 0 then 1 else 0

include hσ in
theorem finiteRatio_nonneg {n : ℕ} (c : Fin n → ℕ) (l : ℕ) : 0 ≤ finiteRatio σ m c l := by
  unfold finiteRatio
  split_ifs with h
  · exact (breakRatio_pos (hσ.trans one_pos) c ((finite_pitmanYor_shapes hσ m l).2.mpr h)).le
  · exact zero_le_one
  · exact le_rfl

include hσ in
theorem lintegral_finite_breaks_eq {n : ℕ} (c : Fin n → ℕ) (l : ℕ) (g : ℝ → ℝ≥0∞)
    (hg : Measurable g) :
    ∫⁻ x, breakFactor c l x*g x ∂finite_breaks σ m l = ENNReal.ofReal (finiteRatio σ m c l)*∫⁻ x, g x ∂finite_updated σ m c l := by
  have hm : Measurable fun x => breakFactor c l x*g x := (measurable_breakFactor c l).mul hg
  unfold finite_breaks finiteRatio finite_updated
  split_ifs with h h'
  · have h₁ := finite_pitmanYor_shapes hσ m l
    exact lintegral_betaMeasure_eq_ofReal_beta h₁.1 (h₁.2.mpr h) _ _ hg
  · rw [lintegral_dirac' _ hm,lintegral_dirac' _ hg]
    simp [breakFactor,h']
  · rw [lintegral_dirac' _ hm]
    simp [breakFactor,h']

include hσ in
theorem prod_finiteRatio {n : ℕ} {c : Fin n → ℕ} (hc : IsPath c) :
    ∏ l ∈ Finset.range (height c), finiteRatio σ m c l = pitmanYorProbability σ (-((m : ℝ)+1)*σ) c := by
  let M : ℝ := -((m : ℝ)+1)*σ
  have hs (l : ℕ) (hl : l < m) : 0 < M+((l : ℝ)+1)*σ := (finite_pitmanYor_shapes hσ m l).2.mpr hl
  have hσ₁ : σ < 1 := hσ.trans one_pos
  have hM : 0 < M := mul_pos_of_neg_of_neg (by linarith [Nat.cast_nonneg (α := ℝ) m]) hσ
  have hM₁ : 0 < M+1 := by linarith
  have hg₁ := (Real.Gamma_pos_of_pos hM₁).ne'
  have hrise : rising (M+1) (n-1) ≠ 0 := (Finset.prod_pos fun i _ => by positivity).ne'
  change _ = pitmanYorProbability σ M c
  rcases Nat.eq_zero_or_pos (height c) with h | h
  · obtain rfl := height_eq_zero h
    simp [pitmanYorProbability,h,rising]
  have hn := pos_of_height h
  have hnc : M+(n : ℝ) = M+1+((n-1 : ℕ) : ℝ) := by push_cast [Nat.cast_sub (Nat.succ_le_of_lt hn)]; ring
  have hratio (k : ℕ) (hk : k ≤ m) : ∏ l ∈ Finset.range k, finiteRatio σ m c l = ∏ l ∈ Finset.range k, breakRatio σ M c l :=
    Finset.prod_congr rfl fun l hl => ite_eq_left ((Finset.mem_range.mp hl).trans_le hk)
  rcases lt_trichotomy (height c) (m+1) with h₀ | h₀ | h₀
  · obtain ⟨k,hk⟩ : ∃ k, height c = k+1 := ⟨height c-1,by omega⟩
    have h₁ := prod_breakRatio hσ₁ hc (k := k) (by omega) fun l hl => hs l (by omega)
    have h₂ : remainingCount c (k+1) = 0 := by unfold remainingCount; rw [hk,Finset.Ico_self,Finset.sum_empty]
    have h₄ := (Real.Gamma_pos_of_pos (hs k (by omega))).ne'
    rw [h₂,hnc,gamma_add_eq_rising hM₁,Nat.cast_zero,add_zero] at h₁
    unfold pitmanYorProbability
    rw [hratio _ (by omega),hk,h₁,Nat.add_sub_cancel]
    generalize Real.Gamma (M+((k : ℝ)+1)*σ) = B at h₄ ⊢
    field_simp
  · have hlast : finiteRatio σ m c m = 1 := by
      have h₁ : laterCount c m = 0 := by unfold laterCount; rw [h₀,Finset.Ico_self,Finset.sum_empty]
      rw [finiteRatio,ite_eq_right (lt_irrefl m),ite_eq_left h₁]
    have hrem : remainingCount c m = labelCount c m := by
      rw [remainingCount_eq_labelCount c (by omega)]
      have h₁ : remainingCount c (m+1) = 0 := by unfold remainingCount; rw [h₀,Finset.Ico_self,Finset.sum_empty]
      rw [h₁,add_zero]
    have hpos := labelCount_pos hc (k := m) (by omega)
    have hcast : ((labelCount c m : ℕ) : ℝ) = 1+((labelCount c m-1 : ℕ) : ℝ) := by push_cast [Nat.cast_sub (Nat.succ_le_of_lt hpos)]; ring
    unfold pitmanYorProbability
    rw [h₀,Finset.prod_range_succ,hlast,mul_one,hratio m le_rfl,Nat.add_sub_cancel]
    cases m with
    | zero =>
      have h₁ : labelCount c 0 = n := hrem.symm.trans (remainingCount_zero c)
      have h₂ : M+1 = 1-σ := by simp only [M]; push_cast; ring
      simp only [Finset.range_zero,Finset.prod_empty,Nat.zero_add,Finset.prod_range_one,h₁]
      rw [h₂] at hrise ⊢
      field_simp
    | succ k =>
      have h₁ := prod_breakRatio hσ₁ hc (k := k) (by omega) fun l hl => hs l (by omega)
      have hb := hs k (Nat.lt_succ_self k)
      have h₂ : M+((k : ℝ)+1)*σ = -σ := by simp only [M]; push_cast; ring
      have hσ' : 0 < -σ := neg_pos.mpr hσ
      have h₄ := (Real.Gamma_pos_of_pos hσ').ne'
      have h₅ : Real.Gamma (-σ+(labelCount c (k+1) : ℕ)) = rising (1-σ) (labelCount c (k+1)-1)*(-σ*Real.Gamma (-σ)) := by
        have h₆ : -σ+((labelCount c (k+1) : ℕ) : ℝ) = 1-σ+((labelCount c (k+1)-1 : ℕ) : ℝ) := by rw [hcast]; ring
        have h₇ : (1 : ℝ)-σ = -σ+1 := by ring
        rw [h₆,gamma_add_eq_rising (by linarith),← Real.Gamma_add_one hσ'.ne',h₇]
      rw [hrem,hnc,gamma_add_eq_rising hM₁,h₂,h₅] at h₁
      rw [h₁,Finset.prod_range_succ (fun i : ℕ => M+((i : ℝ)+1)*σ) k,h₂,Finset.prod_range_succ (fun l => rising (1-σ) (labelCount c l-1)) (k+1)]
      field_simp
  · have hz : finiteRatio σ m c m = 0 := by
      have h₁ : laterCount c m ≠ 0 := by
        have h₂ : 0 < laterCount c m := (labelCount_pos hc h₀).trans_le (Finset.single_le_sum (f := labelCount c) (fun _ _ => Nat.zero_le _) (Finset.mem_Ico.mpr ⟨le_rfl,h₀⟩))
        exact h₂.ne'
      rw [finiteRatio,ite_eq_right (lt_irrefl m),ite_eq_right h₁]
    have hz' : ∏ i ∈ Finset.range (height c-1), (M+((i : ℝ)+1)*σ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : m < height c-1)) (by simp only [M]; ring)
    unfold pitmanYorProbability
    rw [Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : m < height c)) hz,hz',zero_div,zero_mul]

include hσ in
/-- The partition probabilities on p. 465 for a negative discount `σ` and the concentration `-(m+1)*σ`. They are zero for more than `m+1` blocks. -/
theorem pathProbability_eq_ofReal_pitmanYorProbability {n : ℕ} {c : Fin n → ℕ} (hc : IsPath c) :
    pathProbability (finiteWeights σ m) c = ENNReal.ofReal (pitmanYorProbability σ (-((m : ℝ)+1)*σ) c) := by
  have hp := isProbabilityMeasure_finite_breaks m hσ
  have hp' := isProbabilityMeasure_finite_updated hσ m c
  have h :=
      pathProbability_eq_prod_range_height (finite_breaks_mem m) (ae_breaks_total_eq_one m) hc fun l
        _ => lintegral_finite_breaks_eq hσ m c l
  rw [← prod_finiteRatio hσ m hc,ENNReal.ofReal_prod_of_nonneg fun l _ => finiteRatio_nonneg hσ m c l]
  exact h

include hσ in
/-- Theorem 14.33(ii). For a negative discount and finitely many species, the stick-breaking weights are in size-biased order. -/
theorem finiteWeights_isSizeBiased : IsSizeBiased (finiteWeights σ m) := by
  have hp := isProbabilityMeasure_finite_breaks m hσ
  exact (finiteWeights_swapInvariant m).isSizeBiased
      ((ae_map_iff measurable_stickMass.aemeasurable measurableSet_total).mpr
        (ae_breaks_total_eq_one m))

include hσ in
/-- Theorem 14.33(ii). A sample from the process with these weights has the partition probabilities of Definition 14.31. -/
theorem measure_bind_speciesLaw_eq_ofReal_pitmanYorProbability {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] (G : Measure S) [IsProbabilityMeasure G] [NullSingletonClass G] {n : ℕ}
      (r : Setoid (Fin n)) :
    ((finiteExperiment fun _ : Fin n => sampleOnce S) ∘ₘ speciesLaw (finiteWeights σ m) G) {x | Setoid.ker x = r} =
      ENNReal.ofReal (pitmanYorProbability σ (-((m : ℝ)+1)*σ) (blockLabels r)) := by
  have hp := isProbabilityMeasure_finite_breaks m hσ
  have hw : IsProbabilityMeasure (finiteWeights σ m) :=
      isProbabilityMeasure_stickLaw (finite_breaks σ m)
  rw [← pathProbability_eq_ofReal_pitmanYorProbability hσ m (isPath_blockLabels r)]
  exact measure_bind_speciesLaw_eq_pathProbability (finiteWeights_swapInvariant m)
      ((ae_map_iff measurable_stickMass.aemeasurable measurableSet_total).mpr
        (ae_breaks_total_eq_one m)) G r

end Finite

end NonparametricBayes.SpeciesSampling
