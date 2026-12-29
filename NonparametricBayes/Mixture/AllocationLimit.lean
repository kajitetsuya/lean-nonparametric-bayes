/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.ClusterOdds

/-! # The number of clusters for fixed groups
Ascolani, Lijoi, Rebaudo, and Zanella, arXiv:2205.12924v1, the proof of Theorem 1. The group of every observation is fixed, and every group has at least the share c of the sample. The posterior probability of the true number of groups tends to one in probability, uniformly over these groupings.
-/
@[expose] public section
noncomputable section
open MeasureTheory Finset Filter
open scoped ENNReal Nat Classical Topology
namespace NonparametricBayes.AllocationLimit
open BlockSums PartitionSums GroupBounds BlockMeans ShiftKernel GroupEvidence ClusterPosterior ConcentrationRatio ClusterOdds

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {g : ℝ → ℝ} {a b m M H : ℝ} {τ : κ → ℝ} {J : ι → κ} {Q : Measure ℝ}

theorem strip_le (h : Kernel g a b m M H) (u θ : ℝ) : law g θ (Set.Icc (θ+a) (θ+b-u))ᶜ ≤ ENNReal.ofReal (M*u) := by
  have hM : 0 ≤ M := (h.nonneg a).trans (h.le_upper a)
  rw [law,withDensity_apply _ measurableSet_Icc.compl]
  calc ∫⁻ x in (Set.Icc (θ+a) (θ+b-u))ᶜ, ENNReal.ofReal (g (x-θ))
      ≤ ∫⁻ x in (Set.Icc (θ+a) (θ+b-u))ᶜ, (Set.Ioc (θ+b-u) (θ+b)).indicator (fun _ => ENNReal.ofReal M) x := by
        refine setLIntegral_mono' measurableSet_Icc.compl fun x hx => ?_
        by_cases hx' : x ∈ Set.Ioc (θ+b-u) (θ+b)
        · rw [Set.indicator_of_mem hx']
          exact ENNReal.ofReal_le_ofReal (h.le_upper _)
        · have : x-θ ∉ Set.Icc a b := by
            rintro ⟨h₁,h₂⟩
            by_cases h₃ : x ≤ θ+b-u
            · exact hx ⟨by linarith,h₃⟩
            · exact hx' ⟨lt_of_not_ge h₃,by linarith⟩
          rw [h.zero _ this]
          simp
    _ ≤ ∫⁻ x, (Set.Ioc (θ+b-u) (θ+b)).indicator (fun _ => ENNReal.ofReal M) x := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (M*u) := by
        rw [lintegral_indicator measurableSet_Ioc,setLIntegral_const,Real.volume_Ioc,← ENNReal.ofReal_mul hM]
        congr 2
        ring

/-- The width of the interval at the left end of a support. -/
def leftWidth (a b η : ℝ) : ℝ := min (η/2) (b-a)

theorem left_le (h : Kernel g a b m M H) {η : ℝ} (hη : 0 < η) (θ : ℝ) : law g θ (Set.Ico (θ+a) (θ+a+η/2))ᶜ ≤ ENNReal.ofReal (1-m*leftWidth a b η) := by
  have := h.isProbabilityMeasure_law θ
  have hd : 0 < leftWidth a b η := lt_min (by linarith) (by linarith [h.lt])
  have h₁ := h.mass_le (θ := θ) (A := (Set.Ico (θ+a) (θ+a+η/2))ᶜ) (E := Set.Ico (θ+a) (θ+a+leftWidth a b η)) measurableSet_Ico
    (fun x hx => ⟨hx.1,by linarith [hx.2,min_le_right (η/2) (b-a),show leftWidth a b η = min (η/2) (b-a) from rfl]⟩)
    (Set.disjoint_left.mpr fun x hx hx' => hx ⟨hx'.1,by linarith [hx'.2,min_le_left (η/2) (b-a),show leftWidth a b η = min (η/2) (b-a) from rfl]⟩)
  have h₂ : volume.real (Set.Ico (θ+a) (θ+a+leftWidth a b η)) = leftWidth a b η := by
    rw [Measure.real,Real.volume_Ico,ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [h₂] at h₁
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (by linarith)

omit [Fintype κ] in
/-- Some observation is outside the inner part of its support. -/
theorem outside_le (h : Kernel g a b m M H) (u : ℝ) : groupLaw g τ J (inner a b u τ J)ᶜ ≤ ENNReal.ofReal (Fintype.card ι*(M*u)) := by
  have hl (i : ι) : IsProbabilityMeasure (law g (τ (J i))) := h.isProbabilityMeasure_law _
  have e : (inner a b u τ J)ᶜ ⊆ ⋃ i, (fun x : ι → ℝ => x i) ⁻¹' (Set.Icc (τ (J i)+a) (τ (J i)+b-u))ᶜ := by
    intro x hx
    obtain ⟨i,hi⟩ := not_forall.mp hx
    exact Set.mem_iUnion.mpr ⟨i,hi⟩
  refine (measure_mono e).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  calc ∑ i, groupLaw g τ J ((fun x : ι → ℝ => x i) ⁻¹' (Set.Icc (τ (J i)+a) (τ (J i)+b-u))ᶜ) ≤ ∑ _i : ι, ENNReal.ofReal (M*u) := by
        refine sum_le_sum fun i _ => ?_
        have := (measurePreserving_eval (fun i => law g (τ (J i))) i).measure_preimage (measurableSet_Icc (a := τ (J i)+a) (b := τ (J i)+b-u)).compl.nullMeasurableSet
        exact this.le.trans (strip_le h u _)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]

/-- Every group has an observation close to the left end of its support. -/
def leftEnds (a η : ℝ) (τ : κ → ℝ) (J : ι → κ) : Set (ι → ℝ) := {x | ∀ j, ∃ i, J i = j ∧ x i ∈ Set.Ico (τ j+a) (τ j+a+η/2)}

theorem ends_le (h : Kernel g a b m M H) {η c : ℝ} (hη : 0 < η) (hcount : ∀ j, c*Fintype.card ι ≤ count J univ j) :
    groupLaw g τ J (leftEnds a η τ J)ᶜ ≤ Fintype.card κ*ENNReal.ofReal (1-m*leftWidth a b η)^⌈c*Fintype.card ι⌉₊ := by
  have hl (i : ι) : IsProbabilityMeasure (law g (τ (J i))) := h.isProbabilityMeasure_law _
  set ρ := ENNReal.ofReal (1-m*leftWidth a b η)
  have hρ : ρ ≤ 1 := by
    have hd : 0 < leftWidth a b η := lt_min (by linarith) (by linarith [h.lt])
    exact ENNReal.ofReal_le_one.mpr (by linarith [mul_pos h.pos hd])
  let A (j : κ) (i : ι) : Set ℝ := if J i = j then (Set.Ico (τ j+a) (τ j+a+η/2))ᶜ else Set.univ
  have e : (leftEnds a η τ J)ᶜ ⊆ ⋃ j, Set.univ.pi (A j) := by
    intro x hx
    obtain ⟨j,hj⟩ := not_forall.mp hx
    refine Set.mem_iUnion.mpr ⟨j,fun i _ => ?_⟩
    by_cases hi : J i = j
    · simp only [A,ite_eq_left hi]
      exact fun hx' => hj ⟨i,hi,hx'⟩
    · simp only [A,ite_eq_right hi]
      exact Set.mem_univ _
  refine (measure_mono e).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  calc ∑ j, groupLaw g τ J (Set.univ.pi (A j)) ≤ ∑ _j : κ, ρ^⌈c*Fintype.card ι⌉₊ := by
        refine sum_le_sum fun j _ => ?_
        rw [groupLaw,Measure.pi_pi]
        have h₁ (i : ι) : law g (τ (J i)) (A j i) ≤ if J i = j then ρ else 1 := by
          by_cases hi : J i = j
          · simp only [A,ite_eq_left hi]
            rw [hi]
            exact left_le h hη _
          · simp only [A,ite_eq_right hi]
            exact prob_le_one
        refine (Finset.prod_le_prod fun i _ => h₁ i).trans ?_
        rw [prod_ite,prod_const,prod_const_one,mul_one]
        exact pow_le_pow_right_of_le_one hρ (Nat.ceil_le.mpr (hcount j))
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

section measurable
variable [IsProbabilityMeasure Q]

omit [Fintype κ] in
theorem measurable_likelihood (h : Kernel g a b m M H) : Measurable (Function.uncurry fun (y θ : ℝ) => ENNReal.ofReal (g (y-θ))) :=
  (h.measurable.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal

theorem measurable_evidence (h : Kernel g a b m M H) (π₀ : Measure ℝ) (s : ℕ) : Measurable fun x : ι → ℝ => evidence π₀ (likelihood g x) Q s := by
  simp only [evidence,partitionSum_div]
  exact ((measurable_blocks (h := fun _ y θ => ENNReal.ofReal (g (y-θ))) (fun _ => measurable_likelihood h) s univ).div_const _).const_mul _

theorem measurable_odds (h : Kernel g a b m M H) (π₀ : Measure ℝ) (t : ℕ) : Measurable (odds (ι := ι) π₀ g Q t) :=
  (Finset.measurable_fun_sum _ fun _ _ => measurable_evidence h π₀ _).div (measurable_evidence h π₀ _)

theorem measurable_posterior (h : Kernel g a b m M H) (π₀ : Measure ℝ) (s : ℕ) : Measurable fun x : ι → ℝ => posterior π₀ (likelihood g x) Q s :=
  (measurable_evidence h π₀ _).div (Finset.measurable_fun_sum _ fun _ _ => measurable_evidence h π₀ _)

end measurable

/-- The posterior probability of the true number of groups is at least one minus the odds of more groups. -/
theorem posterior_ge [IsProbabilityMeasure Q] [Nonempty κ] (h : Kernel g a b m M H) {η L r u c C β ε δ : ℝ} {p : ℝ → ℝ} (hη : 0 < η) (hs : Separated a b η τ)
    (hQ : ∀ j, Thick Q L r (τ j)) (hL : 0 < L) (hu : 0 < u) (hr : u ≤ r) (hH : H*u ≤ m/2) (hc : 0 < c) (hJ : ∀ j, 0 < count J univ j) (hcount : ∀ j, c*Fintype.card ι ≤ count J univ j)
    (hp : Prior p β ε δ C) {n : ℕ} (hn : 0 < n) (hι : Fintype.card ι = n+1) {x : ι → ℝ} (hx : x ∈ inner a b u τ J) (hx' : x ∈ leftEnds a η τ J) :
    1 ≤ posterior (priorLaw p) (likelihood g x) Q (Fintype.card κ)+odds (priorLaw p) g Q (Fintype.card κ) x := by
  have hm := h.pos
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := κ)).ne'
  have hconc (s : ℕ) : concentration (priorLaw p) (Fintype.card ι) (s+1) ≠ ∞ := by
    rw [hι,concentration_eq hp]
    exact ENNReal.ofReal_ne_top
  have hsupp : ∀ i, x i ∈ support a b (τ (J i)) := fun i => ⟨(hx i).1,by linarith [(hx i).2]⟩
  choose y hy hy' using hx'
  have hzero : ∀ s < Fintype.card κ, evidence (priorLaw p) (likelihood g x) Q s = 0 := by
    intro s hs'
    have : blocks (weight (likelihood g x) Q) s univ = 0 := blocks_zero y (fun j k hjk θ => left_points h hs hy' hη j k hjk θ) hs'
    rw [evidence,partitionSum_div,this,ENNReal.zero_div,mul_zero]
  have hbl (s : ℕ) : blocks (weight (likelihood g x) Q) s univ ≠ ∞ := blocks_ne_top (A := ENNReal.ofReal M) ENNReal.ofReal_ne_top (fun i θ => ENNReal.ofReal_le_ofReal (h.le_upper _)) s univ
  have hfin (s : ℕ) : evidence (priorLaw p) (likelihood g x) Q s ≠ ∞ := by
    rcases s with _ | s
    · rw [hzero 0 Fintype.card_pos]
      exact ENNReal.zero_ne_top
    · rw [evidence,partitionSum_div]
      exact ENNReal.mul_ne_top (hconc s) (ENNReal.div_ne_top (hbl _) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
  have hpos : evidence (priorLaw p) (likelihood g x) Q (Fintype.card κ) ≠ 0 := by
    rw [evidence_ratios_eq h _ hsupp]
    have h₁ := blocks_ge (Q := Q) h hQ hL.le hu hr hH hc.le hJ hcount hx
    have h₂ : blocks (weight (ratios g τ J x) Q) (Fintype.card κ) univ ≠ 0 := by
      refine ((ENNReal.ofReal_pos.mpr ?_).trans_le h₁).ne'
      have : (0 : ℝ) < Fintype.card ι := by rw [hι]; positivity
      have := reference_pos (J := J) univ
      positivity
    refine mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => (ENNReal.ofReal_pos.mpr (hm.trans_le (h.lower _ ⟨by linarith [(hsupp i).1],by linarith [(hsupp i).2]⟩))).ne') (mul_ne_zero ?_ ?_)
    · rw [hι,ht]
      exact concentration_ne_zero hp hn t
    · exact (ENNReal.div_pos h₂ (ENNReal.natCast_ne_top _)).ne'
  have hcard : Fintype.card κ ≤ Fintype.card ι := by
    refine Fintype.card_le_of_surjective J fun j => ?_
    obtain ⟨i,hi⟩ := card_pos.mp (hJ j)
    exact ⟨i,(mem_filter.mp hi).2⟩
  exact one_le_posterior hzero hpos (ENNReal.sum_ne_top.mpr fun s _ => hfin s) hcard

/-- The posterior law finds the true number of groups, uniformly over the groupings with large groups. -/
theorem eventually_measure_groupLaw_le [IsProbabilityMeasure Q] [Nonempty κ]
    (h : Kernel g a b m M H) {η U L r c C β ε δ : ℝ} {p : ℝ → ℝ} (hη : 0 < η)
      (hs : Separated a b η τ) (hU : 0 ≤ U) (hQU : Q ≤ ENNReal.ofReal U • volume)
    (hQ : ∀ j, Thick Q L r (τ j)) (hL : 0 < L) (hr : 0 < r) (hc : 0 < c) (hp : Prior p β ε δ C) (hC : constant κ (max (1-m*η) 0) (2*U/m) ≤ C) {ζ : ℝ≥0∞} (hζ : ζ ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∀ J : Fin (n+1) → κ, (∀ j, c*(n+1) ≤ count J univ j) → groupLaw g τ J {x | posterior (priorLaw p) (likelihood g x) Q (Fintype.card κ)+ζ < 1} ≤ ζ := by
  have hm := h.pos
  have hM : 0 < M := h.pos.trans_le ((h.lower a ⟨le_rfl,h.lt.le⟩).trans (h.upper a ⟨le_rfl,h.lt.le⟩))
  have hH := h.lipschitz_nonneg
  have hC₀ := hp.moment_nonneg
  by_cases hζ' : ζ = ∞
  · exact Eventually.of_forall fun n J _ => by rw [hζ']; exact le_top
  obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := κ)).ne'
  obtain ⟨G,hG,hsum⟩ := exists_concentration_sum hp t
  set z := ζ.toReal/3
  have hz : 0 < z := div_pos (ENNReal.toReal_pos hζ hζ') (by norm_num)
  have hzz : ENNReal.ofReal z+ENNReal.ofReal z+ENNReal.ofReal z = ζ := by
    rw [← ENNReal.ofReal_add hz.le hz.le,← ENNReal.ofReal_add (by positivity) hz.le,show z+z+z = ζ.toReal by simp only [z]; ring,ENNReal.ofReal_toReal hζ']
  set l := min 1 (z/M)
  have hl : 0 < l := lt_min one_pos (div_pos hz hM)
  have hl₁ : l ≤ 1 := min_le_left _ _
  have hl₂ : M*l ≤ z := by
    have := mul_le_mul_of_nonneg_left (min_le_right 1 (z/M)) hM.le
    rwa [mul_div_cancel₀ _ hM.ne'] at this
  set v := L*(c*l)*Real.exp (-(2*(H*l/m)))
  have hv : 0 < v := by positivity
  set ρ := ENNReal.ofReal (1-m*leftWidth a b η)
  have hρ : ρ < 1 := by
    have hd : 0 < leftWidth a b η := lt_min (by linarith) (by linarith [h.lt])
    exact ENNReal.ofReal_lt_one.mpr (by linarith [mul_pos hm hd])
  have hN : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hu₀ : Tendsto (fun n : ℕ => l/((n : ℝ)+1)) atTop (𝓝 0) := hN.const_div_atTop l
  have e₁ : ∀ᶠ n : ℕ in atTop, l/((n : ℝ)+1) ≤ r := hu₀.eventually (ge_mem_nhds hr)
  have e₂ : ∀ᶠ n : ℕ in atTop, H*(l/((n : ℝ)+1)) ≤ m/2 := by
    have : Tendsto (fun n : ℕ => H*(l/((n : ℝ)+1))) atTop (𝓝 0) := by simpa using hu₀.const_mul H
    exact this.eventually (ge_mem_nhds (by linarith))
  have e₃ : ∀ᶠ n : ℕ in atTop, (Fintype.card κ : ℝ≥0∞)*ρ^⌈c*((n : ℝ)+1)⌉₊ ≤ ENNReal.ofReal z := by
    have h₁ : Tendsto (fun n : ℕ => ⌈c*((n : ℝ)+1)⌉₊) atTop atTop := tendsto_nat_ceil_atTop.comp (hN.const_mul_atTop hc)
    have h₂ : Tendsto (fun n : ℕ => (Fintype.card κ : ℝ≥0∞)*ρ^⌈c*((n : ℝ)+1)⌉₊) atTop (𝓝 ((Fintype.card κ : ℝ≥0∞)*0)) :=
      ENNReal.Tendsto.const_mul ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hρ).comp h₁) (Or.inr (ENNReal.natCast_ne_top _))
    rw [mul_zero] at h₂
    exact h₂.eventually (ge_mem_nhds (ENNReal.ofReal_pos.mpr hz))
  have hh : Tendsto (fun n : ℕ => ((harmonic n : ℚ) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun n => log_add_one_le_harmonic n) ?_
    have := Real.tendsto_log_atTop.comp hN
    refine this.congr fun n => ?_
    simp
  have e₄ : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (G*(((harmonic n : ℚ) : ℝ))⁻¹*(C/v)^Fintype.card κ)/ζ ≤ ENNReal.ofReal z := by
    have h₁ : Tendsto (fun n : ℕ => G*(((harmonic n : ℚ) : ℝ))⁻¹*(C/v)^Fintype.card κ) atTop (𝓝 0) := by
      simpa using (hh.inv_tendsto_atTop.const_mul G).mul_const ((C/v)^Fintype.card κ)
    have h₂ := ENNReal.Tendsto.div_const (ENNReal.tendsto_ofReal h₁) (Or.inr hζ)
    rw [ENNReal.ofReal_zero,ENNReal.zero_div] at h₂
    exact h₂.eventually (ge_mem_nhds (ENNReal.ofReal_pos.mpr hz))
  filter_upwards [e₁,e₂,e₃,e₄,eventually_gt_atTop 0] with n h₁ h₂ h₃ h₄ hn J hJc
  have hN₀ : (0 : ℝ) < (n : ℝ)+1 := by positivity
  set u := l/((n : ℝ)+1)
  have hu : 0 < u := div_pos hl hN₀
  have hNu : ((n : ℝ)+1)*u = l := mul_div_cancel₀ _ hN₀.ne'
  have hι : Fintype.card (Fin (n+1)) = n+1 := Fintype.card_fin _
  have hι' : ((Fintype.card (Fin (n+1)) : ℕ) : ℝ) = (n : ℝ)+1 := by rw [hι]; push_cast; rfl
  have hcount : ∀ j, c*(Fintype.card (Fin (n+1)) : ℕ) ≤ count J univ j := fun j => by rw [hι']; exact hJc j
  have hJ : ∀ j, 0 < count J univ j := fun j => by
    have := (mul_pos hc hN₀).trans_le (hJc j)
    exact_mod_cast this
  have hlevel : level L c H m (Fintype.card (Fin (n+1))) u = v := by
    unfold level
    rw [hι',hNu,show 2*(H*u/m)*((n : ℝ)+1) = 2*(H*(((n : ℝ)+1)*u)/m) by ring,hNu]
  have hmean :=
      lintegral_restrict_groupLaw_le (J := J) (Q := Q) h hη hs hU hQU hQ hL hu h₁ h₂ hc hJ hcount hp
        hC hn hι hG (by rw [ht]; exact hsum n hn)
  rw [hlevel] at hmean
  set E₁ := (inner a b u τ J)ᶜ
  set E₂ := (leftEnds a η τ J)ᶜ
  set E₃ := inner a b u τ J ∩ {x | ζ ≤ odds (priorLaw p) g Q (Fintype.card κ) x}
  have hsub : {x : Fin (n+1) → ℝ | posterior (priorLaw p) (likelihood g x) Q (Fintype.card κ)+ζ < 1} ⊆ E₁ ∪ E₂ ∪ E₃ := by
    intro x hx
    by_cases hx₁ : x ∈ inner a b u τ J
    · by_cases hx₂ : x ∈ leftEnds a η τ J
      · refine Or.inr ⟨hx₁,?_⟩
        have h₅ := posterior_ge (Q := Q) h hη hs hQ hL hu h₁ h₂ hc hJ hcount hp hn hι hx₁ hx₂
        have h₆ : posterior (priorLaw p) (likelihood g x) Q (Fintype.card κ)+ζ < posterior (priorLaw p) (likelihood g x) Q (Fintype.card κ)+odds (priorLaw p) g Q (Fintype.card κ) x := lt_of_lt_of_le hx h₅
        exact (lt_of_add_lt_add_left h₆).le
      · exact Or.inl (Or.inr hx₂)
    · exact Or.inl (Or.inl hx₁)
  have b₁ : groupLaw g τ J E₁ ≤ ENNReal.ofReal z := by
    refine (outside_le h u).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hι',show ((n : ℝ)+1)*(M*u) = M*(((n : ℝ)+1)*u) by ring,hNu]
    exact hl₂
  have b₂ : groupLaw g τ J E₂ ≤ ENNReal.ofReal z := by
    have := ends_le (τ := τ) h hη hcount
    rw [hι'] at this
    exact this.trans h₃
  have b₃ : groupLaw g τ J E₃ ≤ ENNReal.ofReal z := by
    have h₅ : groupLaw g τ J E₃ ≤ (groupLaw g τ J).restrict (inner a b u τ J) {x | ζ ≤ odds (priorLaw p) g Q (Fintype.card κ) x} := by
      change groupLaw g τ J (inner a b u τ J ∩ _) ≤ _
      rw [Set.inter_comm]
      exact Measure.le_restrict_apply _ _
    exact h₅.trans ((meas_ge_le_lintegral_div (measurable_odds h _ _).aemeasurable hζ hζ').trans ((ENNReal.div_le_div_right hmean ζ).trans h₄))
  calc _ ≤ groupLaw g τ J (E₁ ∪ E₂ ∪ E₃) := measure_mono hsub
    _ ≤ groupLaw g τ J E₁+groupLaw g τ J E₂+groupLaw g τ J E₃ := (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ ENNReal.ofReal z+ENNReal.ofReal z+ENNReal.ofReal z := add_le_add (add_le_add b₁ b₂) b₃
    _ = ζ := hzz

end NonparametricBayes.AllocationLimit
end
