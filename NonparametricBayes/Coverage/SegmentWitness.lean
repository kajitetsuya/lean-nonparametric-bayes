/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SegmentFamily

/-! # Two experiments in which the printed conclusions fail
Rousseau and Szabó, arXiv:1609.05067v4, Theorems 1 and 2 and Corollary 1, PDF pp. 11–14. With unit constants in A1 and H the printed leakage exponent is five, and the cutoff printed in Theorem 1 is `⌊4 log n⌋`. The hierarchical example uses that cutoff and has no leakage. The empirical example searches a polynomial number of labels and leaks exactly the printed amount.

The truth class is the single point `origin`, which p. 8 allows, since `Θ₀` there is any subset of `Θ₀(R₀,k₀,τ)`. The examples do not address the reading of p. 11 in which `Θ₀` is all of `Θ₀(R₀,k₀,τ)`. The center is a constant near the truth. Coverage fails for the loss with gap `b = 0`, and the diameter bound fails for the loss with gap `b = 1/2`. The assumptions hold for every `b`, so each conclusion is refuted separately. Corollary 1 states no cutoff, and it fails here when it is read with the cutoff of Theorem 1. SegmentPrinted has the printed forms of A2 and A3 that `Family` weakens.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical Topology
namespace NonparametricBayes.SieveCoverage

attribute [local instance] openUniform_probability

section Atomic
variable {Y : Type} [MeasurableSpace Y] [Countable Y] [MeasurableSingletonClass Y]

/-- The density of a kernel on a countable space against counting measure. -/
def atoms (κ : Kernel Point Y) (y : Y) (z : Point) := κ z {y}

theorem atoms_measurable (κ : Kernel Point Y) : Measurable (Function.uncurry (atoms κ)) :=
  measurable_from_prod_countable_right fun y => κ.measurable_coe (measurableSet_singleton y)

theorem atoms_law (κ : Kernel Point Y) (z : Point) :
    (Measure.count.withDensity fun y => atoms κ y z) = κ z := by
  apply Measure.ext_of_singleton
  intro y
  rw [withDensity_apply _ (measurableSet_singleton _),lintegral_singleton,Measure.count_singleton,
    mul_one]
  rfl

theorem atoms_mass (κ : Kernel Point Y) [IsMarkovKernel κ] (z : Point) :
    ∫⁻ y, atoms κ y z ∂Measure.count = 1 := by
  rw [← setLIntegral_univ,← withDensity_apply _ MeasurableSet.univ,atoms_law,measure_univ]

/-- A segment experiment from the likelihood ratio on truth data. -/
theorem atoms_segment (κ : Kernel Point Y) [IsMarkovKernel κ] {E : Set Point} {n : ℝ}
    {I : Finset ℕ} (hn : 1 < n) (hl : 8*log 9 ≤ log n) (hE : MeasurableSet E)
    (h₁ : ∀ x, ((0,x) : Point) ∉ E) (h₂ : ∀ j, ((j,0) : Point) ∉ E)
    (hq : ∀ᵐ y ∂κ origin, ∀ i ∈ I, ∀ x ∈ ordinarySieve E (i-1),
      κ (i-1,x) {y}/κ origin {y} = signal n (i-1) x)
    (hI : ∀ i ∈ I, 0 < i ∧ (i:ℝ) ≤ n^8) (ho : 1 ∈ I)
    (hk : ∀ i ∈ I, openUniform (ordinarySieve E (i-1))ᶜ ≤ ENNReal.ofReal (exp (-(5*log n)))) :
    Segment E n (Measure.count.withDensity fun y => atoms κ y origin)
      (truthRatio (atoms κ) origin) I where
  size_gt := hn
  size_large := hl
  exceptional_measurable := hE
  first := h₁
  zero := h₂
  weight_measurable := ratio_measurable (atoms_measurable κ)
  weight_mean z := ratio_mean (atoms_measurable κ) (atoms_mass κ z).le
  quiet := by rw [atoms_law];exact hq
  labels := hI
  one_mem := ho
  leakage := hk

end Atomic

/-- The sample size, with zero replaced by one. -/
def size (n : ℕ) := max 1 n

theorem size_ge (n : ℕ) : 1 ≤ ((size n : ℕ):ℝ) := by exact_mod_cast le_max_left 1 n

theorem size_eq {n : ℕ} (hn : 0 < n) : size n = n := max_eq_right hn

theorem size_facts : ∀ᶠ n : ℕ in atTop, 0 < n ∧ (18:ℝ) ≤ n ∧ 8*log 9 ≤ log n := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  exact (eventually_gt_atTop 0).and ((h.eventually (eventually_ge_atTop 18)).and
    ((tendsto_log_atTop.comp h).eventually (eventually_ge_atTop (8*log 9))))

section Hierarchical

/-- The binary observations of the hierarchical example. -/
def hyperKernel (n : ℕ) : Kernel Point Bool := binaryRow (size_ge n)

theorem hyper_markov (n : ℕ) : IsMarkovKernel (hyperKernel n) := binaryRow_markov _
attribute [instance] hyper_markov

/-- The hierarchical example, with loss gap `b` on the omitted labels. -/
def hyperExperiment (b : ℝ) (n : ℕ) : Experiment.{0,0} :=
  segmentExperiment Measure.count (atoms (hyperKernel n)) (atoms_measurable _) (atoms_mass _)
    (band n) n b

/-- The printed cutoff with unit constants and oracle label one. -/
def hyperLabels (n : ℕ) := Finset.Icc 1 (firstOmitted n)

/-- The geometric hyperprior on positive labels. -/
def hyperWeight (i : ℕ) : ℝ≥0∞ := if i = 0 then 0 else labels {i-1}

/-- The rows of the hierarchical example at the common left end of the segments. -/
def hyperRows (b : ℝ) : ℕ → SieveRow.{0,0} :=
  segmentRows Measure.count (fun n => atoms (hyperKernel n)) (fun _ => atoms_measurable _)
    (fun _ => atoms_mass _) (fun n => band n) b hyperLabels

theorem hyper_segment : ∀ᶠ n : ℕ in atTop, Segment (band n) n
    (Measure.count.withDensity fun y => atoms (hyperKernel n) y origin)
      (truthRatio (atoms (hyperKernel n)) origin) (hyperLabels n) := by
  filter_upwards [size_facts] with n ⟨h₀,h₁,h₂⟩
  have hn : 1 ≤ (n:ℝ) := by linarith
  have hl : 1 ≤ log n := by
    have := log_le_sub_one_of_pos (show (0:ℝ) < 9⁻¹ by norm_num)
    rw [log_inv] at this
    linarith
  have hf : (firstOmitted n:ℝ) ≤ 4*log n := Nat.floor_le (by linarith)
  have hk : hyperKernel n = binaryRow hn := by
    unfold hyperKernel
    congr!
    exact size_eq h₀
  have hN : ∀ i ∈ hyperLabels n, 0 < i ∧ i-1 < firstOmitted n := fun i hi => by
    have := Finset.mem_Icc.mp hi
    omega
  refine atoms_segment _ (by linarith) h₂ (band_measurable _) (band_first hl)
    (fun j h => (lt_irrefl (0:ℝ)) h.2.1) ?_ (fun i hi => ⟨(hN i hi).1,?_⟩)
    (Finset.mem_Icc.mpr ⟨le_rfl,Nat.le_floor (by push_cast;linarith)⟩) fun i hi => ?_
  · rw [hk,origin_certain]
    refine (ae_dirac_iff (MeasurableSet.of_discrete)).mpr fun i hi x _ => ?_
    rw [← origin_certain hn]
    exact binary_ratio hn (hN i hi).2 x
  · have h₃ : (i:ℝ) ≤ firstOmitted n := by exact_mod_cast (Finset.mem_Icc.mp hi).2
    have h₄ := log_le_sub_one_of_pos (zero_lt_one.trans_le hn)
    have h₅ : (n:ℝ)^2 ≤ (n:ℝ)^8 := pow_le_pow_right₀ hn (by decide)
    nlinarith
  · rw [hyper_leakage (hN i hi).2]
    exact zero_le

/-- The hierarchical example satisfies `Family`, `Polished`, and `Regular` at the printed exponent.
`hyper_full_test` and `hyper_small` add the printed forms of A2(ii) and A3. -/
theorem hyper_assumptions (b : ℝ) :
    Family atTop (hyperRows b) (1/4) 1 1 0 (1/2) 1 1 9 5 1 ∧
    (∀ (τ : ℝ) (R k₀ J : ℕ), 1 < R → τ ∈ Ioo (0:ℝ) 1 → 0 < k₀ → k₀ ≤ J →
      Polished atTop (hyperRows b) τ R k₀ J) ∧ Regular atTop (hyperRows b) := by
  refine ⟨segment_family hyper_segment ?_,fun _ _ _ _ h₁ h₂ h₃ h₄ =>
    segment_polished hyper_segment h₁ h₂ h₃ h₄,segment_regular hyper_segment fun M => ?_⟩
  · filter_upwards [size_facts] with n ⟨h₀,h₁,h₂⟩
    rw [hyperLabels,Nat.card_Icc,Nat.add_sub_cancel]
    have hf : (firstOmitted n:ℝ) ≤ 4*log n :=
      Nat.floor_le (mul_nonneg (by norm_num) (log_nonneg (by linarith)))
    have h₄ := log_le_sub_one_of_pos (show (0:ℝ) < n/8 by linarith)
    have h₅ := log_le_sub_one_of_pos (zero_lt_two' ℝ)
    rw [log_div (by linarith) (by norm_num),show (8:ℝ) = 2^3 by norm_num,log_pow] at h₄
    push_cast at h₄
    rw [rpow_one]
    linarith
  · filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (good_retained M)]
      with n hn j hj x hx
    exact (hn j hj).not_ge hx.1.1

/-- Condition H, with `c₁ = 1/32` and `c₂ = 1`. -/
theorem hyper_condition {i : ℕ} (hi : 0 < i) :
    ENNReal.ofReal ((success:ℝ)*exp (-(1*i*log i))) ≤ hyperWeight i ∧
    hyperWeight i ≤ ENNReal.ofReal (exp (1/32)*exp (-(1/32*i))) := by
  obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := ⟨i-1,by omega⟩
  rw [hyperWeight,ite_eq_right (Nat.succ_ne_zero j),Nat.add_sub_cancel]
  constructor
  · refine le_trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) (label_lower j)
    push_cast
    ring_nf
  · refine (label_upper j).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    push_cast
    ring_nf

theorem hyper_zero {k : ℕ} (h : k ∈ Finset.range 1) : hyperWeight k = 0 :=
  ite_eq_left (Nat.le_zero.mp (Finset.mem_range_succ_iff.mp h))

theorem hyper_total : ∑' i, hyperWeight i = 1 := by
  rw [skip_start 1 fun _ hk => hyper_zero hk]
  have h := lintegral_countable' (μ := labels) fun _ => (1:ℝ≥0∞)
  rw [lintegral_one,measure_univ] at h
  simpa [hyperWeight] using h.symm

/-- The sieve prior is the product prior of the counterexample. -/
theorem hyper_prior : mix hyperWeight (fun i => tagged (i-1) openUniform) = productPrior := by
  ext A hA
  rw [mix,Measure.sum_apply _ hA,skip_start 1 fun k hk => by
    rw [hyper_zero hk,zero_smul,FunLike.coe_zero,Pi.zero_apply],productPrior,Measure.prod_apply hA,lintegral_countable']
  refine tsum_congr fun k => ?_
  rw [hyperWeight,ite_eq_right (Nat.succ_ne_zero k),Nat.add_sub_cancel,smul_apply,
    smul_eq_mul,tagged_apply k hA,mul_comm]
  rfl

theorem hyper_posterior {b : ℝ} {n : ℕ} (hn : 0 < n) :
    (hyperExperiment b n).posterior (mix hyperWeight (hyperExperiment b n).ρ) true =
      hyperPosterior n := by
  have h : (hyperExperiment b n).p true = segmentWeight n := by
    funext (z : Point)
    have hz := binary_true (segment_measurable (size n)) (segment_le_one (size_ge n)) z
    refine hz.trans ?_
    rw [size_eq hn]
  change weightedUpdate (mix hyperWeight fun i => tagged (i-1) openUniform) ((hyperExperiment b n).p true)
    (mix hyperWeight fun i => tagged (i-1) openUniform) = _
  rw [hyper_prior,h,hyperPosterior]

theorem hyper_law {b : ℝ} {n : ℕ} : (hyperExperiment b n).law origin = Measure.dirac true :=
  (atoms_law (hyperKernel n) origin).trans (origin_certain _)

/-- Theorem 1 fails at the printed cutoff: the inflated ball misses the truth surely. -/
theorem hyper_uncovered {p L : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hL : 0 ≤ L) :
    ∀ᶠ n : ℕ in atTop, (hyperExperiment 0 n).law origin
      {y | (hyperExperiment 0 n).covers n L p (mix hyperWeight (hyperExperiment 0 n).ρ) origin y} =
        0 := by
  filter_upwards [eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually (hyper_misses hp hL)]
    with n hn h
  rw [hyper_law]
  refine (Measure.dirac_apply' _ MeasurableSet.of_discrete).trans (indicator_of_notMem ?_ _)
  intro hc
  change origin ∈ region ((hyperExperiment 0 n).posterior _ true) _ _ _ _ at hc
  rw [hyper_posterior hn] at hc
  exact h hc

/-- Corollary 1 fails when it is read with the cutoff of Theorem 1: no multiple of the oracle rate
bounds the diameter. -/
theorem hyper_wide {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, (hyperExperiment (1/2) n).law origin
      {y | (hyperExperiment (1/2) n).tight (C*(hyperRows (1/2) n).e) p
        (mix hyperWeight (hyperExperiment (1/2) n).ρ) y} = 0 := by
  filter_upwards [eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually (hyper_diameter hp),
    tendsto_natCast_atTop_atTop.eventually (fixed_pair_cost C),hyper_segment] with n hn h ht hs
  rw [hyper_law]
  refine (Measure.dirac_apply' _ MeasurableSet.of_discrete).trans (indicator_of_notMem ?_ _)
  intro hc
  rw [show (hyperRows (1/2) n).e = oracleScale n from segment_rate hs.zero] at hc
  change ∀ z₁ ∈ region ((hyperExperiment (1/2) n).posterior _ true) _ _ _ _,
    ∀ z₂ ∈ region ((hyperExperiment (1/2) n).posterior _ true) _ _ _ _, _ at hc
  rw [hyper_posterior hn] at hc
  obtain ⟨x,hx,z,hz,he⟩ := h
  exact ht.not_ge (he.symm.trans_le (hc x hx z hz))

/-- The corrected Theorem 2 applies to the hierarchical example when empirical Bayes searches only
the labels up to the cutoff, so its hypotheses are consistent. `geometric_covered` is the
hierarchical counterpart. -/
theorem hyper_searched {p η : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hη : 0 < η) (b : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ n in atTop, (hyperRows b n).P {y |
      ∃ k, best (hyperRows b n).ρ (hyperRows b n).w (hyperRows b n).I y k ∧
        (hyperRows b n).x ∉ region (weightedUpdate ((hyperRows b n).ρ k) ((hyperRows b n).w k y)
          ((hyperRows b n).ρ k)) (hyperRows b n).d ((hyperRows b n).c y) p
            (L*√(log (hyperRows b n).n))} ≤ ENNReal.ofReal η := by
  obtain ⟨h₁,h₂,h₃⟩ := hyper_assumptions b
  exact empirical_coverage h₁ (h₂ (1/2) 2 1 1 (by decide) (by norm_num) (by decide) le_rfl) h₃
    (by norm_num) (by norm_num) hp hη

end Hierarchical

section Empirical
/-- The observations of the empirical example. -/
def searchKernel (n : ℕ) : Kernel Point ℕ where
  toFun z := searchRow (tokens (size n)) (size_ge n) (leak (size n)) z.1 z.2
  measurable' := measurable_from_prod_countable_right fun j =>
    (searchRow (tokens (size n)) (size_ge n) (leak (size n)) j).measurable

theorem size_pos (n : ℕ) : 0 < size n := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 n)

theorem search_markov (n j : ℕ) :
    IsMarkovKernel (searchRow (tokens (size n)) (size_ge n) (leak (size n)) j) :=
  row_markov (tokens_nonempty (size_pos n)) _ _ _
attribute [local instance] search_markov

theorem searchKernel_markov (n : ℕ) : IsMarkovKernel (searchKernel n) :=
  ⟨fun z => (search_markov n z.1).isProbabilityMeasure z.2⟩
attribute [instance] searchKernel_markov

/-- The empirical example, with loss gap `b` on the revealing parameters. -/
def searchExperiment (b : ℝ) (n : ℕ) : Experiment.{0,0} :=
  segmentExperiment Measure.count (atoms (searchKernel n)) (atoms_measurable _) (atoms_mass _)
    (zone (size n)) n b

/-- The search over all labels up to `2n^6`. -/
def searchLabels (n : ℕ) := Finset.Icc 1 (2*n^6)

/-- The rows of the empirical example at the common left end of the segments. -/
def searchRows (b : ℝ) : ℕ → SieveRow.{0,0} :=
  segmentRows Measure.count (fun n => atoms (searchKernel n)) (fun _ => atoms_measurable _)
    (fun _ => atoms_mass _) (fun n => zone (size n)) b searchLabels

theorem search_law {b : ℝ} {n : ℕ} :
    (searchExperiment b n).law origin = tokenPrior (tokens (size n)) :=
  (atoms_law (searchKernel n) origin).trans (search_truth (tokens_positive (size_pos n)) (size_ge n) _)

theorem token_almost {S : Finset ℕ} (hS : S.Nonempty) : ∀ᵐ y ∂tokenPrior S, y ∈ S := by
  have := token_probability hS
  exact (prob_compl_eq_zero_iff S.measurableSet).mpr (token_support hS)

theorem search_segment : ∀ᶠ n : ℕ in atTop, Segment (zone (size n)) n
    (Measure.count.withDensity fun y => atoms (searchKernel n) y origin)
      (truthRatio (atoms (searchKernel n)) origin) (searchLabels n) := by
  filter_upwards [size_facts] with n ⟨h₀,h₁,h₂⟩
  have hn : 1 ≤ (n:ℝ) := by linarith
  have hz := tokens_positive (size_pos n)
  have ha := (leak_valid (size_pos n)).2
  refine atoms_segment _ (by linarith) h₂ (reveal_measurable _ _) (reveal_first hz _)
    (fun j h => (lt_irrefl (0:ℝ)) (reveal_interval ha h).1) ?_ (fun i hi => ?_)
    (Finset.mem_Icc.mpr ⟨le_rfl,by have := Nat.pow_pos (n := 6) h₀;omega⟩) fun i hi => ?_
  · have hs : searchKernel n origin = tokenPrior (tokens (size n)) := search_truth hz (size_ge n) _
    have ht := token_almost (tokens_nonempty (size_pos n))
    rw [← hs] at ht
    filter_upwards [ht] with y hy i hi x hx
    exact (token_ratio (size_ge n) hz hy hx).trans (by rw [size_eq h₀])
  · obtain ⟨h₃,h₄⟩ := Finset.mem_Icc.mp hi
    refine ⟨h₃,(show (i:ℝ) ≤ 2*(n:ℝ)^6 by exact_mod_cast h₄).trans ?_⟩
    rw [show (n:ℝ)^8 = n^2*n^6 by ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  · refine (search_leakage ha _ _).trans_eq ?_
    rw [leak_price (size_pos n),size_eq h₀]

/-- The empirical example satisfies `Family`, `Polished`, and `Regular` at the printed exponent.
`search_full_test` and `search_small` add the printed forms of A2(ii) and A3. Theorem 2 does not assume
H, so `c₂ = 1` is a free choice here. -/
theorem search_assumptions (b : ℝ) :
    Family atTop (searchRows b) (1/4) 1 1 0 (1/2) 1 1 9 5 7 ∧
    (∀ (τ : ℝ) (R k₀ J : ℕ), 1 < R → τ ∈ Ioo (0:ℝ) 1 → 0 < k₀ → k₀ ≤ J →
      Polished atTop (searchRows b) τ R k₀ J) ∧ Regular atTop (searchRows b) := by
  refine ⟨segment_family search_segment ?_,fun _ _ _ _ h₁ h₂ h₃ h₄ =>
    segment_polished search_segment h₁ h₂ h₃ h₄,segment_regular search_segment fun M => ?_⟩
  · filter_upwards [eventually_ge_atTop 2] with n hn
    rw [searchLabels,Nat.card_Icc,Nat.add_sub_cancel]
    have h : 2*n^6 ≤ n^7 := by simpa [candidates] using candidates_cost hn
    rw [show (7:ℝ) = ((7:ℕ):ℝ) by norm_num,rpow_natCast]
    exact_mod_cast h
  · filter_upwards [good_quiet M,eventually_gt_atTop 0] with n hn h₀ j hj x hx
    rw [size_eq h₀] at hx
    exact hn j hj hx.1

/-- The posterior of a tagged segment is the tagged posterior of the segment. -/
theorem tagged_update {b : ℝ} {n j y : ℕ} {Q : Kernel ℕ ℝ} [IsMarkovKernel Q]
    (hQ : IsPosterior openUniform
      (searchRow (tokens (size n)) (size_ge n) (leak (size n)) j) Q)
    (he : (∫⁻ x, searchRow (tokens (size n)) (size_ge n) (leak (size n)) j x {y} ∂openUniform) ≠ 0) :
    (searchExperiment b n).posterior (tagged j openUniform) y = tagged j (Q y) := by
  let g : Point → ℝ≥0∞ := (searchExperiment b n).p y
  have hg : Measurable g := (searchExperiment b n).density.comp measurable_prodMk_left
  have hi {A : Set Point} (hA : MeasurableSet A) : (∫⁻ z in A, g z ∂tagged j openUniform) =
      ∫⁻ x in Prod.mk j ⁻¹' A, searchRow (tokens (size n)) (size_ge n) (leak (size n)) j x {y}
        ∂openUniform := setLIntegral_map hA hg measurable_prodMk_left
  have ht : (∫⁻ z, g z ∂tagged j openUniform) =
      ∫⁻ x, searchRow (tokens (size n)) (size_ge n) (leak (size n)) j x {y} ∂openUniform :=
    lintegral_map hg measurable_prodMk_left
  have hu : (∫⁻ x, searchRow (tokens (size n)) (size_ge n) (leak (size n)) j x {y} ∂openUniform) < ∞ :=
    (lintegral_mono fun x => prob_le_one).trans_lt (by simp)
  change weightedUpdate (tagged j openUniform) g (tagged j openUniform) = _
  refine Measure.ext fun (A : Set Point) (hA : MeasurableSet A) => ?_
  rw [weightedUpdate_apply (by rw [ht];exact ⟨pos_iff_ne_zero.mpr he,hu⟩) hA,hi hA,ht,tagged,
    Measure.map_apply measurable_prodMk_left hA,hQ.apply_atom he (measurable_prodMk_left hA)]

/-- The marginal likelihood over the searched labels has a unique maximizer. -/
theorem search_best {b : ℝ} {n y : ℕ} (hn : 0 < n)
    (h : ∀ k, best (fun _ => openUniform) (score (tokens (size n)) (size_ge n) (leak (size n)))
      (candidates (size n)) y k ↔ k = y) (k : ℕ) :
    best (searchExperiment b n).ρ (fun _ => (searchExperiment b n).p) (searchLabels n) y k ↔
      k = y+1 := by
  have he (j) : evidence ((searchExperiment b n).ρ (j+1)) (searchExperiment b n).p y =
      evidence openUniform (score (tokens (size n)) (size_ge n) (leak (size n)) j) y :=
    lintegral_map ((searchExperiment b n).density.comp measurable_prodMk_left) measurable_prodMk_left
  have hc (j) : j+1 ∈ searchLabels n ↔ j ∈ candidates (size n) := by
    rw [searchLabels,candidates,size_eq hn,Finset.mem_Icc,Finset.mem_range]
    omega
  constructor
  · rintro ⟨hk,hm⟩
    obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by have := (Finset.mem_Icc.mp hk).1;omega⟩
    rw [(h j).mp ⟨(hc j).mp hk,fun i hi => by rw [← he,← he];exact hm _ ((hc i).mpr hi)⟩]
  · rintro rfl
    obtain ⟨h₁,h₂⟩ := (h y).mpr rfl
    refine ⟨(hc y).mpr h₁,fun i hi => ?_⟩
    obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := ⟨i-1,by have := (Finset.mem_Icc.mp hi).1;omega⟩
    rw [he,he]
    exact h₂ j ((hc j).mp hi)

/-- On each late row, every observation in the support of the truth has a unique maximizer. Its
ball misses the truth and, for the other loss gap, contains a fixed pair. -/
theorem search_row {p L : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hL : 0 ≤ L) :
    ∀ᶠ n : ℕ in atTop, ∀ y ∈ tokens (size n),
      (∀ b k, best (searchExperiment b n).ρ (fun _ => (searchExperiment b n).p) (searchLabels n) y k ↔
        k = y+1) ∧
      ¬(searchExperiment 0 n).covers n L p ((searchExperiment 0 n).ρ (y+1)) origin y ∧
      ∀ t < 1/4, ¬(searchExperiment (1/2) n).tight t p ((searchExperiment (1/2) n).ρ (y+1)) y := by
  filter_upwards [search_failure hp hL,eventually_gt_atTop 1] with n h hn y hy
  have h₀ : 0 < n := by omega
  have hz := tokens_positive (size_pos n)
  have hb := token_best (size_ge n) hz hy (leak_valid (size_pos n)).2 (tokens_subset _ hy)
    (leak_beats (by rw [size_eq h₀];exact hn))
  obtain ⟨Q,_,hQ⟩ := counting_reverse openUniform
    (searchRow (tokens (size n)) (size_ge n) (leak (size n)) y)
  have he := (ENNReal.ofReal_pos.mpr (leak_valid (size_pos n)).1).trans_le
    (token_positive (size_ge n) hy (leak_valid (size_pos n)))
  have hu (b) : (searchExperiment b n).posterior ((searchExperiment b n).ρ (y+1)) y =
      tagged y (Q y) := tagged_update hQ he.ne'
  have hf : ∀ m, m = n → ∀ (hm : 1 ≤ (m:ℝ)), y ∈ tokens m →
      best (fun _ => openUniform) (score (tokens m) hm (leak m)) (candidates m) y y →
      ∀ [IsMarkovKernel (searchRow (tokens m) hm (leak m) y)],
      IsPosterior openUniform (searchRow (tokens m) hm (leak m) y) Q →
      origin ∉ region (tagged y (Q y)) (separation (zone m) n 0) (center n) p (L*√(log n)) ∧
      origin ∈ region (tagged y (Q y)) (separation (zone m) n (1/2)) (center n) p 1 ∧
      ((0,1/4) : Point) ∈ region (tagged y (Q y)) (separation (zone m) n (1/2)) (center n) p 1 ∧
      separation (zone m) n (1/2) origin (0,1/4) = 1/4 := by
    rintro _ rfl hm hy hb _ hQ
    exact (h hm y y hy hb Q hQ).2
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hf _ (size_eq h₀) (size_ge n) hy ((hb y).mpr rfl) hQ
  refine ⟨fun b => search_best h₀ hb,fun hc => h₁ ?_,fun t ht hc => ht.not_ge ?_⟩
  · unfold Experiment.covers at hc
    rwa [hu] at hc
  · unfold Experiment.tight at hc
    rw [hu] at hc
    exact h₄.symm.trans_le (hc _ h₂ _ h₃)

/-- Theorem 2, coverage, fails at the printed leakage exponent: with probability one a maximizer
exists, and no maximizer has a ball that covers. -/
theorem empirical_coverage_counterexample {p L : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hL : 0 ≤ L) :
    ∀ᶠ n : ℕ in atTop, (searchExperiment 0 n).law origin
      {y | (∃ k, best (searchExperiment 0 n).ρ (fun _ => (searchExperiment 0 n).p) (searchLabels n) y k) →
        ∃ k, best (searchExperiment 0 n).ρ (fun _ => (searchExperiment 0 n).p) (searchLabels n) y k ∧
          (searchExperiment 0 n).covers n L p ((searchExperiment 0 n).ρ k) origin y} = 0 := by
  filter_upwards [search_row hp hL] with n h
  rw [search_law]
  refine unsupported fun y hy hc => ?_
  obtain ⟨h₁,h₂,_⟩ := h y hy
  obtain ⟨k,hk,hx⟩ := hc ⟨_,(h₁ 0 _).mpr rfl⟩
  rw [(h₁ 0 k).mp hk] at hx
  exact h₂ hx

/-- Theorem 2, diameter, fails at the printed leakage exponent: with probability one a maximizer
exists, and no maximizer has a ball of diameter at most `C` times the oracle rate. -/
theorem empirical_diameter_counterexample {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, (searchExperiment (1/2) n).law origin
      {y | (∃ k, best (searchExperiment (1/2) n).ρ (fun _ => (searchExperiment (1/2) n).p)
          (searchLabels n) y k) →
        ∃ k, best (searchExperiment (1/2) n).ρ (fun _ => (searchExperiment (1/2) n).p)
            (searchLabels n) y k ∧
          (searchExperiment (1/2) n).tight (C*(searchRows (1/2) n).e) p
            ((searchExperiment (1/2) n).ρ k) y} = 0 := by
  filter_upwards [search_row hp le_rfl,search_segment,
    tendsto_natCast_atTop_atTop.eventually (fixed_pair_cost C)] with n h hs ht
  rw [search_law,show (searchRows (1/2) n).e = oracleScale n from segment_rate hs.zero]
  refine unsupported fun y hy hc => ?_
  obtain ⟨h₁,_,h₃⟩ := h y hy
  obtain ⟨k,hk,hx⟩ := hc ⟨_,(h₁ _ _).mpr rfl⟩
  rw [(h₁ _ k).mp hk] at hx
  exact h₃ _ ht hx

end Empirical

end NonparametricBayes.SieveCoverage
