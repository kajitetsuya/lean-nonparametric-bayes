/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SegmentWitness

/-! # The printed tests and small masses for both examples
Rousseau and Szabó, arXiv:1609.05067v4, A2, A3, and Theorem 1, PDF pp. 8–11. `Family` asks for tests only against the part of each model law dominated by the truth, for nets of half-open shells, and for the small mass at one `γ`. For all large `n` the two examples of SegmentWitness satisfy the printed forms: tests under the full model law, nets of closed shells, and every `γ`. The last theorem applies the corrected Theorem 1 to the empirical example under a hyperprior that satisfies H. For all large `n` the exceptional regions there lie beyond the cutoff, so no label within it leaks.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical Topology
namespace NonparametricBayes.SieveCoverage

attribute [local instance] isProbabilityMeasure_openUniform

/-- The printed A2(ii) for a segment experiment, with the test that rejects off the set `T` of truth
data. The second error is under the full model law. -/
theorem testable_setOf_and_mem_taggedSieve {Y : Type} [MeasurableSpace Y] (κ : Point → Measure Y)
    {E : Set Point} {n b : ℝ}
    (hn : 1 ≤ n) (ho : origin ∉ E) {T : Set Y} (hT : MeasurableSet T) (h0 : κ origin Tᶜ = 0)
    {i : ℕ} (hi : 0 < i) (hs : ∀ x ∈ ordinarySieve E (i-1), κ (i-1,x) T = signal n (i-1) x) :
    ∀ y ∈ taggedSieve E i, Testable (κ origin) κ
      {z | z ∈ taggedSieve E i ∧ separation E n b y z ≤ 1/2*separation E n b y origin}
      (ENNReal.ofReal (exp (-(1/4*n*(separation E n b y origin)^2))))
      (ENNReal.ofReal (exp (-(1/4*n*(separation E n b y origin)^2)))) := by
  intro y hy
  obtain ⟨x,hx,rfl,_⟩ := exists_mem_ordinarySieve hy hi
  refine ⟨Tᶜ.indicator fun _ => 1,measurable_const.indicator hT.compl,
    fun y => indicator_le_self' (fun _ _ => zero_le) y,?_,?_⟩
  · rw [lintegral_indicator hT.compl,setLIntegral_const,h0,mul_zero]
    exact zero_le
  rintro z ⟨hz,hd⟩
  obtain ⟨t,ht,rfl,_⟩ := exists_mem_ordinarySieve hz hi
  rw [separation_symm E n b _ origin] at hd ⊢
  have he : (fun y : Y => 1-Tᶜ.indicator (fun _ => (1:ℝ≥0∞)) y) = T.indicator fun _ => 1 := by
    funext y
    by_cases h : y ∈ T <;> simp [h]
  rw [he,lintegral_indicator hT,setLIntegral_const,one_mul,hs t ht]
  refine (signal_le (b := b) ho hn hx ht (by linarith)).trans_eq ?_
  congr 3
  ring

/-- The hierarchical example satisfies the printed A2(ii), with `c₅ = 1/4` and `c₆ = 1/2`. -/
theorem eventually_testable_hyper_full_test (b : ℝ) : ∀ᶠ n : ℕ in atTop, ∀ i ∈ hyperLabels n,
    ∀ y ∈ taggedSieve (band n) i,
    Testable ((hyperExperiment b n).law origin) (hyperExperiment b n).law
      {z | z ∈ (hyperExperiment b n).S i ∧ (hyperExperiment b n).d y z ≤ 1/2*(hyperExperiment b n).d y origin}
      (ENNReal.ofReal (exp (-(1/4*n*((hyperExperiment b n).d y origin)^2))))
      (ENNReal.ofReal (exp (-(1/4*n*((hyperExperiment b n).d y origin)^2)))) := by
  filter_upwards [eventually_pos_and_eighteen_le_and_log_le,hyper_segment] with n ⟨h₀,h₁,h₂⟩ hs i hi
  have hn : 1 ≤ (n:ℝ) := by linarith
  have hk : hyperKernel n = binaryRow hn := by
    unfold hyperKernel
    congr!
    exact size_eq h₀
  have hl (z) : (hyperExperiment b n).law z = binaryRow hn z := by
    rw [← hk]; exact withDensity_count_eq (hyperKernel n) z
  have h3 := Finset.mem_Icc.mp hi
  refine testable_setOf_and_mem_taggedSieve (T := ({true} : Set Bool)) (hyperExperiment b n).law hn
      (hs.first 0)
    (MeasurableSet.of_discrete (α := Bool)) ?_ h3.1 ?_
  · refine (congrArg (fun m : Measure Bool => m _) (hl origin)).trans ?_
    rw [binaryRow_origin_eq_dirac_true]
    change (Measure.dirac true : Measure Bool) ({true}ᶜ : Set Bool) = 0
    simp
  · intro x _
    exact (congrArg (fun m : Measure Bool => m _) (hl (i-1,x))).trans
        (binary_accept_eq hn (by omega) x)

/-- The empirical example satisfies the printed A2(ii), with `c₅ = 1/4` and `c₆ = 1/2`. -/
theorem eventually_testable_search_full_test (b : ℝ) : ∀ᶠ n : ℕ in atTop, ∀ i ∈ searchLabels n,
    ∀ y ∈ taggedSieve (zone (size n)) i,
    Testable ((searchExperiment b n).law origin) (searchExperiment b n).law
      {z | z ∈ (searchExperiment b n).S i ∧
        (searchExperiment b n).d y z ≤ 1/2*(searchExperiment b n).d y origin}
      (ENNReal.ofReal (exp (-(1/4*n*((searchExperiment b n).d y origin)^2))))
      (ENNReal.ofReal (exp (-(1/4*n*((searchExperiment b n).d y origin)^2)))) := by
  filter_upwards [eventually_pos_and_eighteen_le_and_log_le,search_segment] with n ⟨h₀,h₁,h₂⟩ hs i
      hi
  have hn : 1 ≤ (n:ℝ) := by linarith
  have hz := zero_notMem_tokens (size_pos n)
  have h3 := Finset.mem_Icc.mp hi
  have hp := isProbabilityMeasure_tokenPrior (tokens_nonempty (size_pos n))
  refine testable_setOf_and_mem_taggedSieve (T := (tokens (size n) : Set ℕ))
      (searchExperiment b n).law hn (hs.first 0)
    (MeasurableSet.of_discrete (α := ℕ)) ?_ h3.1 ?_
  · refine (congrArg (fun m : Measure ℕ => m _) law_eq_tokenPrior).trans ?_
    exact (prob_compl_eq_zero_iff (Finset.measurableSet _)).mpr (token_support (tokens_nonempty (size_pos n)))
  · intro x hx
    refine (congrArg (fun m : Measure ℕ => m _)
        (withDensity_count_eq (searchKernel n) (i-1,x))).trans ?_
    refine (measure_searchRow_coe_eq_signal (size_ge n) (tokens_nonempty (size_pos n)) hz hx).trans
        (by rw [size_eq h₀])

/-- The closed shell of A2(iii) has a net of nine balls of a quarter of its radius. -/
theorem segment_shell {Y : Type*} [MeasurableSpace Y] {E : Set Point} {n : ℝ} {P : Measure Y}
    {w : Y → Point → ℝ≥0∞} {I : Finset ℕ} (h : Segment E n P w I) (b : ℝ) {u : ℝ} (hu : 0 < u) :
    ∀ i ∈ I, ∃ F : Finset Point, F.card ≤ 9 ∧
      StrictNet {z | z ∈ taggedSieve E i ∧ separation E n b z origin ∈ Icc u (2*u)}
        (separation E n b) (u/4) F := by
  intro i hi
  refine exists_quarter_bins hu (project E n b) _ ?_
  rintro z ⟨hz,hd⟩
  obtain ⟨x,hx,rfl,_⟩ := exists_mem_ordinarySieve hz (h.labels i hi).1
  have hq := mul_nonneg (zero_le_one.trans (stretch_ge h.size_gt.le (i-1))) hx.1.1
  rw [separation_symm,separation_eq (h.first 0) hx,abs_of_nonneg hq] at hd
  rwa [project_eq_stretch_mul hx]

/-- A3 at every `γ`, with `M₀ = 7+γ`. -/
theorem segment_le {Y : Type*} [MeasurableSpace Y] {E : Set Point} {n : ℝ} {P : Measure Y}
    {w : Y → Point → ℝ≥0∞} {I : Finset ℕ} (h : Segment E n P w I) (b : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    ∀ i ∈ I, (7+γ)*(1:ℕ) ≤ i → tagged (i-1) openUniform
      {z | z ∈ taggedSieve E i ∧ separation E n b z origin ≤ 1*√(i*(log n/n))} ≤
        ENNReal.ofReal (exp (-((1+1+1+γ)*log n))) := by
  intro i hi hk
  obtain ⟨h₁,h₂⟩ := h.labels i hi
  have hj : i-1+1 = i := by omega
  have hm : MeasurableSet {z | z ∈ taggedSieve E i ∧
      separation E n b z origin ≤ 1*√(i*(log n/n))} :=
    (measurableSet_taggedSieve h.exceptional_measurable i).inter
      (separation_measurable h.exceptional_measurable n b origin measurableSet_Iic)
  rw [tagged_apply _ hm]
  have ht := sieve_le (j := i-1) (γ := γ) (h.first 0) h.size_gt.le (by rwa [hj]) hγ
    (by rw [hj];simpa using hk) b
  refine (measure_mono ?_).trans (ht.trans_eq (by norm_num))
  rintro x ⟨hx,hd⟩
  refine ⟨hx.2,?_⟩
  rw [separation_symm,hj]
  simpa [mul_div_assoc] using hd

/-- The hierarchical example satisfies A3 at every `γ`. -/
theorem eventually_hyper_le (b : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) : ∀ᶠ n : ℕ in atTop, ∀ i ∈ hyperLabels n,
    (7+γ)*(1:ℕ) ≤ i → (hyperExperiment b n).ρ i {z | z ∈ (hyperExperiment b n).S i ∧
      (hyperExperiment b n).d z origin ≤ 1*√(i*(log n/n))} ≤ ENNReal.ofReal (exp (-((1+1+1+γ)*log n))) :=
  hyper_segment.mono fun _ h => segment_le h b hγ

/-- The empirical example satisfies A3 at every `γ`. -/
theorem eventually_search_le (b : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) : ∀ᶠ n : ℕ in atTop, ∀ i ∈ searchLabels n,
    (7+γ)*(1:ℕ) ≤ i → (searchExperiment b n).ρ i {z | z ∈ (searchExperiment b n).S i ∧
      (searchExperiment b n).d z origin ≤ 1*√(i*(log n/n))} ≤ ENNReal.ofReal (exp (-((1+1+1+γ)*log n))) :=
  search_segment.mono fun _ h => segment_le h b hγ

/-- The conclusion of Theorem 1 in its printed limit form is false for the hierarchical example with
the truth class `{origin}`. -/
theorem hierarchical_honesty_counterexample {p ε : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hε : ε ∈ Ioo (0:ℝ) 1) :
    ¬∃ L : ℝ, 0 ≤ L ∧ ENNReal.ofReal (1-ε) ≤ liminf (fun n : ℕ => ⨅ θ ∈ ({origin} : Set Point),
      (hyperExperiment 0 n).law θ
        {y | (hyperExperiment 0 n).covers n L p (mix hyperWeight (hyperExperiment 0 n).ρ) θ y}) atTop := by
  rintro ⟨L,hL,h⟩
  have hz : (fun n : ℕ => ⨅ θ ∈ ({origin} : Set Point), (hyperExperiment 0 n).law θ
      {y | (hyperExperiment 0 n).covers n L p (mix hyperWeight (hyperExperiment 0 n).ρ) θ y}) =ᶠ[atTop]
        fun _ => 0 := (eventually_hyper_uncovered_eq_zero hp hL).mono fun n hn => by
    simpa only [mem_singleton_iff,iInf_iInf_eq_left] using hn
  rw [liminf_congr hz,liminf_const] at h
  exact (ENNReal.ofReal_pos.mpr (by linarith [hε.2])).not_ge h

/-- A cutoff of order `log n` for the empirical example under a hyperprior. -/
def cutoffLabels (n : ℕ) := Finset.Icc 1 ⌊321*log n⌋₊

theorem cutoff_segment : ∀ᶠ n : ℕ in atTop, Segment (zone (size n)) n
    (Measure.count.withDensity fun y => atoms (searchKernel n) y origin)
      (truthRatio (atoms (searchKernel n)) origin) (cutoffLabels n) := by
  have hg : ∀ᶠ n : ℕ in atTop, 321*log n ≤ 2*(n:ℝ)^6 := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop 321)] with n hn
    have h1 := log_le_sub_one_of_pos (show (0:ℝ) < n by linarith)
    have h2 : (n:ℝ)^2 ≤ (n:ℝ)^6 := pow_le_pow_right₀ (by linarith) (by decide)
    nlinarith
  filter_upwards [search_segment,hg] with n h hg
  have hs : cutoffLabels n ⊆ searchLabels n := fun i hi => by
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hi
    refine Finset.mem_Icc.mpr ⟨h1,h2.trans ?_⟩
    have : (⌊321*log n⌋₊:ℝ) ≤ 2*(n:ℝ)^6 := (Nat.floor_le (by linarith [h.log_ge])).trans hg
    exact_mod_cast this
  exact { h with
    quiet := h.quiet.mono fun y hy i hi => hy i (hs hi)
    labels := fun i hi => h.labels i (hs hi)
    one_mem := Finset.mem_Icc.mpr ⟨le_rfl,Nat.le_floor (by push_cast;linarith [h.log_ge])⟩
    leakage := fun i hi => h.leakage i (hs hi) }

/-- The rows of the empirical example with that cutoff. -/
def cutoffRows (b : ℝ) := segmentRows Measure.count (fun n => atoms (searchKernel n))
  (fun _ => atoms_measurable _) (fun _ => lintegral_count_eq_one _) (fun n => zone (size n)) b
      cutoffLabels

/-- The corrected Theorem 1 applies to the empirical example under the geometric hyperprior, which
satisfies H with `c₁ = 1/32` and `c₂ = 1`. So its hypotheses are consistent. -/
theorem exists_geometric_covered (b : ℝ) {p η : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hη : 0 < η) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ n in atTop, (cutoffRows b n).P {y | (cutoffRows b n).x ∉
      region (weightedUpdate (mix hyperWeight (cutoffRows b n).ρ) (truthRatio (atoms (searchKernel n)) origin y)
        (mix hyperWeight (cutoffRows b n).ρ)) (cutoffRows b n).d ((cutoffRows b n).c y) p
        (L*√(log (cutoffRows b n).n))} ≤ ENNReal.ofReal η := by
  have hl : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hs := eventually_segment_scale_eq (b := b) (hp := fun _ => atoms_measurable _)
    (hm := fun _ => lintegral_count_eq_one _) cutoff_segment
  have hcard : ∀ᶠ n : ℕ in atTop, ((cutoffLabels n).card:ℝ) ≤ (n:ℝ)^(1:ℝ) := by
    have := (isLittleO_log_id_atTop.comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))).bound
      (show (0:ℝ) < 1/321 by norm_num)
    filter_upwards [this,cutoff_segment] with n h h2
    have hg := h2.log_ge
    rw [cutoffLabels,Nat.card_Icc,Nat.add_sub_cancel,rpow_one]
    refine (Nat.floor_le (by linarith)).trans ?_
    simp only [Function.comp,id,norm_eq_abs,abs_of_nonneg (show 0 ≤ log (n:ℝ) by linarith),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at h
    linarith
  have hreg : Regular atTop (cutoffRows b) := segment_regular cutoff_segment fun M => by
    filter_upwards [eventually_notMem_tokens M,eventually_gt_atTop 0] with n hn h₀ j hj x hx
    rw [size_eq h₀] at hx
    exact hn j hj hx.1
  have hpr (n) : IsProbabilityMeasure (mix hyperWeight (cutoffRows b n).ρ) :=
      isProbabilityMeasure_mix_weights tsum_hyperWeight_eq_one
  refine hierarchical_coverage_limit (c₂ := 1+1/2) (ω := fun _ => hyperWeight)
    (f := fun n => truthRatio (atoms (searchKernel n)) origin)
    (segment_family cutoff_segment hcard)
    (segment_polished cutoff_segment (R := 2) (τ := 1/2) (k₀ := 1) (J := 1) (by decide) (by norm_num)
      (by decide) le_rfl)
    hreg (by norm_num) (fun _ _ => rfl) (Eventually.of_forall fun _ => tsum_hyperWeight_eq_one) ?_
      ?_
    (fun n _ => mix hyperWeight (cutoffRows b n).ρ) (fun n _ => hpr n) (by norm_num) hp hη
  · have h :=
      eventually_oracle_weight_le (ω := fun _ : ℕ => hyperWeight) (K := fun _ => 1)
        (n := fun n : ℕ => (n:ℝ))
      (s := fun n : ℕ => log n) (c₂ := 1) (η := 1/2) success_pos (by norm_num) zero_le_one hl
      (Eventually.of_forall fun _ => (hyper_bounds (i := 1) (by decide)).1)
      (by filter_upwards [eventually_ge_atTop 1] with n hn
          exact ⟨by decide,by exact_mod_cast hn,by simp⟩)
    filter_upwards [h,hs] with n h1 h2
    rw [h2]; exact h1
  · have h :=
      eventually_add_tailCost_le (s := fun n : ℕ => log n) (m := fun n : ℕ => log n)
        (N := fun n => ⌊321*log n⌋₊)
      (A := 321) (D := 5) (c₁ := 1/32) (a := exp (1/32)) hl (by norm_num) (by norm_num) (by norm_num)
      ((hl.eventually (eventually_ge_atTop 0)).mono fun n h => by linarith)
      (Eventually.of_forall fun n => Nat.lt_floor_add_one _)
    filter_upwards [h,hs] with n h1 h2
    rw [h2]
    exact hyper_tail_le (hyperWeight_eq_zero (by simp)) (exp_pos _)
        (fun i hi => (hyper_bounds (by omega)).2)
      (by norm_num) h1

end NonparametricBayes.SieveCoverage
