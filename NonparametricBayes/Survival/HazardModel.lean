/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.HazardKernel
public import NonparametricBayes.Survival.CountableJumps

/-! # Existence of the survival model
GV (2017), Section 13.4, pp. 406–409, and (13.27), p. 423. For almost every random measure N under the prior, the kernel of survival laws has the survival function exp(-e A(t)), where A(t) is the sum of the jump sizes up to time t and e is a multiplier. The multiplier can depend on a parameter and on covariates.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes.HazardModel
open FinitePoisson HazardSums CensoredLaws PoissonPicks SurvivalWeights SurvivalPosterior HazardKernel KnownJumps CountableJumps

variable {J Y : Type*} [MeasurableSpace Y] {τ : J → ℝ}

theorem lintegral_tail_add {K : Finset J} (s : J → Y) (N : Measure (ℝ × Y)) {f : ℝ × Y → ℝ≥0∞} (hf : Measurable f) (h : ∀ j ∉ K, f (τ j,s j) = 0) : ∫⁻ z, f z ∂(tail τ K s+N) = ∫⁻ z, f z ∂N := by
  rw [lintegral_add_measure,lintegral_tail_zero τ s hf h,zero_add]

theorem before_tail_eq {K : Finset J} {c : ℝ} (hK : ∀ j ∉ K, c < τ j) (s : J → Y) {b : ℝ × Y → ℝ≥0∞}
    (hb : Measurable b) {t : ℝ} (ht : t ≤ c) (N : Measure (ℝ × Y)) : before b (tail τ K s+N) t =
      before b N t := by
  refine lintegral_tail_add s N (hb.indicator (measurableSet_lt measurable_fst measurable_const)) fun j hj => ?_
  have h : (τ j,s j) ∉ {z : ℝ × Y | z.1 < t} := not_lt.mpr (ht.trans (hK j hj).le)
  exact indicator_of_notMem h b

/-- Points after time c do not change the failure masses up to time c. -/
theorem failures_tail_eq [Countable J] {K : Finset J} {c : ℝ} (hK : ∀ j ∉ K, c < τ j) (s : J → Y)
    {b : ℝ × Y → ℝ≥0∞} (hb : Measurable b) {t : ℝ} (ht : t ≤ c) (N : Measure (ℝ × Y)) [SFinite N] :
      failures b (tail τ K s+N) t = failures b N t := by
  have h₁ (z : ℝ × Y) : {z : ℝ × Y | z.1 ≤ t}.indicator (rate b (tail τ K s+N)) z = {z : ℝ × Y | z.1 ≤ t}.indicator (rate b N) z := by
    by_cases hz : z ∈ {z : ℝ × Y | z.1 ≤ t}
    · rw [indicator_of_mem hz,indicator_of_mem hz,rate,rate,before_tail_eq hK s hb (le_trans hz ht)]
    · rw [indicator_of_notMem hz,indicator_of_notMem hz]
  refine (lintegral_congr h₁).trans (lintegral_tail_add s N ((measurable_rate hb N).indicator (measurableSet_upto t)) fun j hj => ?_)
  have h : (τ j,s j) ∉ {z : ℝ × Y | z.1 ≤ t} := not_le.mpr (lt_of_le_of_lt ht (hK j hj))
  exact indicator_of_notMem h _

variable [Countable J] {b : ℝ × Y → ℝ≥0∞} (hb : Measurable b) (ν : Measure (ℝ × Y)) [SFinite ν]

omit [Countable J] in
include hb in
/-- The failure masses in all time slices are finite. -/
theorem ae_tame (hl : LocallyFinite τ) (hf : ∀ t : ℝ, ∫⁻ z, {z : ℝ × Y | z.1 ≤ t}.indicator (chance b) z ∂ν ≠ ⊤) (s : J → Y) : ∀ᵐ N ∂PoissonProcess.law ν, Tame b (jumps τ s+N) := by
  refine ae_all_iff.mpr fun j => ?_
  have hK : ∀ k ∉ (hl j).toFinset, (j : ℝ) < τ k := fun k hk => not_le.mp fun h => hk ((hl j).mem_toFinset.mpr h)
  filter_upwards
      [ae_size_total_lt ν hb (hf j) fun k =>
        (τ (pick (hl j).toFinset k),s (pick (hl j).toFinset k))] with N hN
  refine lt_of_le_of_lt (lintegral_mono fun z => (slice_le (a := b) j z).trans (coe_hazard (j : ℝ) z).ge) ?_
  rw [jumps_eq τ (hl j).toFinset s,add_assoc,lintegral_tail_add s _ (measurable_hazard hb j).coe_nnreal_ennreal fun k hk => ?_]
  · exact hN
  · have h : (τ k,s k) ∉ {z : ℝ × Y | z.1 ≤ (j : ℝ)} := not_le.mpr (hK k hk)
    rw [coe_hazard]
    exact indicator_of_notMem h _

include hb in
/-- The failure masses up to time t and the survival probability at time t add up to one. -/
theorem ae_failures_add_expNeg_eq_one (hν : ∀ x : ℝ, ν {z | z.1 = x} = 0)
    (hτ : Function.Injective τ) (hl : LocallyFinite τ) {t : ℝ}
      (hf : ∫⁻ z, {z : ℝ × Y | z.1 ≤ t}.indicator (chance b) z ∂ν ≠ ⊤) (s : J → Y) :
    ∀ᵐ ω ∂PoissonProcess.parts ν, failures b (jumps τ s+Measure.sum ω) t+expNeg (through b (jumps τ s+Measure.sum ω) t) = 1 := by
  have hK : ∀ k ∉ (hl t).toFinset, t < τ k := fun k hk => not_le.mp fun h => hk ((hl t).mem_toFinset.mpr h)
  have hy : Function.Injective fun k => τ (pick (hl t).toFinset k) := hτ.comp (pick_injective _)
  filter_upwards
      [FixedHazards.ae_ae_identity_eq_one hb ν hν
        (fun k => (τ (pick (hl t).toFinset k),s (pick (hl t).toFinset k))) hy t hf,ae_all_iff.mpr
          (PoissonProcess.ae_part_lt ν)] with ω h₁ h₂
  have (j : ℕ) : IsFiniteMeasure (ω j) := ⟨h₂ j⟩
  have : SFinite (points fun k => (τ (pick (hl t).toFinset k),s (pick (hl t).toFinset k))) := by unfold points; infer_instance
  rw [jumps_eq τ (hl t).toFinset s,add_assoc,failures_tail_eq hK s hb le_rfl,
      through_tail_eq τ hK s hb le_rfl]
  exact h₁

section Model
variable {Θ : Type*} [MeasurableSpace Θ] {n : ℕ} {e : Fin n → Θ → ℝ≥0} (he : ∀ i, Measurable (e i))

/-- The law of survival time i, given the parameter and the random measure. -/
def survival (i : Fin n) : Kernel (Θ × Measure (ℝ × Y)) EReal := (hazardLaw hb).comap (fun p => (e i p.1,p.2)) (((he i).comp measurable_fst).prodMk measurable_snd)

instance (i : Fin n) : IsMarkovKernel (survival hb he i) := by unfold survival; infer_instance

omit [Countable J] [SFinite ν] in
theorem lintegral_indicator_ne_top
    (hf : ∀ t : ℝ, ∫⁻ z, {z : ℝ × Y | z.1 ≤ t}.indicator (chance b) z ∂ν ≠ ⊤) (r : ℝ≥0) (t : ℝ) :
      ∫⁻ z, {z : ℝ × Y | z.1 ≤ t}.indicator (chance (scaled r b)) z ∂ν ≠ ⊤ := by
  have h₁ (z : ℝ × Y) : {z : ℝ × Y | z.1 ≤ t}.indicator (chance (scaled r b)) z ≤ (⌈r⌉₊ : ℝ≥0∞)*{z : ℝ × Y | z.1 ≤ t}.indicator (chance b) z := by
    by_cases hz : z ∈ {z : ℝ × Y | z.1 ≤ t}
    · rw [indicator_of_mem hz,indicator_of_mem hz]
      exact chance_scaled_le r z
    · rw [indicator_of_notMem hz]
      exact zero_le
  refine ne_top_of_le_ne_top ?_ (lintegral_mono h₁)
  rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hf t)

/-- The survival laws satisfy the model almost surely under the prior. -/
theorem isModel (hν : ∀ x : ℝ, ν {z | z.1 = x} = 0) (hτ : Function.Injective τ) (hl : LocallyFinite τ) (hf : ∀ t : ℝ, ∫⁻ z, {z : ℝ × Y | z.1 ≤ t}.indicator (chance b) z ∂ν ≠ ⊤)
    (Pi : Measure Θ) [SFinite Pi] (B : J → Measure Y) [∀ j, IsProbabilityMeasure (B j)] (C : Fin n → ℝ) :
    IsModel (fun i q => scaled (e i q.1) b q.2) (CountableJumps.prior Pi τ B ν) (survival hb he) C := by
  intro i t _
  have m₁ : Measurable fun p : Θ × Measure (ℝ × Y) => expNeg (e i p.1*through b p.2 t) := by
    have h : Measurable fun p : Θ × Measure (ℝ × Y) => through b p.2 t := (Measure.measurable_lintegral (measurable_upto hb t)).comp measurable_snd
    exact measurable_expNeg.comp (((he i).comp measurable_fst).coe_nnreal_ennreal.mul h)
  have m₂ : MeasurableSet {p : Θ × Measure (ℝ × Y) | survival hb he i p (Ioi (t : EReal)) = expNeg (e i p.1*through b p.2 t)} := measurableSet_eq_fun ((survival hb he i).measurable_coe measurableSet_Ioi) m₁
  have h₀ (p : Θ × Measure (ℝ × Y)) : through (fun z => scaled (e i p.1) b z) p.2 t =
      e i p.1*through b p.2 t := through_scaled_eq hb (e i p.1) p.2 t
  simp only [h₀]
  refine (ae_map_iff (CountableJumps.measurable_total τ).aemeasurable m₂).mpr ?_
  have m₃ : MeasurableSet {q : Θ × (J → Y) × Measure (ℝ × Y) | survival hb he i (q.1,jumps τ q.2.1+q.2.2) (Ioi (t : EReal)) = expNeg (e i q.1*through b (jumps τ q.2.1+q.2.2) t)} := CountableJumps.measurable_total τ m₂
  refine (Measure.ae_prod_iff_ae_ae m₃).mpr (ae_of_all _ fun θ => ?_)
  have m₄ : MeasurableSet {q : (J → Y) × Measure (ℝ × Y) | survival hb he i (θ,jumps τ q.1+q.2) (Ioi (t : EReal)) = expNeg (e i θ*through b (jumps τ q.1+q.2) t)} := measurable_prodMk_left m₃
  refine (Measure.ae_prod_iff_ae_ae m₄).mpr (ae_of_all _ fun s => ?_)
  have m₅ : MeasurableSet {N : Measure (ℝ × Y) | survival hb he i (θ,jumps τ s+N) (Ioi (t : EReal)) = expNeg (e i θ*through b (jumps τ s+N) t)} := measurable_prodMk_left m₄
  refine (ae_map_iff PoissonProcess.measurable_sum.aemeasurable m₅).mpr ?_
  have hs := measurable_scaled hb (e i θ)
  filter_upwards
      [ae_of_ae_map PoissonProcess.measurable_sum.aemeasurable (ae_tame hb ν hl hf s),
        ae_failures_add_expNeg_eq_one hs ν hν hτ hl (lintegral_indicator_ne_top ν hf (e i θ) t)
          s,ae_all_iff.mpr fun k :
            ℕ => ae_failures_add_expNeg_eq_one hs ν hν hτ hl
              (lintegral_indicator_ne_top ν hf (e i θ) k) s] with ω h₁ h₂ h₃
  exact (measure_hazardLaw_Ioi_eq_expNeg hb h₁ h₃ h₂).trans
      (congrArg expNeg (through_scaled_eq hb _ _ t))

end Model

end NonparametricBayes.HazardModel
