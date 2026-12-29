/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.CensoredLaws

/-! # The hazard representation with fixed jump times
GV (2017), Section 13.4, pp. 406–411. The negative log survival function has jumps at finitely many given times, and at the points of a Poisson process. If the given times are different, and the intensity has no mass at a fixed time, then all jump times are different almost surely. Thus the hazard representation of the survival function holds at every time almost surely, if the expected number of failures before this time is finite.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.FixedHazards
open FinitePoisson HazardSums PoissonHazards

variable {Y : Type*} [MeasurableSpace Y] {a : ℝ × Y → ℝ≥0∞}

theorem points_append_eq {X : Type*} [MeasurableSpace X] {m k : ℕ} (y : Fin m → X) (z : Fin k → X) :
    points (Fin.append y z) = points y+points z := by
  simp only [points,Fin.sum_univ_add,Fin.append_left,Fin.append_right]

/-- The event that the hazard representation holds after the addition of fixed points. -/
theorem measurableSet_setOf_eq_failures (ha : Measurable a) {m : ℕ} (y : Fin m → ℝ × Y) (t : ℝ) :
    MeasurableSet
      {N : Measure (ℝ × Y) | failures a (points y+selfKernel N) t+expNeg
        (through a (points y+selfKernel N) t) = 1} := by
  let κ : Kernel (Measure (ℝ × Y)) (ℝ × Y) := Kernel.const _ (points y)+selfKernel
  have : SFinite (points y) := by unfold points; infer_instance
  have : IsSFiniteKernel κ := inferInstanceAs (IsSFiniteKernel (Kernel.const _ (points y)+selfKernel))
  have hκ (N : Measure (ℝ × Y)) : κ N = points y+selfKernel N := rfl
  have h₁ : Measurable fun q : (Measure (ℝ × Y) × (ℝ × Y)) × (ℝ × Y) => {z : ℝ × Y | z.1 < q.1.2.1}.indicator a q.2 :=
    Measurable.ite (measurableSet_lt measurable_snd.fst measurable_fst.snd.fst) (ha.comp measurable_snd) measurable_const
  have h₂ : Measurable fun q : Measure (ℝ × Y) × (ℝ × Y) => before a (κ q.1) q.2.1 := h₁.lintegral_kernel_prod_right' (κ := κ.comap Prod.fst measurable_fst)
  have h₃ : Measurable fun q : Measure (ℝ × Y) × (ℝ × Y) => {z : ℝ × Y | z.1 ≤ t}.indicator (fun z => expNeg (before a (κ q.1) z.1)*chance a z) q.2 :=
    Measurable.ite (measurableSet_le measurable_snd.fst measurable_const) ((measurable_expNeg.comp h₂).mul ((measurable_chance ha).comp measurable_snd)) measurable_const
  have h₄ : Measurable fun q : Measure (ℝ × Y) × (ℝ × Y) => {z : ℝ × Y | z.1 ≤ t}.indicator a q.2 := (ha.indicator (measurableSet_upto t)).comp measurable_snd
  have h₅ : Measurable fun N : Measure (ℝ × Y) => failures a (κ N) t+expNeg (through a (κ N) t) := h₃.lintegral_kernel_prod_right'.add (measurable_expNeg.comp h₄.lintegral_kernel_prod_right')
  exact h₅ (measurableSet_singleton 1)

/-- Independent points avoid finitely many given times. -/
theorem ae_avoid_times_ne (μ : Measure (ℝ × Y)) [IsFiniteMeasure μ]
    (h : ∀ x : ℝ, μ {z | z.1 = x} = 0) {m : ℕ} (τ : Fin m → ℝ) (k : ℕ) :
      ∀ᵐ y ∂(Measure.pi fun _ : Fin k => μ), ∀ i j, τ j ≠ (y i).1 := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  refine (Measure.quasiMeasurePreserving_eval (fun _ : Fin k => μ) i).ae (p := fun z : ℝ × Y => τ j ≠ z.1) ?_
  exact (measure_eq_zero_iff_ae_notMem.mp (h (τ j))).mono fun z hz h' => hz h'.symm

/-- The hazard representation with fixed jump times, for a finite intensity. -/
theorem ae_law_eq_one (ha : Measurable a) (μ : Measure (ℝ × Y)) [IsFiniteMeasure μ]
    (h : ∀ x : ℝ, μ {z | z.1 = x} = 0) {m : ℕ} (y : Fin m → ℝ × Y)
      (hy : Function.Injective fun i => (y i).1) (t : ℝ) :
    ∀ᵐ N ∂FinitePoisson.law μ, failures a (points y+N) t+expNeg (through a (points y+N) t) = 1 := by
  have h₁ : ∀ᵐ N ∂FinitePoisson.law μ, failures a (points y+selfKernel N) t+expNeg (through a (points y+selfKernel N) t) = 1 := by
    refine (Measure.ae_sum_iff' (measurableSet_setOf_eq_failures ha y t)).mpr fun k =>
        Measure.ae_smul_measure ?_ _
    refine (ae_map_iff (measurable_points k).aemeasurable
        (measurableSet_setOf_eq_failures ha y t)).mpr ?_
    filter_upwards [ae_fst_injective μ h k,ae_avoid_times_ne μ h (fun i => (y i).1) k] with z hz hz'
    have h₂ : points z univ < ⊤ := by
      rw [← setLIntegral_one,setLIntegral_univ,lintegral_points z measurable_const]
      simp
    change failures a (points y+selfKernel (points z)) t+expNeg (through a (points y+selfKernel (points z)) t) = 1
    rw [selfKernel_apply h₂,← points_append_eq]
    refine finite_identity_eq_one ha _ (fun i j => ?_) t
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.append_left]
      exact fun h => congrArg _ (hy h)
    · simp only [Fin.append_left,Fin.append_right]
      exact fun h => (hz' j i h).elim
    · simp only [Fin.append_left,Fin.append_right]
      exact fun h => (hz' i j h.symm).elim
    · simp only [Fin.append_right]
      exact fun h => congrArg _ (hz h)
  filter_upwards [h₁,ae_ae_finite_lt μ] with N hN hN'
  rwa [selfKernel_apply hN'] at hN

/-- The hazard representation with fixed jump times, for an s-finite intensity. -/
theorem ae_ae_identity_eq_one (ha : Measurable a) (ν : Measure (ℝ × Y)) [SFinite ν]
    (h : ∀ x : ℝ, ν {z | z.1 = x} = 0) {m : ℕ} (y : Fin m → ℝ × Y)
      (hy : Function.Injective fun i => (y i).1) (t : ℝ)
        (hf : ∫⁻ z, {z : ℝ × Y | z.1 ≤ t}.indicator (chance a) z ∂ν ≠ ⊤) :
    ∀ᵐ ω ∂PoissonProcess.parts ν, failures a (points y+Measure.sum ω) t+expNeg (through a (points y+Measure.sum ω) t) = 1 := by
  have h₁ (n : ℕ) : ∀ᵐ ω ∂PoissonProcess.parts ν, failures a (points y+∑ i ∈ Finset.range n, ω i) t+expNeg (through a (points y+∑ i ∈ Finset.range n, ω i) t) = 1 := by
    have hm : Measurable fun ω : ℕ → Measure (ℝ × Y) => ∑ i ∈ Finset.range n, ω i := Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i
    have h₀ : ∀ᵐ N ∂(PoissonProcess.parts ν).map (fun ω => ∑ i ∈ Finset.range n, ω i), failures a (points y+N) t+expNeg (through a (points y+N) t) = 1 := by
      rw [law_range]
      refine ae_law_eq_one ha _ (fun x => ?_) y hy t
      rw [sum_apply]
      exact Finset.sum_eq_zero fun i _ => (sfiniteSeq_le ν i).absolutelyContinuous (h x)
    exact ae_of_ae_map hm.aemeasurable h₀
  have hp : Measurable ({z : ℝ × Y | z.1 ≤ t}.indicator (chance a)) := (measurable_chance ha).indicator (measurableSet_upto t)
  have h₂ : ∀ᵐ ω ∂PoissonProcess.parts ν, ∫⁻ z, {z : ℝ × Y | z.1 ≤ t}.indicator (chance a) z ∂Measure.sum ω < ⊤ := by
    have h₃ : Measurable fun ω : ℕ → Measure (ℝ × Y) => ∫⁻ z, {z : ℝ × Y | z.1 ≤ t}.indicator (chance a) z ∂Measure.sum ω := (Measure.measurable_lintegral hp).comp PoissonProcess.measurable_sum
    refine ae_lt_top h₃ ?_
    have h₄ :=
        PoissonProcess.lintegral_parts_eq_lintegral_law ν
          (F := fun p => {z : ℝ × Y | z.1 ≤ t}.indicator (chance a) p.1) (hp.comp measurable_fst)
    rw [h₄]
    have h₅ : ∫⁻ _ : Measure (ℝ × Y), (∫⁻ z, {z : ℝ × Y | z.1 ≤ t}.indicator (chance a) z ∂ν) ∂PoissonProcess.law ν = ∫⁻ z, {z : ℝ × Y | z.1 ≤ t}.indicator (chance a) z ∂ν := by rw [lintegral_const,measure_univ,mul_one]
    exact ne_of_eq_of_ne h₅ hf
  filter_upwards [ae_all_iff.mpr h₁,ae_all_iff.mpr (PoissonProcess.ae_part_lt ν),h₂] with ω h₃ h₄ h₅
  -- the fixed points are the first part of the sum
  let ω' (n : ℕ) : Measure (ℝ × Y) := Nat.casesOn n (points y) ω
  have e₁ (n : ℕ) : ∑ i ∈ Finset.range (n+1), ω' i = points y+∑ i ∈ Finset.range n, ω i := by
    rw [Finset.sum_range_succ',add_comm]
    rfl
  have e₂ : Measure.sum ω' = points y+Measure.sum ω := by
    refine Measure.ext fun A hA => ?_
    rw [Measure.sum_apply _ hA,add_apply,Measure.sum_apply _ hA,tsum_eq_zero_add' CompleteLattice.summable]
    rfl
  have hy' : points y univ < ⊤ := by
    rw [← setLIntegral_one,setLIntegral_univ,lintegral_points y measurable_const]
    simp
  rw [← e₂]
  refine sum_eq_one ha (fun n => ?_) t (fun n => ?_) ?_
  · cases n with
    | zero => exact hy'
    | succ n => exact h₄ n
  · cases n with
    | zero => simp [failures,through,expNeg_zero]
    | succ n =>
      rw [e₁]
      exact h₃ n
  · rw [e₂,lintegral_add_measure,lintegral_points y hp]
    refine ENNReal.add_ne_top.mpr ⟨(ENNReal.sum_lt_top.mpr fun j _ => ?_).ne,h₅.ne⟩
    exact lt_of_le_of_lt (indicator_le (fun z _ => chance_le_one z) _) ENNReal.one_lt_top

end NonparametricBayes.FixedHazards
