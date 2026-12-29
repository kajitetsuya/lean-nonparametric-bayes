/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.ProcessLaw

/-! # Conjugacy for censored data
GV (2017), Theorem 13.15, p. 409, and Theorem 13.32, p. 424. Given the data and the parameter, the posterior law of the random measure is again the law of a sum of fixed jumps and a Poisson process. Each new failure time is a new fixed time, the laws of the marks are weighted by the likelihood, and the intensity is multiplied by the likelihood of survival.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes.SurvivalConjugacy
open FinitePoisson HazardSums WeightedKernels CensoredData CensoredPicks SurvivalWeights PoissonTilt PoissonKernels SurvivalDraw KnownJumps ProcessLaw

variable {J Θ Y : Type*} [Countable J] [MeasurableSpace Θ] [MeasurableSpace Y] {n : ℕ} {a : Fin n → Θ × (ℝ × Y) → ℝ≥0∞} (τ : J → ℝ)

/-- The observations with a new failure time. Of several observations with the same time only the first is listed. -/
abbrev New (d : Fin n → ℝ × Bool) := {i : Fin n // Fresh τ d i}

/-- The fixed times of the posterior. -/
def newTimes (d : Fin n → ℝ × Bool) : J ⊕ New τ d → ℝ := Sum.elim τ fun i => (d i).1

omit [Countable J] in
theorem newTimes_injective (hτ : Function.Injective τ) (d : Fin n → ℝ × Bool) : Function.Injective (newTimes τ d) := by
  refine hτ.sumElim (fun i j h => ?_) fun j i => i.2.2.1 j
  rcases lt_trichotomy i.1 j.1 with h₁ | h₁ | h₁
  · exact (j.2.2.2 i.1 h₁ ⟨i.2.1,h⟩).elim
  · exact Subtype.ext h₁
  · exact (i.2.2.2 j.1 h₁ ⟨j.2.1,h.symm⟩).elim

variable (B : J → Measure Y) [∀ j, IsProbabilityMeasure (B j)] (ρ : Kernel ℝ Y) [IsSFiniteKernel ρ] (y₀ : Y) (ν : Measure (ℝ × Y)) [SFinite ν] (ha : ∀ i, Measurable (a i))

/-- The posterior law of the mark at the failure time of observation i. -/
def newMark (i : Fin n) : Kernel (Input Θ n) Y := normalized (baseMark τ ρ y₀ Θ i) (measurable_freshWeight τ ha i) y₀

instance (i : Fin n) : IsMarkovKernel (newMark τ ρ y₀ ha i) := by unfold newMark; infer_instance

/-- The posterior laws of the marks at the fixed times. -/
def newLaws (p : Input Θ n) : J ⊕ New τ p.1 → Measure Y := Sum.elim (fun j => knownMark τ B y₀ ha j p) fun i => newMark τ ρ y₀ ha i p

instance (p : Input Θ n) (k : J ⊕ New τ p.1) : IsProbabilityMeasure (newLaws τ B ρ y₀ ha p k) := by
  cases k with
  | inl j => exact inferInstanceAs (IsProbabilityMeasure (knownMark τ B y₀ ha j p))
  | inr i => exact inferInstanceAs (IsProbabilityMeasure (newMark τ ρ y₀ ha i p))

omit [Countable J] in
theorem added_eq_jumps (d : Fin n → ℝ × Bool) (u : Fin n → Y) : added τ d u =
    jumps (fun i : New τ d => (d i).1) fun i => u i := by
  classical
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have h₁ (i : Fin n) : ∫⁻ z, f z ∂(if Fresh τ d i then Measure.dirac ((d i).1,u i) else 0) = if Fresh τ d i then f ((d i).1,u i) else 0 := by
    split_ifs
    · exact lintegral_dirac' _ hf
    · exact lintegral_zero_measure _
  rw [lintegral_jumps _ _ hf,tsum_fintype,added,lintegral_finsetSum_measure,Finset.sum_congr rfl fun i _ => h₁ i,← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun i => by simp only [Finset.mem_filter,Finset.mem_univ,true_and]) _

/-- The posterior law of the parameter and the random measure, for given data and parameter. -/
theorem draw_eq (p : Input Θ n) (h : exponent ν (fun z => riskSum a (p,z)) ≠ ⊤) :
    draw τ B ρ y₀ ν ha p = (Measure.dirac p.2).prod (processLaw (newTimes τ p.1) (newLaws τ B ρ y₀ ha p) (tilted ν fun z => riskSum a (p,z))) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have m₁ : Measurable fun N : Measure (ℝ × Y) => f (p.2,N) := hf.comp measurable_prodMk_left
  have m₂ (s : J → Y) : Measurable fun r : (Fin n → Y) × Measure (ℝ × Y) => f (p.2,jumps τ s+added τ p.1 r.1+r.2) := by
    have h₁ : Measurable fun r : (Fin n → Y) × Measure (ℝ × Y) => added τ p.1 r.1 := (measurable_addedMarks τ).comp (measurable_const.prodMk measurable_fst)
    exact m₁.comp ((measurable_const.add h₁).add measurable_snd)
  have (k : J ⊕ New τ p.1) : IsProbabilityMeasure (Sum.elim (fun j => knownMark τ B y₀ ha j p) (fun i : New τ p.1 => newMark τ ρ y₀ ha i p) k) := inferInstanceAs (IsProbabilityMeasure (newLaws τ B ρ y₀ ha p k))
  have h₂ :=
      lintegral_processLaw_eq_lintegral_infinitePi τ (fun j => knownMark τ B y₀ ha j p)
        (fun i : New τ p.1 => (p.1 i).1) (fun i => newMark τ ρ y₀ ha i p)
          (tilted ν fun z => riskSum a (p,z)) m₁
  rw [lintegral_draw τ B ρ y₀ ν ha p hf,lintegral_prod _ hf.aemeasurable,lintegral_dirac' _ hf.lintegral_prod_right']
  refine (lintegral_congr fun s => ?_).trans h₂.symm
  rw [freshDraw,Kernel.prod_apply,lintegral_prod _ (m₂ s).aemeasurable,tiltKernel_eq_law _ h]
  have m₃ : Measurable fun u : New τ p.1 → Y => ∫⁻ N, f (p.2,jumps τ s+jumps (fun i : New τ p.1 => (p.1 i).1) u+N) ∂PoissonProcess.law (tilted ν fun z => riskSum a (p,z)) := by
    have h₁ : Measurable fun r : (New τ p.1 → Y) × Measure (ℝ × Y) => f (p.2,jumps τ s+jumps (fun i : New τ p.1 => (p.1 i).1) r.1+r.2) := m₁.comp ((measurable_const.add ((measurable_jumps _).comp measurable_fst)).add measurable_snd)
    exact h₁.lintegral_prod_right'
  have h₃ : Measure.infinitePi (fun i : New τ p.1 => newMark τ ρ y₀ ha i p) = (Measure.pi fun i => newMark τ ρ y₀ ha i p).map fun (u : Fin n → Y) (i : New τ p.1) => u i := by
    rw [← Measure.infinitePi_eq_pi]
    exact (Measure.map_infinitePi_infinitePi_of_inj (P := fun i => newMark τ ρ y₀ ha i p) (f := fun i : New τ p.1 => (i : Fin n)) Subtype.val_injective).symm
  rw [h₃,lintegral_map m₃ (Measurable.of_eval fun i => measurable_pi_apply _)]
  simp only [added_eq_jumps]
  rfl

/-- The failure probability for a sum is at most the sum of the failure probabilities. -/
theorem chance_sum_le {I : Type*} (s : Finset I) (f : I → ℝ≥0∞) : 1-expNeg (∑ i ∈ s, f i) ≤ ∑ i ∈ s, (1-expNeg (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expNeg_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,expNeg_add]
    refine tsub_le_iff_right.mpr ?_
    have h₁ : 1-expNeg (f i)+expNeg (f i) = 1 := tsub_add_cancel_of_le (expNeg_le_one _)
    have h₂ : 1 ≤ ∑ i ∈ s, (1-expNeg (f i))+expNeg (∑ i ∈ s, f i) := tsub_le_iff_right.mp ih
    calc (1 : ℝ≥0∞) = 1-expNeg (f i)+expNeg (f i)*1 := by rw [mul_one,h₁]
      _ ≤ 1-expNeg (f i)+expNeg (f i)*(∑ i ∈ s, (1-expNeg (f i))+expNeg (∑ i ∈ s, f i)) := by gcongr
      _ = 1-expNeg (f i)+(expNeg (f i)*∑ i ∈ s, (1-expNeg (f i))+expNeg (f i)*expNeg (∑ i ∈ s, f i)) := by rw [mul_add]
      _ ≤ 1-expNeg (f i)+(1*∑ i ∈ s, (1-expNeg (f i))+expNeg (f i)*expNeg (∑ i ∈ s, f i)) := by gcongr; exact expNeg_le_one _
      _ = _ := by rw [one_mul,add_assoc]

omit [Countable J] [SFinite ν] in
/-- The exponent of the tilt is finite if the failure masses of the intensity are finite. -/
theorem exponent_ne_top (hb : ∀ i, Measurable (a i)) {θ : Θ}
    (hf : ∀ i, ∀ t : ℝ, ∫⁻ z, {z : ℝ × Y | z.1 ≤ t}.indicator (chance fun z => a i (θ,z)) z ∂ν ≠ ⊤)
      (d : Fin n → ℝ × Bool) : exponent ν (fun z => riskSum a ((d,θ),z)) ≠ ⊤ := by
  classical
  have h₁ (z : ℝ × Y) : 1-expNeg (riskSum a ((d,θ),z)) ≤ ∑ i, {z : ℝ × Y | z.1 ≤ (d i).1}.indicator (chance fun z => a i (θ,z)) z := by
    unfold riskSum
    refine (chance_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    unfold riskSize
    split_ifs with h
    · have h₂ : z ∈ {z : ℝ × Y | z.1 ≤ (d i).1} := h.elim le_of_lt fun h => h.1.le
      rw [indicator_of_mem h₂]
      exact le_rfl
    · rw [expNeg_zero,tsub_self]
      exact zero_le
  have hm (i : Fin n) : Measurable ({z : ℝ × Y | z.1 ≤ (d i).1}.indicator (chance fun z => a i (θ,z))) := (measurable_chance ((hb i).comp measurable_prodMk_left)).indicator (measurableSet_upto _)
  refine ne_top_of_le_ne_top ?_ (lintegral_mono h₁)
  rw [lintegral_finsetSum _ fun i _ => hm i]
  exact ENNReal.sum_ne_top.mpr fun i _ => hf i _

omit [∀ j, IsProbabilityMeasure (B j)] [IsSFiniteKernel ρ] [SFinite ν] in
/-- If the evidence is not zero, then no normalizing constant is zero. -/
theorem masses_ne_zero {p : Input Θ n} (h : KnownJumps.evidence τ B ρ y₀ ν a p ≠ 0) : (∀ j, knownMass τ B a j p ≠ 0) ∧ ∀ i, markMass τ ρ y₀ a i p ≠ 0 := by
  classical
  have h₁ : knownFactor τ B a p ≠ 0 := left_ne_zero_of_mul h
  have h₂ : freshEvidence τ ρ y₀ ν a p ≠ 0 := right_ne_zero_of_mul h
  refine ⟨fun j h₃ => h₁ ?_,fun i h₃ => right_ne_zero_of_mul h₂ (Finset.prod_eq_zero (Finset.mem_univ i) h₃)⟩
  refine le_antisymm ((iInf_le _ {j}).trans ?_) zero_le
  rw [Finset.prod_singleton,h₃]

end NonparametricBayes.SurvivalConjugacy
