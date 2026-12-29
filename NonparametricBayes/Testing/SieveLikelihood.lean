/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.EntropyRate
public import NonparametricBayes.Hellinger.MLE.Witness
public import NonparametricBayes.Hellinger.MLE.SieveRateUnconditional

/-! # Whole-sieve likelihood rates without an extra parametric floor
GV (2017), Theorem F.4 and (F.1), p. 561. Use the corrected Kaji
Theorem 8 through its unconditional whole-sieve implication. The direct
criterion only compares the sample likelihood with the truth.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes
open Hellinger.MLE
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {μ : Measure X} {Pr : Measure Ω} {Y : ℕ → Ω → X}
    {F : ℕ → Set (X → ℝ≥0)} {p : X → ℝ≥0} {f : ℕ → Ω → X → ℝ≥0}
    {δ : ℕ → ℝ}

/-- Sieve membership and the unpadded entropy bound remove the floor
even for approximate optimization and arbitrary deterministic comparators. -/
theorem oPStar_hdist_of_comparator {q : ℕ → X → ℝ≥0} {D M : ℝ}
    (h : MLEHypotheses μ Pr Y p F q f δ D M)
    (hp : ∀ n, p ∈ F n) (he : RawSieveCondition μ F δ) :
    OPStar Pr (fun n ω => hdist μ p (f n ω)) δ :=
  he.oPStar_hdist hp h.estimator_mem
    (sieveMLERateWholeSieve μ Pr Y p F q f δ D M h he.wholeSieveCondition_padded)

/-- The log-likelihood deficit relative to the truth need only be
bounded in outer probability at the squared target rate. -/
theorem oPStar_hdist_of_deficit [IsProbabilityMeasure Pr]
    (hm : ∀ i, Measurable (Y i)) (hi : iIndepFun Y Pr)
    (hl : ∀ i, Pr.map (Y i) = law μ p)
    (hF : ∀ n, ∀ q ∈ F n, IsProbDensity μ q)
    (hp : ∀ n, p ∈ F n) (hf : ∀ n ω, f n ω ∈ F n)
    (hd : ∀ n, 0 ≤ δ n) (he : RawSieveCondition μ F δ)
    (ho : OPStar Pr (fun n ω => logLikDeficit (sample Y n ω) p (f n ω))
      (fun n => δ n ^ 2)) :
    OPStar Pr (fun n ω => hdist μ p (f n ω)) δ := by
  have h₀ := hF 0 p (hp 0)
  have : IsProbabilityMeasure (law μ p) := isProbabilityMeasure_law h₀
  refine oPStar_hdist_of_comparator (Y := Y) (q := fun _ => p) (D := 0) (M := 0)
    ⟨inferInstance,h₀,hm,hi,hl,hF,hp,hf,hd,le_rfl,le_rfl,?_,?_,ho⟩ hp he
  · exact ⟨0,fun n _ => by simp⟩
  · exact ⟨0,fun n _ => by rw [tailLogMoment_self _ (by norm_num : (1:ℝ)<4)]; exact zero_le⟩

omit [MeasurableSpace X] in
theorem logLikDeficit_eq_zero {n : ℕ} {x : Fin n → X} {q : X → ℝ≥0}
    (h : likelihood x p ≤ likelihood x q) : logLikDeficit x p q = 0 := by
  unfold logLikDeficit
  split_ifs with hz hq
  · rfl
  · exact (hz (le_antisymm (h.trans_eq hq) zero_le)).elim
  apply ENNReal.ofReal_eq_zero.mpr
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (Real.log_le_log (by exact_mod_cast (pos_of_ne_zero hz))
      (by exact_mod_cast h))) (Nat.cast_nonneg _)

/-- GV F.4 for eventually positive rates. No selection measurability
or maximizer uniqueness is needed. Domination of the true sample
likelihood may hold on a different full-measure event at each n. -/
theorem sieveMLE_rate [IsProbabilityMeasure Pr]
    (hm : ∀ i, Measurable (Y i)) (hi : iIndepFun Y Pr)
    (hl : ∀ i, Pr.map (Y i) = law μ p)
    (hF : ∀ n, ∀ q ∈ F n, IsProbDensity μ q)
    (hp : ∀ n, p ∈ F n) (hf : ∀ n ω, f n ω ∈ F n)
    (hd : ∀ n, 0 ≤ δ n) (he : RawSieveCondition μ F δ)
    (ho : ∀ n, ∀ᵐ ω ∂Pr, likelihood (sample Y n ω) p ≤ likelihood (sample Y n ω) (f n ω)) :
    OPStar Pr (fun n ω => hdist μ p (f n ω)) δ := by
  refine oPStar_hdist_of_deficit hm hi hl hF hp hf hd he ?_
  intro ε _
  refine ⟨1,zero_lt_one,0,fun n _ => ?_⟩
  suffices Pr {ω | ENNReal.ofReal (1 * δ n ^ 2) <
      logLikDeficit (sample Y n ω) p (f n ω)} = 0 from this.le.trans zero_le
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [ho n] with ω hω
  simp [logLikDeficit_eq_zero hω]

end NonparametricBayes
