/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.CoxPosterior
public import NonparametricBayes.Survival.SurvivalConjugacy
public import NonparametricBayes.Survival.HazardMarks

/-! # The explicit posterior in the proportional hazards model
GV (2017), Theorem 13.32, p. 424. Given the data and the parameter, the cumulative hazard function has the posterior law of an independent increment process. The intensity is multiplied by the product of (1-s)^(e_i) over the observations at risk. The jumps at the failure times have laws proportional to the product of 1-(1-s)^(e_i) over the failures and of (1-s)^(e_i) over the other observations at risk. The marginal density of the parameter is proportional to the product of exp(-ρ_n) and of the norming constants.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes.CoxFormulas
open FinitePoisson HazardSums WeightedKernels CensoredData SurvivalWeights PoissonTilt PoissonKernels SurvivalDraw KnownJumps ProcessLaw SurvivalConjugacy HazardMarks

/-- The probability measure with a density proportional to w with respect to μ. If the norming constant is zero or infinite, the value is a point mass. -/
def proportional {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (w : Y → ℝ≥0∞) (y₀ : Y) : Measure Y := by
  classical exact if ∫⁻ y, w y ∂μ ≠ 0 ∧ ∫⁻ y, w y ∂μ ≠ ⊤ then (∫⁻ y, w y ∂μ)⁻¹ • μ.withDensity w else Measure.dirac y₀

theorem normalized_eq {T Y : Type*} [MeasurableSpace T] [MeasurableSpace Y] {κ : Kernel T Y} [IsSFiniteKernel κ] {g : T × Y → ℝ≥0∞} (hg : Measurable g) (y₀ : Y) (p : T) : normalized κ hg y₀ p = proportional (κ p) (fun y => g (p,y)) y₀ := by
  classical
  by_cases h : ∫⁻ y, g (p,y) ∂κ p ≠ 0 ∧ ∫⁻ y, g (p,y) ∂κ p ≠ ⊤
  · rw [normalized_of_eq hg y₀ h.1 h.2,proportional,ite_eq_left h]
    rfl
  · rw [proportional,ite_eq_right h]
    exact piecewise_eq_of_notMem {θ | mass κ g θ ≠ 0 ∧ mass κ g θ ≠ ⊤} (fun θ => (mass κ g θ)⁻¹ • (κ θ).withDensity fun y => g (θ,y)) (fun _ => Measure.dirac y₀) h

instance {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (w : Y → ℝ≥0∞) (y₀ : Y) : IsProbabilityMeasure (proportional μ w y₀) := by
  classical
  by_cases h : ∫⁻ y, w y ∂μ ≠ 0 ∧ ∫⁻ y, w y ∂μ ≠ ⊤
  · rw [proportional,ite_eq_left h]
    refine ⟨?_⟩
    rw [smul_apply,withDensity_apply _ .univ,Measure.restrict_univ,smul_eq_mul]
    exact ENNReal.inv_mul_cancel h.1 h.2
  · rw [proportional,ite_eq_right h]
    infer_instance

theorem process_congr {K Y : Type*} [MeasurableSpace Y] (σ : K → ℝ) {D D' : K → Measure Y} [∀ k, IsProbabilityMeasure (D k)] [∀ k, IsProbabilityMeasure (D' k)] (h : D = D') {μ μ' : Measure (ℝ × Y)} [SFinite μ] [SFinite μ'] (h' : μ = μ') : processLaw σ D μ = processLaw σ D' μ' := by
  subst h h'
  rfl

theorem proportional_congr {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {w w' : Y → ℝ≥0∞} (h : w =ᵐ[μ] w') (y₀ : Y) : proportional μ w y₀ = proportional μ w' y₀ := by
  classical
  unfold proportional
  rw [lintegral_congr_ae h,withDensity_congr_ae h]

variable {Θ : Type*} [MeasurableSpace Θ] {n : ℕ} (e : Fin n → Θ → ℝ≥0)

open Classical in
/-- The product of (1-s)^(e_i) over the observations at risk after time x. -/
def survivalWeight (d : Fin n → ℝ × Bool) (θ : Θ) (z : ℝ × ℝ) : ℝ := ∏ i, if AtRisk (d i) z.1 then (1-z.2)^(e i θ : ℝ) else 1

open Classical in
/-- The product of 1-(1-s)^(e_i) over the failures at time x and of (1-s)^(e_i) over the other observations at risk. -/
def jumpWeight (d : Fin n → ℝ × Bool) (θ : Θ) (z : ℝ × ℝ) : ℝ := (∏ i, if (d i).2 = true ∧ (d i).1 = z.1 then 1-(1-z.2)^(e i θ : ℝ) else 1)*survivalWeight e d θ z

variable {J : Type*} [Countable J] (τ : J → ℝ) (B : J → Measure ℝ) [∀ j, IsProbabilityMeasure (B j)] (ρ : Kernel ℝ ℝ) [IsSFiniteKernel ρ] (y₀ : ℝ) (ν : Measure (ℝ × ℝ)) [SFinite ν]

/-- The posterior laws of the jumps: at the fixed times of the prior, and at the new failure times. -/
def jumpLaws (d : Fin n → ℝ × Bool) (θ : Θ) : J ⊕ New τ d → Measure ℝ :=
  Sum.elim (fun j => proportional (B j) (fun s => ENNReal.ofReal (jumpWeight e d θ (τ j,s))) y₀) fun i => proportional (ρ (d i).1) (fun s => ENNReal.ofReal (jumpWeight e d θ ((d i).1,s))) y₀

instance (d : Fin n → ℝ × Bool) (θ : Θ) (k : J ⊕ New τ d) : IsProbabilityMeasure (jumpLaws e τ B ρ y₀ d θ k) := by
  cases k <;> exact inferInstanceAs (IsProbabilityMeasure (proportional _ _ _))

variable (he : ∀ i, Measurable (e i))

include he in
omit [Countable J] in
theorem measurable_scaledJump (i : Fin n) : Measurable (scaledJump e i) := ((he i).comp measurable_fst).coe_nnreal_ennreal.mul (measurable_logJump.comp measurable_snd)

theorem newLaws_eq (hB : ∀ j, ∀ᵐ s ∂B j, s ∈ Icc (0 : ℝ) 1) (hρ : ∀ x, ∀ᵐ s ∂ρ x, s ∈ Icc (0 : ℝ) 1) (d : Fin n → ℝ × Bool) (θ : Θ) : newLaws τ B ρ y₀ (measurable_scaledJump e he) (d,θ) = jumpLaws e τ B ρ y₀ d θ := by
  classical
  funext k
  cases k with
  | inl j =>
    refine (normalized_eq _ y₀ (d,θ)).trans (proportional_congr ((hB j).mono fun s hs => ?_) y₀)
    exact weight_eq e d θ (z := (τ j,s)) hs
  | inr i =>
    refine (normalized_eq _ y₀ (d,θ)).trans ?_
    rw [baseMark_eq_fst τ ρ y₀ i.2]
    refine proportional_congr ((hρ (d i).1).mono fun s hs => ?_) y₀
    exact (ite_eq_left (c := Fresh τ d i) i.2).trans (weight_eq e d θ (z := ((d i).1,s)) hs)

omit [MeasurableSpace Θ] [SFinite ν] in
theorem tilted_eq (hν : ∀ᵐ z ∂ν, z.2 ∈ Icc (0 : ℝ) 1) (d : Fin n → ℝ × Bool) (θ : Θ) : tilted ν (fun z => riskSum (scaledJump e) ((d,θ),z)) = ν.withDensity fun z => ENNReal.ofReal (survivalWeight e d θ z) :=
  withDensity_congr_ae (hν.mono fun _ hz => tilt_eq e d θ hz)

/-- The posterior law of the cumulative hazard process, for given data and parameter. -/
theorem draw_eq_prod_dirac (hB : ∀ j, ∀ᵐ s ∂B j, s ∈ Icc (0 : ℝ) 1)
    (hρ : ∀ x, ∀ᵐ s ∂ρ x, s ∈ Icc (0 : ℝ) 1) (hν : ∀ᵐ z ∂ν, z.2 ∈ Icc (0 : ℝ) 1)
      (hf : ∀ t : ℝ, ∫⁻ z, {z : ℝ × ℝ | z.1 ≤ t}.indicator (chance logJump) z ∂ν ≠ ⊤)
    (d : Fin n → ℝ × Bool) (θ : Θ) :
    draw τ B ρ y₀ ν (measurable_scaledJump e he) (d,θ) = (Measure.dirac θ).prod (processLaw (newTimes τ d) (jumpLaws e τ B ρ y₀ d θ) (ν.withDensity fun z => ENNReal.ofReal (survivalWeight e d θ z))) := by
  have h₁ :=
      exponent_ne_top (a := scaledJump e) ν (measurable_scaledJump e he) (θ := θ)
        (fun i t => HazardModel.lintegral_indicator_ne_top ν hf (e i θ) t) d
  have h₂ := draw_eq τ B ρ y₀ ν (measurable_scaledJump e he) (d,θ) h₁
  rw [h₂]
  congr 1
  exact process_congr _ (newLaws_eq e τ B ρ y₀ he hB hρ d θ) (tilted_eq e ν hν d θ)

open Classical in
/-- The cumulative hazard of the observations under the prior mean: observation i contributes the mean of 1-(1-s)^(e_i) up to its recorded time, weighted by the survival of the earlier observations. -/
def meanHazard (d : Fin n → ℝ × Bool) (θ : Θ) : ℝ≥0∞ := ∑ i, ∫⁻ z, {z : ℝ × ℝ | z.1 ≤ (d i).1}.indicator (fun z => ENNReal.ofReal ((1-(1-z.2)^(e i θ : ℝ))*∏ j ∈ Finset.univ.filter (fun j => j < i ∧ z.1 ≤ (d j).1), (1-z.2)^(e j θ : ℝ))) z ∂ν

omit [MeasurableSpace Θ] [SFinite ν] in
open Classical in
/-- The exponent of the tilt is the sum over the observations in the book. -/
theorem exponent_eq_meanHazard (hν : ∀ᵐ z ∂ν, z.2 ∈ Icc (0 : ℝ) 1)
    (h₀ : ∀ x : ℝ, ν {z | z.1 = x} = 0) (d : Fin n → ℝ × Bool) (θ : Θ) :
      exponent ν (fun z => riskSum (scaledJump e) ((d,θ),z)) = meanHazard e ν d θ := by
  have hm (i : Fin n) : Measurable ({z : ℝ × ℝ | z.1 ≤ (d i).1}.indicator (fun z => ENNReal.ofReal ((1-(1-z.2)^(e i θ : ℝ))*∏ j ∈ Finset.univ.filter (fun j => j < i ∧ z.1 ≤ (d j).1), (1-z.2)^(e j θ : ℝ)))) := by
    have h₁ (j : Fin n) : Measurable fun z : ℝ × ℝ => (1-z.2)^(e j θ : ℝ) := (measurable_const.sub measurable_snd).pow_const _
    have h₂ : Measurable fun z : ℝ × ℝ => ∏ j ∈ Finset.univ.filter (fun j => j < i ∧ z.1 ≤ (d j).1), (1-z.2)^(e j θ : ℝ) := by
      simp only [Finset.prod_filter]
      refine Finset.measurable_fun_prod _ fun j _ => Measurable.ite ?_ (h₁ j) measurable_const
      by_cases h : j < i
      · simpa only [h,true_and] using measurableSet_upto (Y := ℝ) (d j).1
      · simp only [h,false_and]
        exact MeasurableSet.empty
    exact ((measurable_const.sub (h₁ i)).mul h₂).ennreal_ofReal.indicator (measurableSet_upto _)
  rw [meanHazard,← lintegral_finsetSum _ fun i _ => hm i]
  have h₁ : ∀ᵐ z ∂ν, ∀ i, z.1 ≠ (d i).1 := ae_all_iff.mpr fun i => measure_eq_zero_iff_ae_notMem.mp (h₀ (d i).1)
  refine lintegral_congr_ae ?_
  filter_upwards [hν,h₁] with z hz hz'
  have h₂ (i : Fin n) : AtRisk (d i) z.1 ↔ z.1 ≤ (d i).1 := ⟨fun h => h.elim le_of_lt fun h => h.1.le,fun h => Or.inl (lt_of_le_of_ne h (hz' i))⟩
  have h₃ : 0 ≤ 1-z.2 := sub_nonneg.mpr hz.2
  have h₄ (i : Fin n) : 0 ≤ 1-(1-z.2)^(e i θ : ℝ) := sub_nonneg.mpr (Real.rpow_le_one h₃ (by linarith [hz.1]) (NNReal.coe_nonneg _))
  let u (i : Fin n) : ℝ := if z.1 ≤ (d i).1 then 1-(1-z.2)^(e i θ : ℝ) else 0
  have hu (i : Fin n) : (if AtRisk (d i) z.1 then (1-z.2)^(e i θ : ℝ) else 1) = 1-u i := by
    simp only [h₂,u]
    split_ifs
    · rw [sub_sub_cancel]
    · rw [sub_zero]
  have hu' (i : Fin n) : 0 ≤ u i*∏ j ∈ Finset.univ.filter (fun j => j < i), (1-u j) := by
    refine mul_nonneg ?_ (Finset.prod_nonneg fun j _ => ?_)
    · simp only [u]
      split_ifs
      · exact h₄ i
      · exact le_rfl
    · simp only [u]
      split_ifs
      · rw [sub_sub_cancel]
        exact Real.rpow_nonneg h₃ _
      · rw [sub_zero]
        exact zero_le_one
  have h₅ : 0 ≤ ∏ i, (1-u i) := Finset.prod_nonneg fun i _ => by
    rw [← hu i]
    split_ifs
    · exact Real.rpow_nonneg h₃ _
    · exact zero_le_one
  rw [tilt_eq e d θ hz,Finset.prod_congr rfl fun i _ => hu i,← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _
        h₅,Finset.prod_one_sub_ordered,sub_sub_cancel,ENNReal.ofReal_sum_of_nonneg fun i _ => hu' i]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : z.1 ≤ (d i).1
  · rw [indicator_of_mem (s := {z : ℝ × ℝ | z.1 ≤ (d i).1}) hi]
    have h₆ : ∏ j ∈ Finset.univ.filter (fun j => j < i), (1-u j) = ∏ j ∈ Finset.univ.filter (fun j => j < i ∧ z.1 ≤ (d j).1), (1-z.2)^(e j θ : ℝ) := by
      rw [← Finset.filter_filter,Finset.prod_filter (fun j => z.1 ≤ (d j).1)]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [u]
      split_ifs
      · rw [sub_sub_cancel]
      · rw [sub_zero]
    rw [h₆]
    simp only [u,hi,ite_true]
  · rw [indicator_of_notMem (s := {z : ℝ × ℝ | z.1 ≤ (d i).1}) hi]
    simp only [u,hi,ite_false,zero_mul,ENNReal.ofReal_zero]

/-- The norming constant of the jump at a fixed time. -/
def norming (μ : Measure ℝ) (d : Fin n → ℝ × Bool) (θ : Θ) (x : ℝ) : ℝ≥0∞ := ∫⁻ s, ENNReal.ofReal (jumpWeight e d θ (x,s)) ∂μ

omit [∀ j, IsProbabilityMeasure (B j)] [IsSFiniteKernel ρ] [SFinite ν] in
open Classical in
/-- The likelihood of the parameter is the product of exp(-ρ_n) and of the norming constants. -/
theorem evidence_eq (hB : ∀ j, ∀ᵐ s ∂B j, s ∈ Icc (0 : ℝ) 1)
    (hρ : ∀ x, ∀ᵐ s ∂ρ x, s ∈ Icc (0 : ℝ) 1) (hν : ∀ᵐ z ∂ν, z.2 ∈ Icc (0 : ℝ) 1)
      (h₀ : ∀ x : ℝ, ν {z | z.1 = x} = 0) (d : Fin n → ℝ × Bool) (θ : Θ) :
    KnownJumps.evidence τ B ρ y₀ ν (scaledJump e) (d,θ) = (⨅ K : Finset J, ∏ j ∈ K, norming e (B j) d θ (τ j))*(expNeg (meanHazard e ν d θ)*∏ i ∈ Finset.univ.filter (Fresh τ d), norming e (ρ (d i).1) d θ (d i).1) := by
  classical
  have h₁ (j : J) : knownMass τ B (scaledJump e) j (d,θ) = norming e (B j) d θ (τ j) :=
      lintegral_congr_ae ((hB j).mono fun s hs => weight_eq e d θ (z := (τ j,s)) hs)
  have h₂ (i : Fin n) : markMass τ ρ y₀ (scaledJump e) i (d,θ) = if Fresh τ d i then norming e (ρ (d i).1) d θ (d i).1 else 1 := by
    change ∫⁻ s, freshWeight τ (scaledJump e) i ((d,θ),s) ∂baseMark τ ρ y₀ Θ i (d,θ) = _
    split_ifs with h
    · rw [baseMark_eq_fst τ ρ y₀ h]
      exact lintegral_congr_ae
          ((hρ (d i).1).mono fun s hs => (ite_eq_left (c := Fresh τ d i) h).trans
            (weight_eq e d θ (z := ((d i).1,s)) hs))
    · rw [baseMark_of_not τ ρ y₀ h]
      have h₃ (s : ℝ) : freshWeight τ (scaledJump e) i ((d,θ),s) = 1 := ite_eq_right h
      simp only [h₃,lintegral_one,measure_univ]
  unfold KnownJumps.evidence knownFactor freshEvidence
  simp only [h₁,h₂]
  rw [exponent_eq_meanHazard e ν hν h₀ d θ,← Finset.prod_filter]

end NonparametricBayes.CoxFormulas
