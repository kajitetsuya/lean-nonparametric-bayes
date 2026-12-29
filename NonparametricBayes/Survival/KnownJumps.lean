/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.SurvivalFormula
public import NonparametricBayes.Series.CoordinateKernel

/-! # Jumps at a countable family of fixed times
GV (2017), Theorem 13.5, p. 400, and Theorem 13.15, p. 409. The prior has jumps with independent marks at a countable family of fixed times, of which only finitely many lie before any given time. This file defines the random measure of these jumps, and the posterior law of the marks given censored data.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes.KnownJumps
open FinitePoisson HazardSums WeightedKernels CensoredData CensoredPicks SurvivalWeights PoissonTilt PoissonKernels SurvivalDraw SurvivalFormula

variable {J Θ Y : Type*} [Countable J] [MeasurableSpace Θ] [MeasurableSpace Y] {n : ℕ} {a : Fin n → Θ × (ℝ × Y) → ℝ≥0∞} (τ : J → ℝ)

/-- The random measure with the point (τ j, s j) for every j. -/
def jumps (s : J → Y) : Measure (ℝ × Y) := Measure.sum fun j => Measure.dirac (τ j,s j)

instance (s : J → Y) : SFinite (jumps τ s) := by unfold jumps; infer_instance

theorem measurable_jumps : Measurable (jumps (Y := Y) τ) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  simp only [jumps,Measure.sum_apply _ hA]
  exact Measurable.tsum fun j => (Measure.measurable_coe hA).comp (Measure.measurable_dirac.comp (measurable_const.prodMk (measurable_pi_apply j)))

/-- The points outside a finite set of indices. -/
def tail (K : Finset J) (s : J → Y) : Measure (ℝ × Y) := Measure.sum fun j : ((K : Set J)ᶜ : Set J) => Measure.dirac (τ j,s j)

/-- The indices in a finite set, in some order. -/
def pick (K : Finset J) (k : Fin K.card) : J := K.equivFin.symm k

omit [Countable J] in
theorem pick_injective (K : Finset J) : Function.Injective (pick K) := Subtype.val_injective.comp K.equivFin.symm.injective

omit [Countable J] in
theorem prod_pick (K : Finset J) (f : J → ℝ≥0∞) : ∏ k, f (pick K k) = ∏ j ∈ K, f j :=
  (Equiv.prod_comp K.equivFin.symm fun j : K => f j).trans (Finset.prod_coe_sort K f)

omit [Countable J] in
theorem sum_pick (K : Finset J) (f : J → ℝ≥0∞) : ∑ k, f (pick K k) = ∑ j ∈ K, f j :=
  (Equiv.sum_comp K.equivFin.symm fun j : K => f j).trans (Finset.sum_coe_sort K f)

omit [Countable J] in
theorem tsum_eq (K : Finset J) (f : J → ℝ≥0∞) : ∑' j, f j = ∑' j : ((K : Set J)ᶜ : Set J), f j+∑ k,
    f (pick K k) := by
  rw [sum_pick K f,add_comm]
  exact (sum_add_tsum_compl K f).symm

omit [Countable J] in
theorem lintegral_jumps (s : J → Y) {f : ℝ × Y → ℝ≥0∞} (hf : Measurable f) : ∫⁻ z, f z ∂jumps τ s = ∑' j, f (τ j,s j) := by
  rw [jumps,lintegral_sum_measure]
  exact tsum_congr fun j => lintegral_dirac' _ hf

omit [Countable J] in
theorem lintegral_tail (K : Finset J) (s : J → Y) {f : ℝ × Y → ℝ≥0∞} (hf : Measurable f) : ∫⁻ z, f z ∂tail τ K s = ∑' j : ((K : Set J)ᶜ : Set J), f (τ j,s j) := by
  rw [tail,lintegral_sum_measure]
  exact tsum_congr fun j => lintegral_dirac' _ hf

omit [Countable J] in
theorem jumps_eq (K : Finset J) (s : J → Y) : jumps τ s = tail τ K s+points (fun k : Fin K.card => (τ (pick K k),s (pick K k))) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have h₁ := lintegral_points (fun k : Fin K.card => (τ (pick K k),s (pick K k))) hf
  rw [lintegral_add_measure,h₁,lintegral_jumps τ s hf,lintegral_tail τ K s hf]
  exact tsum_eq K fun j => f (τ j,s j)

omit [Countable J] in
theorem lintegral_tail_zero {K : Finset J} (s : J → Y) {f : ℝ × Y → ℝ≥0∞} (hf : Measurable f) (h : ∀ j ∉ K, f (τ j,s j) = 0) : ∫⁻ z, f z ∂tail τ K s = 0 := by
  rw [lintegral_tail τ K s hf]
  exact tsum_eq_zero_iff.mpr fun j => h j j.2

omit [Countable J] in
/-- Points after time c do not change the sums up to time c. -/
theorem through_tail_eq {K : Finset J} {c : ℝ} (hK : ∀ j ∉ K, c < τ j) (s : J → Y)
    {b : ℝ × Y → ℝ≥0∞} (hb : Measurable b) {t : ℝ} (ht : t ≤ c) (N : Measure (ℝ × Y)) :
      through b (tail τ K s+N) t = through b N t := by
  have h₁ : ∫⁻ z, {z : ℝ × Y | z.1 ≤ t}.indicator b z ∂tail τ K s = 0 := lintegral_tail_zero τ s (hb.indicator (measurableSet_upto t)) fun j hj => by
    have h₂ : (τ j,s j) ∉ {z : ℝ × Y | z.1 ≤ t} := not_le.mpr (lt_of_le_of_lt ht (hK j hj))
    exact indicator_of_notMem h₂ b
  unfold through
  rw [lintegral_add_measure,h₁,zero_add]

variable (B : J → Measure Y) [∀ j, IsProbabilityMeasure (B j)]

omit [Countable J] in
theorem measurable_knownWeight (ha : ∀ i, Measurable (a i)) (j : J) : Measurable fun q : Input Θ n × Y => markWeight a (q.1,(τ j,q.2)) :=
  (measurable_markWeight ha).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))

/-- The mean likelihood of the mark at the fixed time j. -/
def knownMass (a : Fin n → Θ × (ℝ × Y) → ℝ≥0∞) (j : J) (p : Input Θ n) : ℝ≥0∞ := mass (Kernel.const (Input Θ n) (B j)) (fun q => markWeight a (q.1,(τ j,q.2))) p

omit [MeasurableSpace Θ] [MeasurableSpace Y] in
theorem markWeight_le_one (q : Input Θ n × (ℝ × Y)) : markWeight a q ≤ 1 := by
  classical
  refine mul_le_one ?_ (expNeg_le_one _)
  unfold hits hit
  refine Finset.prod_le_one fun i _ => ?_
  split_ifs
  · exact chance_le_one _
  · exact le_rfl

omit [Countable J] in
theorem knownMass_le (j : J) (p : Input Θ n) : knownMass τ B a j p ≤ 1 := by
  refine (lintegral_mono fun y => markWeight_le_one (a := a) (p,(τ j,y))).trans ?_
  rw [lintegral_one,Kernel.const_apply,measure_univ]

/-- The posterior law of the mark at the fixed time j. -/
def knownMark (y₀ : Y) (ha : ∀ i, Measurable (a i)) (j : J) : Kernel (Input Θ n) Y := normalized (Kernel.const (Input Θ n) (B j)) (measurable_knownWeight τ ha j) y₀

instance (y₀ : Y) (ha : ∀ i, Measurable (a i)) (j : J) : IsMarkovKernel (knownMark τ B y₀ ha j) := by unfold knownMark; infer_instance

omit [Countable J] in
theorem lintegral_known (y₀ : Y) (ha : ∀ i, Measurable (a i)) (j : J) (p : Input Θ n) {f : Y → ℝ≥0∞} (hf : Measurable f) : ∫⁻ y, markWeight a (p,(τ j,y))*f y ∂B j = knownMass τ B a j p*∫⁻ y, f y ∂knownMark τ B y₀ ha j p :=
  lintegral_weight (κ := Kernel.const (Input Θ n) (B j)) (measurable_knownWeight τ ha j) y₀ (ne_top_of_le_ne_top ENNReal.one_ne_top (knownMass_le τ B j p)) hf

omit [MeasurableSpace Θ] [MeasurableSpace Y] in
/-- A point after all recorded times has no effect on the likelihood. -/
theorem markWeight_eq_one {d : Fin n → ℝ × Bool} {c : ℝ} (hd : ∀ i, (d i).1 ≤ c) (θ : Θ) {z : ℝ × Y}
    (hz : c < z.1) : markWeight a ((d,θ),z) = 1 := by
  classical
  have h₁ : riskSum a ((d,θ),z) = 0 := Finset.sum_eq_zero fun i _ => ite_eq_right fun h => by
    rcases h with h | h
    · exact lt_irrefl _ ((h.trans_le (hd i)).trans hz)
    · exact lt_irrefl _ ((h.1.le.trans (hd i)).trans_lt hz)
  have h₂ : hits a ((d,θ),z) = 1 := by
    unfold hits hit
    refine Finset.prod_eq_one fun i _ => ite_eq_right fun h => ?_
    exact lt_irrefl _ ((h.2.symm.le.trans (hd i)).trans_lt hz)
  rw [markWeight,h₁,h₂,expNeg_zero,one_mul]

omit [Countable J] in
/-- The law of a mark after all recorded times does not change. -/
theorem knownMass_eq_one_and_knownMark_eq (y₀ : Y) (ha : ∀ i, Measurable (a i))
    {d : Fin n → ℝ × Bool} {c : ℝ} (hd : ∀ i, (d i).1 ≤ c) (θ : Θ) {j : J} (hj : c < τ j) :
      knownMass τ B a j (d,θ) = 1 ∧ knownMark τ B y₀ ha j (d,θ) = B j := by
  have h₁ (y : Y) : markWeight a ((d,θ),(τ j,y)) = 1 := markWeight_eq_one hd θ hj
  have h₂ : knownMass τ B a j (d,θ) = 1 := by
    change ∫⁻ y, markWeight a ((d,θ),(τ j,y)) ∂B j = 1
    simp_rw [h₁]
    rw [lintegral_one,measure_univ]
  refine ⟨h₂,Measure.ext_of_lintegral _ fun f hf => ?_⟩
  have h₃ := lintegral_known τ B y₀ ha j (d,θ) hf
  simp_rw [h₁,one_mul] at h₃
  rw [h₃,h₂,one_mul]

/-- The product of the mean likelihoods over all fixed times. All factors are at most one, so that the product is the infimum of the finite products. -/
def knownFactor (a : Fin n → Θ × (ℝ × Y) → ℝ≥0∞) (p : Input Θ n) : ℝ≥0∞ := ⨅ K : Finset J, ∏ j ∈ K, knownMass τ B a j p

theorem measurable_knownFactor (ha : ∀ i, Measurable (a i)) : Measurable (knownFactor τ B a) :=
  Measurable.iInf fun _ => Finset.measurable_fun_prod _ fun j _ => measurable_mass _ (measurable_knownWeight τ ha j)

omit [Countable J] in
theorem knownFactor_eq {d : Fin n → ℝ × Bool} {c : ℝ} (hd : ∀ i, (d i).1 ≤ c) (θ : Θ) {K : Finset J} (hK : ∀ j ∉ K, c < τ j) : knownFactor τ B a (d,θ) = ∏ j ∈ K, knownMass τ B a j (d,θ) := by
  classical
  have h₁ (j : J) (hj : j ∉ K) : knownMass τ B a j (d,θ) = 1 := by
    change ∫⁻ y, markWeight a ((d,θ),(τ j,y)) ∂B j = 1
    simp_rw [fun y : Y => markWeight_eq_one (a := a) hd θ (z := (τ j,y)) (hK j hj)]
    rw [lintegral_one,measure_univ]
  refine le_antisymm (iInf_le _ K) (le_iInf fun L => ?_)
  have h₂ : ∏ j ∈ K, knownMass τ B a j (d,θ) = ∏ j ∈ K ∪ L, knownMass τ B a j (d,θ) := Finset.prod_subset Finset.subset_union_left fun j _ hj => h₁ j hj
  rw [h₂]
  exact Finset.prod_le_prod_of_subset_of_le_one Finset.subset_union_right fun j _ _ => knownMass_le τ B j (d,θ)

variable (ρ : Kernel ℝ Y) [IsSFiniteKernel ρ] (y₀ : Y) (ν : Measure (ℝ × Y)) [SFinite ν]

/-- The likelihood of the parameter from the fresh failures and the Poisson process. -/
def freshEvidence (a : Fin n → Θ × (ℝ × Y) → ℝ≥0∞) (p : Input Θ n) : ℝ≥0∞ := expNeg (exponent ν fun z => riskSum a (p,z))*∏ i, markMass τ ρ y₀ a i p

/-- The likelihood of the parameter, up to a factor that depends only on the data. -/
def evidence (a : Fin n → Θ × (ℝ × Y) → ℝ≥0∞) (p : Input Θ n) : ℝ≥0∞ := knownFactor τ B a p*freshEvidence τ ρ y₀ ν a p

theorem measurable_freshEvidence (ha : ∀ i, Measurable (a i)) : Measurable (freshEvidence τ ρ y₀ ν a) :=
  (measurable_expNeg.comp (measurable_exponent ν (measurable_riskSum ha))).mul (Finset.measurable_fun_prod _ fun i _ => measurable_mass _ (measurable_freshWeight τ ha i))

theorem measurable_evidence (ha : ∀ i, Measurable (a i)) : Measurable (evidence τ B ρ y₀ ν a) := (measurable_knownFactor τ B ha).mul (measurable_freshEvidence τ ρ y₀ ν ha)

/-- The marks at the fresh failures and the Poisson process. -/
def freshDraw (ha : ∀ i, Measurable (a i)) : Kernel (Input Θ n) ((Fin n → Y) × Measure (ℝ × Y)) := markDraw τ ρ y₀ ha ×ₖ tiltKernel ν (measurable_riskSum ha)

instance (ha : ∀ i, Measurable (a i)) : IsMarkovKernel (freshDraw τ ρ y₀ ν ha) := by unfold freshDraw; infer_instance

/-- The random measure, from the marks at the fixed times, the marks at the fresh failures, and the Poisson process. -/
def assemble (q : Input Θ n × (J → Y) × ((Fin n → Y) × Measure (ℝ × Y))) : Θ × Measure (ℝ × Y) := (q.1.2,jumps τ q.2.1+added τ q.1.1 q.2.2.1+q.2.2.2)

theorem measurable_assemble : Measurable (assemble (Θ := Θ) (Y := Y) (n := n) τ) := by
  have h₁ : Measurable fun q : Input Θ n × (J → Y) × ((Fin n → Y) × Measure (ℝ × Y)) => added τ q.1.1 q.2.2.1 := (measurable_addedMarks τ).comp (measurable_fst.fst.prodMk measurable_snd.snd.fst)
  exact measurable_fst.snd.prodMk ((((measurable_jumps τ).comp measurable_snd.fst).add h₁).add measurable_snd.snd.snd)

/-- The posterior law of the parameter and the random measure, given the data and the parameter. All marks and the Poisson process are independent. -/
def draw (ha : ∀ i, Measurable (a i)) : Kernel (Input Θ n) (Θ × Measure (ℝ × Y)) := (Kernel.id ×ₖ (independentKernel (knownMark τ B y₀ ha) ×ₖ freshDraw τ ρ y₀ ν ha)).map (assemble τ)

instance (ha : ∀ i, Measurable (a i)) : IsMarkovKernel (draw τ B ρ y₀ ν ha) := by
  unfold draw
  exact Kernel.IsMarkovKernel.map _ (measurable_assemble τ)

theorem lintegral_draw (ha : ∀ i, Measurable (a i)) (p : Input Θ n) {f : Θ × Measure (ℝ × Y) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f q ∂draw τ B ρ y₀ ν ha p = ∫⁻ s, ∫⁻ r, f (p.2,jumps τ s+added τ p.1 r.1+r.2) ∂freshDraw τ ρ y₀ ν ha p ∂Measure.infinitePi fun j => knownMark τ B y₀ ha j p := by
  have h₁ : Measurable fun q : Input Θ n × (J → Y) × ((Fin n → Y) × Measure (ℝ × Y)) => f (assemble τ q) := hf.comp (measurable_assemble τ)
  have h₂ : Measurable fun q : (J → Y) × ((Fin n → Y) × Measure (ℝ × Y)) => f (assemble τ (p,q)) := h₁.comp measurable_prodMk_left
  rw [draw,Kernel.lintegral_map _ (measurable_assemble τ) _ hf,Kernel.prod_apply,Kernel.id_apply,lintegral_prod _ h₁.aemeasurable,lintegral_dirac' _ h₁.lintegral_prod_right',Kernel.prod_apply,lintegral_prod _ h₂.aemeasurable]
  rfl

end NonparametricBayes.KnownJumps
