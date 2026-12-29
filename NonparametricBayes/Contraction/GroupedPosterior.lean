/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.TransportGrid
public import NonparametricBayes.Posterior.Posterior
public import NonparametricBayes.Dirichlet.ProcessUpdate
public import NonparametricBayes.Posterior.FiniteExperiment
public import NonparametricBayes.Contraction.Product
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # The posterior law given grouped data
Camerlenghi, Dolera, Favaro, and Mainini, arXiv:2201.12225v1, Section 3.1. The observations are independent draws from a random law. The grouped data are the cells of the observations in a finite grid. The posterior law given the grouped data is the average of the posterior laws over all samples in the same cells. If the posterior law is Lipschitz continuous in the empirical law, then the two posterior laws have almost the same distance to every fixed law.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes.GroupedPosterior
open TransportDistance TransportGrid

variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] {κ : Type*} [Fintype κ] {ι : Type*} [Fintype ι] {r : ℝ≥0∞} {p : ℝ}

/-- The Wasserstein distance as a cost on the space of laws. -/
def cost (p : ℝ) (q q' : ProbabilityMeasure X) : ℝ≥0∞ := wasserstein p (q : Measure X) (q' : Measure X)

/-- The norm of order p of the distance to p₀ under a law on the space of laws. On a totally bounded space with a finite diameter, it is the Wasserstein distance to the point mass at p₀. This is `WassersteinContraction.risk_eq`. -/
def risk (p : ℝ) (R : Measure (ProbabilityMeasure X)) (p₀ : ProbabilityMeasure X) : ℝ≥0∞ := (∫⁻ q, cost p q p₀^p ∂R)^(1/p)

/-- The sampling model of the observations. -/
def sampling (ι X : Type*) [Fintype ι] [MeasurableSpace X] : Kernel (ProbabilityMeasure X) (ι → X) := finiteExperiment fun _ : ι => sampleOnce X

instance : IsMarkovKernel (sampling ι X) := by unfold sampling; infer_instance

omit [PseudoEMetricSpace X] in
theorem sampling_apply (q : ProbabilityMeasure X) : sampling ι X q = Measure.pi fun _ : ι => (q : Measure X) := rfl

/-- The samples with the cells l. -/
def box (G : Grid X κ r) (l : ι → κ) : Set (ι → X) := {x | ∀ i, G.label (x i) = l i}

omit [Fintype κ] [Fintype ι] in
theorem box_eq (G : Grid X κ r) (l : ι → κ) : box G l = univ.pi fun i => G.label ⁻¹' {l i} := by
  ext x
  simp [box]

omit [Fintype κ] in
theorem measurableSet_box (G : Grid X κ r) (l : ι → κ) : MeasurableSet (box G l) := by
  rw [box_eq]
  exact MeasurableSet.univ_pi fun i => G.measurable _

/-- The likelihood of the grouped data. -/
def groupedLikelihood (G : Grid X κ r) (l : ι → κ) (q : ProbabilityMeasure X) : ℝ≥0∞ := ∏ i, (q : Measure X) (G.label ⁻¹' {l i})

omit [Fintype κ] in
theorem measurable_groupedLikelihood (G : Grid X κ r) (l : ι → κ) : Measurable (groupedLikelihood G l) :=
  Finset.measurable_fun_prod _ fun i _ => (Measure.measurable_coe (G.measurable (l i))).comp measurable_subtypeVal

omit [Fintype κ] in
theorem measure_sampling_box_eq_groupedLikelihood (G : Grid X κ r) (l : ι → κ)
    (q : ProbabilityMeasure X) : sampling ι X q (box G l) = groupedLikelihood G l q := by
  rw [sampling_apply,box_eq,Measure.pi_pi]
  rfl

/-- The marginal likelihood of the grouped data. -/
def groupedEvidence (G : Grid X κ r) (D : Measure (ProbabilityMeasure X)) (l : ι → κ) : ℝ≥0∞ := ∫⁻ q, groupedLikelihood G l q ∂D

/-- The posterior law given the grouped data. The likelihood is the product of the masses of the observed cells, so the exponent of a cell is the number of observations in the cell. -/
def grouped (G : Grid X κ r) (D : Measure (ProbabilityMeasure X)) (l : ι → κ) : Measure (ProbabilityMeasure X) := (groupedEvidence G D l)⁻¹ • D.withDensity (groupedLikelihood G l)

omit [Fintype κ] in
theorem lintegral_grouped (G : Grid X κ r) (D : Measure (ProbabilityMeasure X)) (l : ι → κ) {f : ProbabilityMeasure X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f q ∂grouped G D l = (groupedEvidence G D l)⁻¹*∫⁻ q, groupedLikelihood G l q*f q ∂D := by
  rw [grouped,lintegral_smul_measure,lintegral_withDensity_eq_lintegral_mul _ (measurable_groupedLikelihood G l) hf,smul_eq_mul]
  rfl

omit [Fintype κ] in
theorem groupedEvidence_le (G : Grid X κ r) (D : Measure (ProbabilityMeasure X)) [IsProbabilityMeasure D] (l : ι → κ) : groupedEvidence G D l ≤ 1 := by
  calc _ ≤ ∫⁻ _, 1 ∂D :=
         lintegral_mono fun q => by rw [← measure_sampling_box_eq_groupedLikelihood];
                                      exact prob_le_one
    _ = 1 := by rw [lintegral_const,measure_univ,mul_one]

omit [Fintype κ] in
theorem isProbabilityMeasure_grouped (G : Grid X κ r) (D : Measure (ProbabilityMeasure X))
    [IsProbabilityMeasure D] {l : ι → κ} (hl : groupedEvidence G D l ≠ 0) :
      IsProbabilityMeasure (grouped G D l) := by
  constructor
  rw [grouped,smul_apply,smul_eq_mul,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact ENNReal.inv_mul_cancel hl (ne_top_of_le_ne_top ENNReal.one_ne_top (groupedEvidence_le G D l))

variable {D : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D] {K : Kernel (ι → X) (ProbabilityMeasure X)} [IsMarkovKernel K]

omit [Fintype κ] in
/-- The posterior law given the grouped data is an average of posterior laws. -/
theorem lintegral_box (hK : IsPosterior D (sampling ι X) K) (G : Grid X κ r) (l : ι → κ) {f : ProbabilityMeasure X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in box G l, ∫⁻ q, f q ∂K x ∂(sampling ι X ∘ₘ D) = ∫⁻ q, groupedLikelihood G l q*f q ∂D := by
  have hB := measurableSet_box G l
  have m₁ : Measurable fun z : (ι → X) × ProbabilityMeasure X => (box G l).indicator (fun _ => (1:ℝ≥0∞)) z.1*f z.2 := ((measurable_const.indicator hB).comp measurable_fst).mul (hf.comp measurable_snd)
  have m₂ : Measurable fun z : ProbabilityMeasure X × (ι → X) => (box G l).indicator (fun _ => (1:ℝ≥0∞)) z.2*f z.1 := ((measurable_const.indicator hB).comp measurable_snd).mul (hf.comp measurable_fst)
  have h₁ : ∫⁻ z, (box G l).indicator (fun _ => (1:ℝ≥0∞)) z.1*f z.2 ∂((sampling ι X ∘ₘ D) ⊗ₘ K) = ∫⁻ z, (box G l).indicator (fun _ => (1:ℝ≥0∞)) z.2*f z.1 ∂(D ⊗ₘ sampling ι X) := by
    rw [show (sampling ι X ∘ₘ D) ⊗ₘ K = (D ⊗ₘ sampling ι X).map Prod.swap from hK,lintegral_map m₁ measurable_swap]
    rfl
  rw [Measure.lintegral_compProd m₁,Measure.lintegral_compProd m₂] at h₁
  calc _ = ∫⁻ x, ∫⁻ q, (box G l).indicator (fun _ => (1:ℝ≥0∞)) x*f q ∂K x ∂(sampling ι X ∘ₘ D) := by
        rw [← lintegral_indicator hB]
        refine lintegral_congr fun x => ?_
        rw [lintegral_const_mul _ hf]
        by_cases hx : x ∈ box G l
        · rw [indicator_of_mem hx,indicator_of_mem hx,one_mul]
        · rw [indicator_of_notMem hx,indicator_of_notMem hx,zero_mul]
    _ = _ := h₁
    _ = _ := by
        refine lintegral_congr fun q => ?_
        have m₃ : Measurable fun x : ι → X => (box G l).indicator (fun _ => (1:ℝ≥0∞)) x := measurable_const.indicator hB
        change ∫⁻ x, (box G l).indicator (fun _ => (1:ℝ≥0∞)) x*f q ∂sampling ι X q = _
        rw [lintegral_mul_const _ m₃,lintegral_indicator hB,lintegral_const,
            Measure.restrict_apply_univ,one_mul,measure_sampling_box_eq_groupedLikelihood]

omit [Fintype κ] [IsProbabilityMeasure D] [IsMarkovKernel K] in
theorem measure_bind_sampling_eq_groupedEvidence (G : Grid X κ r) (l : ι → κ) :
    (sampling ι X ∘ₘ D) (box G l) = groupedEvidence G D l := by
  rw [Measure.bind_apply (measurableSet_box G l) (Kernel.aemeasurable _)]
  exact lintegral_congr fun q => measure_sampling_box_eq_groupedLikelihood G l q

/-- The empirical law. -/
def empiricalLaw (x : ι → X) : Measure X := atoms x fun _ => (Fintype.card ι : ℝ≥0∞)⁻¹

theorem weights_sum (ι : Type*) [Fintype ι] [Nonempty ι] : ∑ _ : ι, (Fintype.card ι : ℝ≥0∞)⁻¹ = 1 := by
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)

instance [Nonempty ι] (x : ι → X) : IsProbabilityMeasure (empiricalLaw x) := ⟨(atoms_univ _ _).trans (weights_sum ι)⟩

variable [OpensMeasurableSpace X] [SecondCountableTopology X]

omit [Fintype κ] in
/-- Two samples with the same cells have close empirical laws. -/
theorem wasserstein_le [Nonempty ι] (hp : 0 < p) (G : Grid X κ r) {x y : ι → X}
    (h : ∀ i, G.label (x i) = G.label (y i)) : wasserstein p (empiricalLaw x) (empiricalLaw y) ≤
      r := by
  let _ : MeasurableSpace ι := ⊤
  let P : Measure ι := atoms id fun _ => (Fintype.card ι : ℝ≥0∞)⁻¹
  have hP : IsProbabilityMeasure P := ⟨(atoms_univ _ _).trans (weights_sum ι)⟩
  have e (z : ι → X) : empiricalLaw z = P.map z := (atoms_map (measurable_from_top) id _).symm
  rw [e,e]
  refine (transport_le_lintegral_rpow measurable_from_top measurable_from_top
      measurable_edist).trans (le_trans ?_ (root_const_eq (μ := P) hp r).le)
  exact ENNReal.rpow_le_rpow (lintegral_mono fun i => ENNReal.rpow_le_rpow (G.small _ _ (h i)) hp.le) (by positivity)

omit [Fintype κ] in
theorem measurable_cost (ht : TotallyBounded (univ : Set X)) {C : ℝ≥0∞} (hC : ∀ x y : X, edist x y ≤ C) (hC' : C ≠ ⊤) (hp : 1 ≤ p) (p₀ : ProbabilityMeasure X) : Measurable fun q => cost p q p₀ := by
  have h : Measurable fun q : ProbabilityMeasure X => (q,p₀) := measurable_id.prodMk measurable_const
  exact (measurable_wasserstein ht hC hC' hp).comp h

/-- The distance to a point mass is at most the risk. -/
theorem transport_le_risk (ht : TotallyBounded (univ : Set X)) {C : ℝ≥0∞} (hC : ∀ x y : X, edist x y ≤ C) (hC' : C ≠ ⊤) (hp : 1 ≤ p) (R : Measure (ProbabilityMeasure X)) [IsProbabilityMeasure R] (p₀ : ProbabilityMeasure X) :
    transport p (cost p) R (Measure.dirac p₀) ≤ risk p R p₀ := transport_dirac_le (measurable_wasserstein ht hC hC' hp) p₀

/-- The triangle inequality for the risk. -/
theorem risk_le (ht : TotallyBounded (univ : Set X)) {C : ℝ≥0∞} (hC : ∀ x y : X, edist x y ≤ C) (hC' : C ≠ ⊤) (hp : 1 ≤ p) (R R' : Measure (ProbabilityMeasure X)) (p₀ : ProbabilityMeasure X) :
    risk p R p₀ ≤ transport p (cost p) R R'+risk p R' p₀ := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have mc := measurable_cost ht hC hC' hp p₀
  have mp : Measurable fun q => cost p q p₀^p := (ENNReal.continuous_rpow_const (y := p)).measurable.comp mc
  have m₂ : Measurable fun z : ProbabilityMeasure X × ProbabilityMeasure X => cost p z.1 z.2 := measurable_wasserstein ht hC hC' hp
  rw [transport,ENNReal.iInf_add]
  refine le_iInf fun γ => ?_
  have e₁ : ∫⁻ q, cost p q p₀^p ∂R = ∫⁻ z, cost p z.1 p₀^p ∂γ.1 := (congrArg (fun m => ∫⁻ q, cost p q p₀^p ∂m) γ.2.1).symm.trans (lintegral_map mp measurable_fst)
  have e₂ : ∫⁻ q, cost p q p₀^p ∂R' = ∫⁻ z, cost p z.2 p₀^p ∂γ.1 := (congrArg (fun m => ∫⁻ q, cost p q p₀^p ∂m) γ.2.2).symm.trans (lintegral_map mp measurable_snd)
  rw [risk,risk,e₁,e₂]
  calc _ ≤ (∫⁻ z, (cost p z.1 z.2+cost p z.2 p₀)^p ∂γ.1)^(1/p) :=
        ENNReal.rpow_le_rpow (lintegral_mono fun z => ENNReal.rpow_le_rpow (wasserstein_triangle ht hp _ _ _) hp₀.le) (by positivity)
    _ ≤ _ := ENNReal.lintegral_Lp_add_le m₂.aemeasurable (mc.comp measurable_snd).aemeasurable hp

omit [Fintype κ] in
/-- The first step of the proof of Theorem 3.1. The risk of the posterior law is at most the risk of the posterior law given the grouped data plus a multiple of the size of the cells. -/
theorem risk_le_add_risk [Nonempty ι] (ht : TotallyBounded (univ : Set X)) {C : ℝ≥0∞}
    (hC : ∀ x y : X, edist x y ≤ C) (hC' : C ≠ ⊤) (hp : 1 ≤ p) (hK : IsPosterior D (sampling ι X) K)
      {L : ℝ≥0∞}
    (hL : ∀ x y : ι → X, transport p (cost p) (K x) (K y) ≤ L*wasserstein p (empiricalLaw x) (empiricalLaw y)) (G : Grid X κ r) (p₀ : ProbabilityMeasure X) (x : ι → X) (hx : groupedEvidence G D (fun i => G.label (x i)) ≠ 0) :
    risk p (K x) p₀ ≤ L*r+risk p (grouped G D fun i => G.label (x i)) p₀ := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  set l : ι → κ := fun i => G.label (x i)
  have hE : groupedEvidence G D l ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (groupedEvidence_le G D l)
  have mp : Measurable fun q => cost p q p₀^p := (ENNReal.continuous_rpow_const (y := p)).measurable.comp (measurable_cost ht hC hC' hp p₀)
  have h₁ : ∀ y ∈ box G l, (risk p (K x) p₀-L*r)^p ≤ ∫⁻ q, cost p q p₀^p ∂K y := by
    intro y hy
    have h₂ : risk p (K x) p₀-L*r ≤ risk p (K y) p₀ := by
      refine tsub_le_iff_left.mpr ((risk_le ht hC hC' hp _ (K y) p₀).trans (add_le_add ((hL x y).trans ?_) le_rfl))
      exact mul_le_mul_right (wasserstein_le hp₀ G fun i => (hy i).symm) _
    calc _ ≤ risk p (K y) p₀^p := ENNReal.rpow_le_rpow h₂ hp₀.le
      _ = _ := by rw [risk,← ENNReal.rpow_mul,one_div_mul_cancel hp₀.ne',ENNReal.rpow_one]
  have h₃ : (risk p (K x) p₀-L*r)^p*groupedEvidence G D l ≤ ∫⁻ q, groupedLikelihood G l q*cost p q p₀^p ∂D := by
    rw [← lintegral_box hK G l mp,← measure_bind_sampling_eq_groupedEvidence G l,
        ← setLIntegral_const]
    exact setLIntegral_mono' (measurableSet_box G l) h₁
  have h₄ : (risk p (K x) p₀-L*r)^p ≤ ∫⁻ q, cost p q p₀^p ∂grouped G D l := by
    rw [lintegral_grouped G D l mp]
    calc _ = (groupedEvidence G D l)⁻¹*((risk p (K x) p₀-L*r)^p*groupedEvidence G D l) := by rw [mul_left_comm,ENNReal.inv_mul_cancel hx hE,mul_one]
      _ ≤ _ := mul_le_mul_right h₃ _
  refine tsub_le_iff_left.mp ?_
  calc risk p (K x) p₀-L*r = ((risk p (K x) p₀-L*r)^p)^(1/p) := by rw [← ENNReal.rpow_mul,mul_one_div_cancel hp₀.ne',ENNReal.rpow_one]
    _ ≤ _ := ENNReal.rpow_le_rpow h₄ (by positivity)

end NonparametricBayes.GroupedPosterior
end
