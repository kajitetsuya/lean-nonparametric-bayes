/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.SpeciesSampling.DirichletAverageProcess
import NonparametricBayes.SpeciesSampling.PosteriorArray
import NonparametricBayes.SpeciesSampling.MeasureSpaces

/-! # The Gaussian limit of the Pitman–Yor posterior along one data sequence
Used for GV (2017), Lemma 14.39, p. 471, and Franssen and van der Vaart (2022), Theorem 1. The posterior distribution is the image of independent gamma variables and random measures. A weak limit of the averages with Dirichlet weights is a weak limit under the posterior distribution itself. Outer expectations are used, and no measurability of the process is assumed.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonparametricBayes.PosteriorArray
open SpeciesSampling DistinctAverages DirichletAverages RandomMixture EmpiricalProcess.CubeRoot

theorem pi_reindex_eq {I J X : Type*} [Fintype I] [Fintype J] [MeasurableSpace X] (e : I ≃ J)
    (μ : J → Measure X) [∀ j, SigmaFinite (μ j)] : (Measure.pi μ).map (fun x i => x (e i)) =
      Measure.pi fun i => μ (e i) := by
  have h := (measurePreserving_piCongrLeft (α := fun _ : J => X) μ e).symm.map_eq
  rw [← h]
  rfl

variable {S : Type*} [MeasurableSpace S] (s : StickParameters) (G : Measure S) [hG : IsProbabilityMeasure G] (ω : ℕ → S)

/-- The random measure from gamma variables and random measures. -/
def assemble (n : ℕ) (x : Fin (size ω n) → ℝ × ProbabilityMeasure S) : ProbabilityMeasure S :=
  if h : 0 < n then
    have : Nonempty (Fin n ⊕ Fin (distinctCount (prefixSample n ω))) := ⟨Sum.inl ⟨0,h⟩⟩
    mixture (proportions fun i => (x (finSumFinEquiv i)).1,fun i => (x (finSumFinEquiv i)).2)
  else (⟨G,hG⟩ : ProbabilityMeasure S)

theorem assemble_eq {n : ℕ} (hn : 0 < n) [Nonempty (Fin n ⊕ Fin (distinctCount (prefixSample n ω)))] (x : Fin (size ω n) → ℝ × ProbabilityMeasure S) :
    assemble G ω n x = mixture (proportions fun i => (x (finSumFinEquiv i)).1,fun i => (x (finSumFinEquiv i)).2) := dite_eq_left hn

theorem measurable_assemble (n : ℕ) : Measurable (assemble G ω n) := by
  by_cases h : 0 < n
  · have : Nonempty (Fin n ⊕ Fin (distinctCount (prefixSample n ω))) := ⟨Sum.inl ⟨0,h⟩⟩
    have h₁ : Measurable fun (x : Fin (size ω n) → ℝ × ProbabilityMeasure S) (i : Fin n ⊕ Fin (distinctCount (prefixSample n ω))) => (x (finSumFinEquiv i)).1 :=
      Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply _)
    have h₂ : Measurable fun (x : Fin (size ω n) → ℝ × ProbabilityMeasure S) (i : Fin n ⊕ Fin (distinctCount (prefixSample n ω))) => (x (finSumFinEquiv i)).2 :=
      Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply _)
    rw [funext (assemble_eq G ω h)]
    exact measurable_mixture.comp ((measurable_proportions.comp h₁).prodMk h₂)
  · have h₁ : assemble G ω n = fun _ => (⟨G,hG⟩ : ProbabilityMeasure S) := funext fun x => dite_eq_right h
    rw [h₁]
    exact measurable_const

/-- The posterior distribution is the image of independent variables. -/
theorem map_assemble_eq_speciesPosterior_prefixSample [MeasurableEq S] {n : ℕ} (hn : 0 < n) :
    (rowLaw (shapes s ω) (laws s G ω) n).map (assemble G ω n) =
      speciesPosterior (pitmanYorWeights s) G n (prefixSample n ω) := by
  have : Nonempty (Fin n ⊕ Fin (distinctCount (prefixSample n ω))) := ⟨Sum.inl ⟨0,hn⟩⟩
  rw [posterior_cellMixture_eq s G hn]
  let a := cellShape s (prefixSample n ω)
  let ρ := cellLaws s G (prefixSample n ω)
  have h₁ : (rowLaw (shapes s ω) (laws s G ω) n).map (fun x i => x (finSumFinEquiv i)) = Measure.pi fun i => (gammaCell (a i)).prod (ρ i) := by
    unfold rowLaw
    rw [pi_reindex_eq]
    refine congrArg Measure.pi (funext fun i => ?_)
    unfold shapes laws
    rw [Equiv.symm_apply_apply]
  have h₂ := (measurePreserving_arrowProdEquivProdArrow ℝ (ProbabilityMeasure S) (Fin n ⊕ Fin (distinctCount (prefixSample n ω))) (fun i => gammaCell (a i)) ρ).map_eq
  have hr : Measurable fun (x : Fin (size ω n) → ℝ × ProbabilityMeasure S) (i : Fin n ⊕ Fin (distinctCount (prefixSample n ω))) => x (finSumFinEquiv i) := Measurable.of_eval fun i => measurable_pi_apply _
  have h₃ : mixtureLaw a ρ = (((Measure.pi fun i => gammaCell (a i)).prod (Measure.pi ρ)).map (Prod.map proportions id)).map mixture := by
    unfold mixtureLaw dirichletLaw
    rw [← Measure.map_prod_map _ _ measurable_proportions measurable_id,Measure.map_id]
  rw [h₃,← h₂,← h₁,Measure.map_map (MeasurableEquiv.measurable _) hr,Measure.map_map (measurable_proportions.prodMap measurable_id) ((MeasurableEquiv.measurable _).comp hr),
    Measure.map_map measurable_mixture ((measurable_proportions.prodMap measurable_id).comp ((MeasurableEquiv.measurable _).comp hr))]
  refine congrArg (fun T => Measure.map T _) (funext fun x => ?_)
  exact assemble_eq G ω hn x

variable {T : Type*} {f : T → S → ℝ} {F : S → ℝ} {s G ω}

/-- The center of the array is the center of the posterior distribution. -/
theorem center_eq (hf : Envelope F f G) {n : ℕ} (hn : 0 < n) (t : T) : DirichletAverages.center (shapes s ω) (laws s G ω) (fun P t => cutMean F (f t) P) n t = posteriorCenter s G (f t) (prefixSample n ω) := by
  have hK := distinctCount_pos hn (prefixSample n ω)
  have h₁ := sum_cells s G ω (fun b ρ => (b : ℝ)*∫ P, cutMean F (f t) P ∂ρ) n
  have h₂ : ∑ i, (shapes s ω n i : ℝ) = s.concentration+n := by
    have h := cellShape_sum s hn (prefixSample n ω)
    rw [NNReal.coe_sum] at h
    exact (Equiv.sum_comp finSumFinEquiv.symm fun i => (cellShape s (prefixSample n ω) i : ℝ)).trans h
  have h₃ (k : Fin (distinctCount (prefixSample n ω))) : ∫ P, cutMean F (f t) P ∂processLaw s G k = ∫ x, f t x ∂G := by
    unfold processLaw
    split_ifs <;> exact hf.process_mean_eq _ t
  have h₄ (y : S) :=
      integral_dirac_pointMass_eq hf.envelope_measurable (hf.measurable t) (u := fun x => x)
        measurable_id y
  simp only [h₃,h₄] at h₁
  unfold DirichletAverages.center posteriorCenter
  rw [h₁,h₂,← Finset.sum_mul,processShape_sum s hK]
  refine congrArg (fun z => (z+(s.concentration+distinctCount (prefixSample n ω)*s.discount)*∫ x, f t x ∂G)/(s.concentration+n)) ?_
  exact observationShape_sum s (prefixSample n ω) (f t)

theorem ae_fst_nonneg_and_integrable_snd (hf : Envelope F f G) (n : ℕ) :
    ∀ᵐ x ∂rowLaw (shapes s ω) (laws s G ω) n, ∀ i, 0 ≤ (x i).1 ∧
      Integrable F ((x i).2 : Measure S) := by
  refine ae_all_iff.mpr fun i => ?_
  have h₁ : ∀ᵐ P : ProbabilityMeasure S ∂laws s G ω n i, Integrable F (P : Measure S) := by
    refine law_cases (p := fun ρ => ∀ᵐ P : ProbabilityMeasure S ∂ρ, Integrable F (P : Measure S)) (fun y => ?_) (fun r => process_integrable r G (hf.square.integrable one_le_two)) n i
    refine (ae_dirac_iff (measurableSet_integrable hf.envelope_measurable)).mpr ?_
    exact integrable_dirac' hf.envelope_measurable.stronglyMeasurable (by finiteness)
  have h₂ : ∀ᵐ z ∂(gammaCell (shapes s ω n i)).prod (laws s G ω n i), 0 ≤ z.1 ∧ Integrable F (z.2 : Measure S) :=
    (Measure.quasiMeasurePreserving_fst.ae ((gammaCell_support _).mono fun _ h => h.1)).and (Measure.quasiMeasurePreserving_snd.ae h₁)
  exact (measurePreserving_eval (fun i => (gammaCell (shapes s ω n i)).prod (laws s G ω n i)) i).quasiMeasurePreserving.ae h₂

/-- The integral under the random measure is a weighted average. -/
theorem cutMean_eq (hf : Envelope F f G) {n : ℕ} (hn : 0 < n)
    {x : Fin (size ω n) → ℝ × ProbabilityMeasure S}
      (hx : ∀ i, 0 ≤ (x i).1 ∧ Integrable F ((x i).2 : Measure S)) (hs : 0 < ∑ i, (x i).1) (t : T) :
    cutMean F (f t) (assemble G ω n x) = (∑ i, (x i).1*cutMean F (f t) (x i).2)/∑ i, (x i).1 := by
  have : Nonempty (Fin n ⊕ Fin (distinctCount (prefixSample n ω))) := ⟨Sum.inl ⟨0,hn⟩⟩
  let e : Fin n ⊕ Fin (distinctCount (prefixSample n ω)) ≃ Fin (size ω n) := finSumFinEquiv
  have h₁ : ∑ j, (x (e j)).1 = ∑ i, (x i).1 := Equiv.sum_comp e fun i => (x i).1
  have h₂ : assemble G ω n x = mixture (proportions fun i => (x (e i)).1,fun i => (x (e i)).2) := assemble_eq G ω hn x
  have h₃ : (proportions fun i => (x (e i)).1) = fun i => (x (e i)).1/∑ i, (x i).1 := funext fun i => congrArg ((x (e i)).1/·) h₁
  rw [h₂,h₃,
      cutMean_eq_sum (F := F) (fun i => div_nonneg (hx _).1 hs.le)
        (by rw [← Finset.sum_div,h₁,div_self hs.ne']) (fun i => (hx _).2) (hf.measurable t)
          (hf.bound t)]
  rw [Finset.sum_div]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => div_mul_eq_mul_div (x (e i)).1 (∑ i, (x i).1) (cutMean F (f t) (x (e i)).2)) ?_
  exact Equiv.sum_comp e fun i => (x i).1*cutMean F (f t) (x i).2/∑ i, (x i).1

/-- The scaled and centered integrals of the class of functions. -/
def posteriorProcess (s : StickParameters) (G : Measure S) (F : S → ℝ) (f : T → S → ℝ) (ω : ℕ → S) (n : ℕ) (P : ProbabilityMeasure S) : LInf T :=
  toLInf fun t => √(n : ℝ)*(cutMean F (f t) P-posteriorCenter s G (f t) (prefixSample n ω))

/-- A weak limit of the scaled averages is a weak limit under the posterior distribution. -/
theorem weakConv_speciesPosterior_prefixSample [StandardBorelSpace S] (hf : Envelope F f G)
    {W : Measure (LInf T)} [IsProbabilityMeasure W]
    (hW : WeakConv (fun n => rowLaw (shapes s ω) (laws s G ω) n) (fun n x => toLInf (scaledAverage (shapes s ω) (laws s G ω) (fun P t => cutMean F (f t) P) n x)) atTop W) :
    WeakConv (fun n => speciesPosterior (pitmanYorWeights s) G n (prefixSample n ω)) (posteriorProcess s G F f ω) atTop W := by
  obtain ⟨u,h₁,h₂⟩ := StandardBorelSpace.polish (α := ProbabilityMeasure S)
  have h₃ : WeakConv (fun n => rowLaw (shapes s ω) (laws s G ω) n) (fun n x => posteriorProcess s G F f ω n (assemble G ω n x)) atTop W := by
    refine hW.of_distTendstoOuterProb fun ε hε => ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    symm
    have hs : 0 < ∑ i, (shapes s ω n i : ℝ) := by
      have h := cellShape_sum s hn (prefixSample n ω)
      rw [NNReal.coe_sum] at h
      rw [show ∑ i, (shapes s ω n i : ℝ) = s.concentration+n from (Equiv.sum_comp finSumFinEquiv.symm fun i => (cellShape s (prefixSample n ω) i : ℝ)).trans h]
      exact total_pos s hn
    refine measure_mono_null (fun x hx => ?_)
        (ae_iff.mp
          ((ae_fst_nonneg_and_integrable_snd (s := s) (ω := ω) hf n).and
            (total_positive (ρ := laws s G ω) hs)))
    intro h₄
    have h₅ : ε < dist (toLInf (scaledAverage (shapes s ω) (laws s G ω) (fun P t => cutMean F (f t) P) n x)) (posteriorProcess s G F f ω n (assemble G ω n x)) := hx
    have h₆ : scaledAverage (shapes s ω) (laws s G ω) (fun P t => cutMean F (f t) P) n x = fun t => √(n : ℝ)*(cutMean F (f t) (assemble G ω n x)-posteriorCenter s G (f t) (prefixSample n ω)) := by
      funext t
      rw [cutMean_eq hf hn h₄.1 h₄.2,← center_eq hf hn]
      rfl
    unfold posteriorProcess at h₅
    rw [h₆,dist_self] at h₅
    exact h₅.not_gt hε
  have h₄ := WeakTools.weakConv_map (Λ := fun _ => ProbabilityMeasure S) (fun n => measurable_assemble G ω n) h₃
  intro g
  refine (h₄ g).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [map_assemble_eq_speciesPosterior_prefixSample s G ω hn]

/-- The covariance of the limit. -/
def limitCovariance (s : StickParameters) (G P₀ : Measure S) (ξ : ℝ) (g h : S → ℝ) : ℝ := secondLimit s G P₀ ξ g h-firstLimit s G P₀ ξ g*firstLimit s G P₀ ξ h

/-- The limit for finitely many functions along a good data sequence. -/
theorem GoodPath.exists_finite_limit [StandardBorelSpace S] [Nonempty T] [Finite T] {P₀ : Measure S}
    {ξ : ℝ} (hf : Envelope F f G) (h : GoodPath s F f P₀ ω ξ) :
    ∃ W : Measure (LInf T), IsProbabilityMeasure W ∧ (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1-ε) ≤ W K) ∧
      (∀ k (c : Fin k → T), W.map (coordVec c) = multivariateGaussian 0 (Matrix.of fun j l => limitCovariance s G P₀ ξ (f (c j)) (f (c l)))) ∧
      WeakConv (fun n => speciesPosterior (pitmanYorWeights s) G n (prefixSample n ω)) (posteriorProcess s G F f ω) atTop W := by
  obtain ⟨W,h₁,h₂,h₃,h₄⟩ := (h.conditions hf).exists_finite_limit
  exact ⟨W,h₁,h₂,h₃,weakConv_speciesPosterior_prefixSample hf h₄⟩

end NonparametricBayes.PosteriorArray
end
