/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.UnequalBase
public import NonparametricBayes.PolyaTree.CodedConsistency

/-! # Consistency of Pólya trees with unequal shapes
GV (2017), Theorem 7.16, pp. 175–176 has equal shapes on each level. The result here extends it to unequal shapes and is not stated there. It allows shapes that differ within a node and between the nodes of one level. The true law only needs a density with respect to the prior mean, and the conclusion holds almost surely for every version of the posterior. Equal shapes on each level give the earlier theorem.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes

variable {a : List Bool → Bool → ℝ≥0} {r : ℕ → ℝ≥0} {δ : ℝ≥0}

theorem ae_binaryFlow_unequal (ha : ∀ l, ∃ i, 0 < a l i) :
    ∀ᵐ u ∂treePrior a, BinaryFlow (binaryMass (dirichletTree Bool u)) (fun l => u l false) := by
  filter_upwards [ae_onFace_treePrior ha,ae_measure_dirichletTree_pathCell_eq ha] with u hu hv
  let Q := dirichletTree Bool u
  refine ⟨(binaryFlow_binaryMass Q).1,?_⟩
  intro l
  obtain ⟨hp,_,h1,h2⟩ := (binaryFlow_binaryMass Q).2 l
  have hs := hu l
  have ht : u l false ∈ Icc (0:ℝ) 1 :=
    ⟨(hs.2 false).1,(Finset.single_le_sum (f := u l) (fun i _ => (hs.2 i).1)
      (Finset.mem_univ false)).trans_eq hs.1⟩
  have he : binaryMass Q (false::l) = binaryMass Q l*u l false := by
    obtain ⟨x,hx⟩ := binaryCell_nonempty (false::l)
    have hxl := hx
    rw [binaryCell_cons] at hxl
    have h0 := binaryCell_eq_pathCell x l.length
    have h3 := binaryCell_eq_pathCell x (l.length+1)
    rw [show pathNode x l.length = l from hxl.1] at h0
    rw [show pathNode x (l.length+1) = false::l from hx] at h3
    unfold binaryMass Measure.real Q
    rw [h0,h3,hv,show pathNode x l.length = l from hxl.1,
      show x l.length = false from hxl.2,ENNReal.toReal_mul,ENNReal.toReal_ofReal ht.1]
  refine ⟨hp,ht,he,?_⟩
  change binaryMass Q (true::l) = binaryMass Q l*(1-u l false)
  linarith

variable {P : Measure (ℕ → Bool)} [IsProbabilityMeasure P]

/-- Concentration of the updated tree in total variation. -/
theorem ae_tendsto_unequal_strong_variation (h : BalancedShapes a r δ) (hp : P ≪ treeBase a) :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => P), ∀ ε > 0,
      Tendsto (fun n => updatedTree a n (prefixSample n x)
        {u | ε ≤ tvDist P (dirichletTree Bool u)}) atTop (𝓝 0) := by
  refine ae_tendsto_measure_setOf_le_tvDist_of_unequal_updates h hp (binaryFlow_treeBase h)
      (dirichletTree Bool) (z := fun l u => u l)
    (fun _ => measurable_pi_apply _) (fun n => ⇑(updatedTree a n)) fun n y => ?_
  rw [updatedTree_apply]
  refine ⟨ae_binaryFlow_unequal fun l => ⟨false,?_⟩,fun l => ?_⟩
  · have := h.pos l false
    unfold updatedNodeShape
    positivity
  rw [treePrior,Measure.infinitePi_map_eval]

/-- The binary tree prior with arbitrary shapes, as a law on probability measures. -/
abbrev unequalLawPrior (a : List Bool → Bool → ℝ≥0) := (treePrior a).map (treeLawMap Bool)

def unequalPosterior (a : List Bool → Bool → ℝ≥0) (n : ℕ) := (updatedTree a n).map (treeLawMap Bool)

instance isMarkovKernel_unequalPosterior (n : ℕ) : IsMarkovKernel (unequalPosterior a n) :=
  Kernel.IsMarkovKernel.map _ measurable_treeLawMap

theorem unequalPosterior_isPosterior (h : BalancedShapes a r δ) (n : ℕ) :
    IsPosterior (unequalLawPrior a) (sampleIID (ℕ → Bool) n) (unequalPosterior a n) :=
  (updatedTree_isPosterior h.pos n).map_parameter measurable_treeLawMap (L := sampleIID (ℕ → Bool) n) (fun _ => rfl)

theorem absolutelyContinuous_unequal_predictive (h : BalancedShapes a r δ) (hp : P ≪ treeBase a)
    (n : ℕ) :
    sampleLaw P n ≪ sampleIID (ℕ → Bool) n ∘ₘ unequalLawPrior a := by
  have he : sampleIID (ℕ → Bool) n ∘ₘ unequalLawPrior a = binaryTreeExperiment n ∘ₘ treePrior a := by
    ext s hs
    rw [Measure.bind_apply hs (sampleIID (ℕ → Bool) n).aemeasurable,unequalLawPrior,
      lintegral_map ((sampleIID (ℕ → Bool) n).measurable_coe hs) measurable_treeLawMap,
      Measure.bind_apply hs (binaryTreeExperiment n).aemeasurable]
    rfl
  rw [he]
  apply absolutelyContinuous_bind_of_mass
  intro hz
  obtain ⟨u,hu,hbad⟩ :=
      ((ae_absolutelyContinuous_treeBase h).and (measure_eq_zero_iff_ae_notMem.mp hz)).exists
  exact hbad (absolutelyContinuous_pi (fun _ : Fin n => hp.trans hu))

/-- Consistency in total variation for every version of the posterior. -/
theorem unequal_tree_consistency (h : BalancedShapes a r δ) (hp : P ≪ treeBase a)
    {R : ∀ n, Kernel (TreeData n) (ProbabilityMeasure (ℕ → Bool))} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior (unequalLawPrior a) (sampleIID (ℕ → Bool) n) (R n)) :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => P), ∀ ε > 0,
      Tendsto (fun n => R n (prefixSample n x)
        {q : ProbabilityMeasure (ℕ → Bool) | ε ≤ tvDist P (q : Measure (ℕ → Bool))}) atTop (𝓝 0) := by
  have := probabilityLaw_countablyGenerated (ℕ → Bool)
  have he : ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => P),
      ∀ n, R n (prefixSample n x) = unequalPosterior a n (prefixSample n x) := by
    refine ae_all_iff.mpr fun n => ?_
    exact (measurePreserving_prefix P n).quasiMeasurePreserving.ae
      ((hR n).ae_eq (unequalPosterior_isPosterior h n)
        (absolutelyContinuous_unequal_predictive h hp n))
  filter_upwards [he,ae_tendsto_unequal_strong_variation h hp] with x hx hu
  intro ε hε
  refine (hu ε hε).congr fun n => ?_
  rw [hx n,unequalPosterior,Kernel.map_apply' _ measurable_treeLawMap _
    (measurableSet_le measurable_const (measurable_tv_law P))]
  rfl

theorem balancedShapes_symmetricShapes_of_levels {r : ℕ → ℝ≥0} (hr : ∀ i, 0 < r i)
    (hs : Summable (fun i => (r i:ℝ)⁻¹)) :
    BalancedShapes (symmetricShapes r) r 2⁻¹ where
  share_pos := by positivity
  floor_pos := hr
  summable := hs
  floor l := by
    rw [Fintype.sum_bool]
    exact le_add_of_nonneg_left zero_le
  share l i := by
    rw [Fintype.sum_bool]
    change (2:ℝ≥0)⁻¹*(r l.length+r l.length) ≤ r l.length
    rw [← two_mul,inv_mul_cancel_left₀ two_ne_zero]

/-- Shapes that center the prior at arbitrary splits `m`, with total `r n` on level `n`. -/
def centeredShapes (r : ℕ → ℝ≥0) (m : List Bool → ℝ≥0) (l : List Bool) (i : Bool) : ℝ≥0 :=
  bif i then r l.length*(1-m l) else r l.length*m l

theorem balancedShapes_centeredShapes_and_shapeMean_eq_of_center {r : ℕ → ℝ≥0} (hr : ∀ i, 0 < r i)
    (hs : Summable (fun i => (r i:ℝ)⁻¹))
    {m : List Bool → ℝ≥0} (hδ : 0 < δ) (hm : ∀ l, δ ≤ m l ∧ δ ≤ 1-m l) :
    BalancedShapes (centeredShapes r m) r δ ∧ ∀ l, shapeMean (centeredShapes r m) l = m l := by
  have ht (l) : ∑ i, centeredShapes r m l i = r l.length := by
    have h1 : m l ≤ 1 := (tsub_pos_iff_lt.mp (hδ.trans_le (hm l).2)).le
    rw [Fintype.sum_bool]
    change r l.length*(1-m l)+r l.length*m l = _
    rw [← mul_add,tsub_add_cancel_of_le h1,mul_one]
  refine ⟨⟨hδ,hr,hs,fun l => (ht l).ge,fun l i => ?_⟩,fun l => ?_⟩
  · rw [ht,mul_comm]
    cases i
    · exact mul_le_mul' le_rfl (hm l).1
    exact mul_le_mul' le_rfl (hm l).2
  have h0 : (r l.length:ℝ) ≠ 0 := by exact_mod_cast (hr l.length).ne'
  rw [shapeMean,shapeSize,ht]
  change ((r l.length*m l : ℝ≥0):ℝ)/_ = _
  rw [NNReal.coe_mul,mul_div_cancel_left₀ _ h0]

/-- Equal shapes on each level give back the earlier theorem. -/
theorem ae_tendsto_symmetric_of_unequal {r : ℕ → ℝ≥0} (hr : ∀ i, 0 < r i)
    (hs : Summable (fun i => (r i:ℝ)⁻¹)) (hp : P ≪ uniformPaths Bool)
    {R : ∀ n, Kernel (TreeData n) (ProbabilityMeasure (ℕ → Bool))} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior (binaryLawPrior r) (sampleIID (ℕ → Bool) n) (R n)) :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => P), ∀ ε > 0,
      Tendsto (fun n => R n (prefixSample n x)
        {q : ProbabilityMeasure (ℕ → Bool) | ε ≤ tvDist P (q : Measure (ℕ → Bool))}) atTop (𝓝 0) :=
  unequal_tree_consistency (balancedShapes_symmetricShapes_of_levels hr hs)
      (by rw [← treeBase_eq_uniformPaths hr] at hp; exact hp) hR

variable {X : Type*} [mX : MeasurableSpace X]
    {μ P : Measure X} [IsProbabilityMeasure P]
    {π : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure π] {code : X → ℕ → Bool}

/-- Consistency in total variation for a sample space whose σ-field is generated by a binary coding. The coded base law only needs a density with respect to the prior mean. -/
theorem coded_unequal_consistency (h : BalancedShapes a r δ)
    (hc : Measurable code) (hg : mX = MeasurableSpace.pi.comap code)
    (hμ : μ.map code ≪ treeBase a)
    (hπ : π.map (fun q => ProbabilityMeasure.map q code) = unequalLawPrior a)
    (hp : P ≪ μ)
    {R : ∀ n : ℕ, Kernel (Fin n → X) (ProbabilityMeasure X)} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior π (sampleIID X n) (R n)) :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => P), ∀ ε > 0,
      Tendsto (fun n => R n (prefixSample n x)
        {q : ProbabilityMeasure X | ε ≤ tvDist P (q : Measure X)}) atTop (𝓝 0) := by
  have := probabilityLaw_countablyGenerated (ℕ → Bool)
  let f := fun q : ProbabilityMeasure X => q.map code
  have hf : Measurable f := by
    refine Measurable.subtype_mk (Measure.measurable_of_measurable_coe
      (fun q : ProbabilityMeasure X => (q : Measure X).map code) ?_)
    intro s hs
    simp_rw [Measure.map_apply hc hs]
    exact (sampleOnce X).measurable_coe (hc hs)
  let T := P.map code
  have ht : IsProbabilityMeasure T := ⟨by
    unfold T
    rw [Measure.map_apply hc MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have hd : T ≪ treeBase a := (hp.map hc).trans hμ
  let E := fun n (y : Fin n → X) (i : Fin n) => code (y i)
  have he (n) : Measurable (E n) := Measurable.of_eval fun _ => hc.comp (measurable_pi_apply _)
  have heq : ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => P), ∀ n,
      (R n (prefixSample n x)).map f = unequalPosterior a n (E n (prefixSample n x)) := by
    refine ae_all_iff.mpr fun n => ?_
    have hw : IsPosterior (π.map f) (sampleIID (ℕ → Bool) n) (unequalPosterior a n) := by
      have hh := unequalPosterior_isPosterior h n
      unfold IsPosterior at hh ⊢
      rw [show π.map f = _ from hπ]
      exact hh
    have hq (q : ProbabilityMeasure X) :
        (sampleIID X n q).map (E n) = sampleIID (ℕ → Bool) n (f q) :=
      Measure.pi_map_pi (μ := fun _ : Fin n => (q : Measure X)) (f := fun _ => code)
        (fun _ => hc.aemeasurable)
    have hu : (sampleLaw P n).map (E n) ≪ sampleIID (ℕ → Bool) n ∘ₘ π.map f := by
      rw [show π.map f = _ from hπ]
      have hv : (sampleLaw P n).map (E n) = sampleLaw T n :=
        Measure.pi_map_pi (μ := fun _ : Fin n => P) (f := fun _ => code) (fun _ => hc.aemeasurable)
      rw [hv]
      exact absolutelyContinuous_unequal_predictive h hd n
    exact (measurePreserving_prefix P n).quasiMeasurePreserving.ae
      (posterior_generating_map hf (he n) (generating_map_product_eq hc hg _) hq (hR n) hw hu)
  let c := fun (x : ℕ → X) (i : ℕ) => code (x i)
  have hcm : Measurable c := Measurable.of_eval fun _ => hc.comp (measurable_pi_apply _)
  have hct : (Measure.infinitePi (fun _ : ℕ => P)).map c = Measure.infinitePi (fun _ : ℕ => T) :=
    Measure.infinitePi_map_pi _ (f := fun _ => code) (fun _ => hc)
  have hn := unequal_tree_consistency h hd (unequalPosterior_isPosterior h)
  rw [← hct] at hn
  filter_upwards [heq,ae_of_ae_map hcm.aemeasurable hn] with x hx hu
  intro ε hε
  let A := {q : ProbabilityMeasure (ℕ → Bool) | ε ≤ tvDist T (q : Measure (ℕ → Bool))}
  have hA : MeasurableSet A := measurableSet_le measurable_const (measurable_tv_law T)
  have hB : {q : ProbabilityMeasure X | ε ≤ tvDist P (q : Measure X)} = f ⁻¹' A := by
    ext q
    change ε ≤ tvDist P (q : Measure X) ↔
      ε ≤ tvDist (P.map code) ((q : Measure X).map code)
    rw [tvDist_generating_map hc hg]
  refine (hu ε hε).congr fun n => ?_
  rw [hB,← Measure.map_apply hf hA,hx n]
  rfl

/-- Equal shapes on each level give back `polyaTree_consistency`. -/
theorem ae_tendsto_coded_symmetric_of_unequal {r : ℕ → ℝ≥0} (hr : ∀ i, 0 < r i)
    (hs : Summable (fun i => (r i:ℝ)⁻¹))
    (hc : Measurable code) (hg : mX = MeasurableSpace.pi.comap code)
    (hμ : μ.map code = uniformPaths Bool)
    (hπ : π.map (fun q => ProbabilityMeasure.map q code) = binaryLawPrior r) (hp : P ≪ μ)
    {R : ∀ n : ℕ, Kernel (Fin n → X) (ProbabilityMeasure X)} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior π (sampleIID X n) (R n)) :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => P), ∀ ε > 0,
      Tendsto (fun n => R n (prefixSample n x)
        {q : ProbabilityMeasure X | ε ≤ tvDist P (q : Measure X)}) atTop (𝓝 0) :=
  coded_unequal_consistency (a := symmetricShapes r)
      (balancedShapes_symmetricShapes_of_levels hr hs) hc hg
    (hμ.trans (treeBase_eq_uniformPaths hr).symm).absolutelyContinuous hπ hp hR

end NonparametricBayes
end
