/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.ParameterPosterior
public import NonparametricBayes.PolyaTree.TreeConjugacy
public import NonparametricBayes.PolyaTree.TreeLogMoment

/-! # Strong variation consistency for symmetric binary trees
GV (2017), Theorem 7.16, pp. 175–176. We require only
summable reciprocal shapes and absolute continuity of the
truth. There is no KL bound in either direction.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
namespace NonparametricBayes
variable {a : ℕ → ℝ≥0}

def symmetricShapes (a : ℕ → ℝ≥0) (l : List Bool) (_ : Bool) := a l.length

theorem tree_flow_ae (ha : ∀ i, 0 < a i) :
    ∀ᵐ u ∂symmetricTreePrior Bool a,
      BinaryFlow (binaryMass (dirichletTree Bool u)) (fun l => u l false) := by
  have hh (l) : ∃ i, 0 < symmetricShapes a l i := ⟨false,ha _⟩
  filter_upwards [treePrior_faces hh,dirichletTree_split hh] with u hu hv
  let Q := dirichletTree Bool u
  refine ⟨(binaryMass_flow Q).1,?_⟩
  intro l
  obtain ⟨hp,_,h1,h2⟩ := (binaryMass_flow Q).2 l
  have hs := hu l
  have ht : u l false ∈ Icc (0:ℝ) 1 :=
    ⟨(hs.2 false).1,(Finset.single_le_sum (f := u l) (fun i _ => (hs.2 i).1)
      (Finset.mem_univ false)).trans_eq hs.1⟩
  have he : binaryMass Q (false::l) = binaryMass Q l * u l false := by
    obtain ⟨x,hx⟩ := binaryCell_nonempty (false::l)
    have hxl := hx
    rw [binaryCell_cons] at hxl
    have h0 := binaryCell_path x l.length
    have h3 := binaryCell_path x (l.length+1)
    rw [show pathNode x l.length = l from hxl.1] at h0
    rw [show pathNode x (l.length+1) = false::l from hx] at h3
    unfold binaryMass Measure.real Q
    rw [h0,h3,hv,show pathNode x l.length = l from hxl.1,
      show x l.length = false from hxl.2,ENNReal.toReal_mul,ENNReal.toReal_ofReal ht.1]
  refine ⟨hp,ht,he,?_⟩
  change binaryMass Q (true::l) = binaryMass Q l*(1-u l false)
  linarith

theorem symmetricTree_dominates (ha : ∀ i, 0 < a i)
    (hs : Summable (fun i => (a i:ℝ)⁻¹)) :
    ∀ᵐ u ∂symmetricTreePrior Bool a, uniformPaths Bool ≪ dirichletTree Bool u := by
  filter_upwards [tree_inverse_ae ha hs (P := uniformPaths Bool) Measure.AbsolutelyContinuous.rfl,
    symmetricTree_ac Bool ha hs] with u hu hh
  let Q := dirichletTree Bool u
  let M := uniformPaths Bool
  have hm : Measurable (fun x => (Q.rnDeriv M x)⁻¹) := (Measure.measurable_rnDeriv _ _).inv
  change M ≪ Q
  rw [← Measure.withDensity_rnDeriv_eq Q M hh]
  apply Measure.ae_le_iff_absolutelyContinuous.mp
  intro s ht
  have he := (ae_withDensity_iff (p := fun x => x ∈ s) (Measure.measurable_rnDeriv Q M)).mp ht
  filter_upwards [he,ae_lt_top hm hu] with x hx hq using hx (ENNReal.inv_lt_top.mp hq).ne'

variable {P : Measure (ℕ → Bool)} [IsProbabilityMeasure P]

theorem tree_predictive_domination (ha : ∀ i, 0 < a i)
    (hs : Summable (fun i => (a i:ℝ)⁻¹)) (hp : P ≪ uniformPaths Bool) (n : ℕ) :
    sampleLaw P n ≪ binaryTreeExperiment n ∘ₘ symmetricTreePrior Bool a := by
  apply ac_predictive_of_mass
  intro hz
  obtain ⟨u,hu,hbad⟩ := ((symmetricTree_dominates ha hs).and
    (measure_eq_zero_iff_ae_notMem.mp hz)).exists
  exact hbad (ac_pi (fun _ : Fin n => hp.trans hu))

theorem updatedTree_dominated (ha : ∀ i, 0 < a i)
    (hs : Summable (fun i => (a i:ℝ)⁻¹)) (hp : P ≪ uniformPaths Bool) (n : ℕ) :
    ∀ᵐ y ∂sampleLaw P n, updatedTree (symmetricShapes a) n y ≪ symmetricTreePrior Bool a := by
  refine (tree_predictive_domination ha hs hp n).ae_le ?_
  have hr := updatedTree_isPosterior (a := symmetricShapes a) (fun l _ => ha _) n
  refine hr.ac_prior (ν := sampleLaw (uniformPaths Bool) n) ?_
  filter_upwards [symmetricTree_ac Bool ha hs] with u hu using ac_pi fun _ : Fin n => hu

theorem updatedTree_strong_variation (ha : ∀ i, 0 < a i)
    (hs : Summable (fun i => (a i:ℝ)⁻¹)) (hp : P ≪ uniformPaths Bool) :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => P), ∀ ε > 0,
      Tendsto (fun n => updatedTree (symmetricShapes a) n (prefixSample n x)
        {u | ε ≤ tvDist P (dirichletTree Bool u)}) atTop (𝓝 0) := by
  refine tv_of_dirichlet_updates hp (dirichletTree Bool) (z := fun l u => u l)
    (fun _ => measurable_pi_apply _) ha hs (fun n => ⇑(updatedTree (symmetricShapes a) n)) ?_
  refine ae_all_iff.mpr fun n => ?_
  filter_upwards [(prefix_preserving P n).quasiMeasurePreserving.ae
    (updatedTree_dominated ha hs hp n)] with x hx
  refine ⟨hx.ae_le ((symmetricTree_ac Bool ha hs).and (tree_flow_ae ha)),?_⟩
  intro l
  rw [updatedTree_apply,treePrior,Measure.infinitePi_map_eval]
  rfl

end NonparametricBayes
