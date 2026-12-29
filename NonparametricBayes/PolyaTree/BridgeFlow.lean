/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.CoupledCounts
public import NonparametricBayes.PolyaTree.HaarDeviation

/-! # Linearized path probabilities and Haar coordinates
Castillo (2017), Theorem 3, pp. 2080–2081. Along paths of
correct visit frequencies the coupled first-order fluctuations
obey one recursion, simultaneously for every finite word.
Our left-minus-right Haar basis reverses both coordinate signs
relative to p. 2077.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Real Topology
namespace NonparametricBayes

def bridgeMass (P : Measure (ℕ → Bool)) (z : List Bool → Bool → ℝ) : List Bool → ℝ
  | [] => 0
  | false::l => bridgeMass P z l*binaryTransition P l + binaryMass P l*gaussianSplit P z l
  | true::l => bridgeMass P z l*(1-binaryTransition P l) + binaryMass P l*(-gaussianSplit P z l)

/-- The Haar coefficients of the Brownian bridge of `P` built from the normal array `z`. -/
def bridgeHaar (P : Measure (ℕ → Bool)) (z : List Bool → Bool → ℝ) :=
  haarMass (bridgeMass P z)

variable {P : Measure (ℕ → Bool)} [IsProbabilityMeasure P]

theorem rootExpansion_binaryMass {u v q r : ℕ → List Bool → ℝ} {z : List Bool → Bool → ℝ}
    (hq : ∀ n, BinaryFlow (q n) (u n)) (hr : ∀ n, BinaryFlow (r n) (v n))
    (h : ∀ l, RootExpansion (fun n => u n l) (fun n => v n l)
      (binaryTransition P l) (gaussianSplit P z l)) (l : List Bool) :
    RootExpansion (fun n => q n l) (fun n => r n l) (binaryMass P l) (bridgeMass P z l) := by
  induction l with
  | nil =>
    simp_rw [fun n => (hq n).1,fun n => (hr n).1,(binaryFlow_binaryMass P).1,bridgeMass]
    exact RootExpansion.const _
  | cons i l ih =>
    cases i
    · simp_rw [fun n => ((hq n).2 l).2.2.1,fun n => ((hr n).2 l).2.2.1,
        ((binaryFlow_binaryMass P).2 l).2.2.1,bridgeMass]
      exact ih.mul (h l)
    simp_rw [fun n => ((hq n).2 l).2.2.2,fun n => ((hr n).2 l).2.2.2,
      ((binaryFlow_binaryMass P).2 l).2.2.2,bridgeMass]
    have ht := (RootExpansion.const 1).sub (h l)
    rw [zero_sub] at ht
    exact ih.mul ht

theorem rootExpansion_haarMass {q r : ℕ → List Bool → ℝ} {p g : List Bool → ℝ}
    (h : ∀ l, RootExpansion (fun n => q n l) (fun n => r n l) (p l) (g l))
    (l : List Bool) :
    RootExpansion (fun n => haarMass (q n) l) (fun n => haarMass (r n) l)
      (haarMass p l) (haarMass g l) := by
  have hh := (RootExpansion.const ((√2)^l.length)).mul ((h (false::l)).sub (h (true::l)))
  rw [zero_mul,zero_add] at hh
  exact hh

theorem CorrectFrequencies.tendsto_posteriorHaar {x : ℕ → ℕ → Bool} (h : CorrectFrequencies P x)
    (hp : ∀ l, 0 < binaryMass P l) {a : ℕ → ℝ≥0} (ha : ∀ j, 0 < a j)
    {u : SplitInput} (hu : GoodInput u)
    (hf : ∀ n, BinaryFlow (binaryMass (dirichletTree Bool (coupledSplits (prefixSample n x) u)))
      (fun l => coupledSplits (prefixSample n x) u l false)) (l : List Bool) :
    Tendsto (fun n => posteriorHaar a (prefixSample n x) (coupledSplits (prefixSample n x) u) l)
      atTop (𝓝 (bridgeHaar P (normalArray u) l)) :=
  (rootExpansion_haarMass
      (rootExpansion_binaryMass hf (fun n => binaryFlow_meanPosteriorLaw ha (prefixSample n x))
    (h.rootExpansion_coupledSplits hp a hu)) l).2

theorem ae_binaryFlow_binaryPrior {b : List Bool → Bool → ℝ≥0} (hh : ∀ l, ∃ i, 0 < b l i) :
    ∀ᵐ u ∂treePrior b,
      BinaryFlow (binaryMass (dirichletTree Bool u)) (fun l => u l false) := by
  filter_upwards [ae_onFace_treePrior hh,ae_measure_dirichletTree_pathCell_eq hh] with u hu hv
  let Q := dirichletTree Bool u
  refine ⟨(binaryFlow_binaryMass Q).1,?_⟩
  intro l
  obtain ⟨hp,_,h1,h2⟩ := (binaryFlow_binaryMass Q).2 l
  have hs := hu l
  have ht : u l false ∈ Icc (0:ℝ) 1 :=
    ⟨(hs.2 false).1,(Finset.single_le_sum (f := u l) (fun i _ => (hs.2 i).1)
      (Finset.mem_univ false)).trans_eq hs.1⟩
  have he : binaryMass Q (false::l) = binaryMass Q l * u l false := by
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

theorem ae_binaryFlow_updated {a : ℕ → ℝ≥0} (ha : ∀ j, 0 < a j) {n : ℕ} (y : TreeData n) :
    ∀ᵐ u ∂updatedTree (symmetricShapes a) n y,
      BinaryFlow (binaryMass (dirichletTree Bool u)) (fun l => u l false) :=
  ae_binaryFlow_binaryPrior (b := updatedNodeShape (symmetricShapes a) y)
    (fun l => ⟨false,add_pos_of_pos_of_nonneg (ha l.length) (by positivity)⟩)

theorem ae_ae_tendsto_posteriorHaar (hp : ∀ l, 0 < binaryMass P l)
    {a : ℕ → ℝ≥0} (ha : ∀ j, 0 < a j) :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => P), ∀ᵐ u ∂splitInputLaw a, ∀ l,
      Tendsto (fun n => posteriorHaar a (prefixSample n x) (coupledSplits (prefixSample n x) u) l)
        atTop (𝓝 (bridgeHaar P (normalArray u) l)) := by
  filter_upwards [correctFrequencies_ae P] with x hx'
  have he : ∀ᵐ u ∂splitInputLaw a, ∀ n,
      BinaryFlow (binaryMass (dirichletTree Bool (coupledSplits (prefixSample n x) u)))
        (fun l => coupledSplits (prefixSample n x) u l false) := by
    refine ae_all_iff.mpr fun n => ?_
    have hm : Measurable (coupledSplits (prefixSample n x)) :=
      (measurable_coupledSplits n).comp measurable_prodMk_left
    have hv := ae_binaryFlow_updated ha (prefixSample n x)
    rw [← map_coupledSplits_eq_updatedTree] at hv
    exact ae_of_ae_map hm.aemeasurable hv
  filter_upwards [he,ae_goodInput_splitInput a] with u hu hv
  exact hx'.tendsto_posteriorHaar hp ha hv hu

end NonparametricBayes
