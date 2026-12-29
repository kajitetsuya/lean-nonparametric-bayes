/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.BridgeInnovation

/-! # All finite-level tests of the Gaussian bridge
Castillo (2017), Theorem 3, pp. 2080–2081. The variance is the
second moment under the actual path law minus its squared mean.
This joint identification uses every vector of step heights.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace NonparametricBayes

theorem sum_shallow_succ (n : ℕ) (f : List Bool → ℝ) :
    ∑ l ∈ shallowNodes Bool (n+1), f l =
      (∑ l ∈ shallowNodes Bool n, f l) + ∑ l ∈ binaryLevel n, f l := by
  have he : shallowNodes Bool (n+1) = shallowNodes Bool n ∪ binaryLevel n := by
    ext l
    simp only [shallowNodes,Set.Finite.mem_toFinset,Set.mem_ofPred_eq,Finset.mem_union,
      mem_binaryLevel_iff_length_eq]
    omega
  have hd : Disjoint (shallowNodes Bool n) (binaryLevel n) := by
    apply Finset.disjoint_left.mpr
    intro l hl hk
    simp [shallowNodes,mem_binaryLevel_iff_length_eq.mp hk] at hl
  rw [he,Finset.sum_union hd]

theorem sum_shallow_extend (n : ℕ) (v u : List Bool → Bool → ℝ)
    (f : List Bool → (Bool → ℝ) → ℝ) :
    (∑ l ∈ shallowNodes Bool (n+1), f l (if l.length = n then u l else v l)) =
      (∑ l ∈ shallowNodes Bool n, f l (v l)) + ∑ l ∈ binaryLevel n, f l (u l) := by
  rw [sum_shallow_succ]
  congr 1
  · refine Finset.sum_congr rfl fun l hl => ?_
    have hh : l.length < n := by simpa [shallowNodes] using hl
    rw [ite_eq_right hh.ne]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [ite_eq_left (mem_binaryLevel_iff_length_eq.mp hl)]

variable (P : Measure (ℕ → Bool)) [IsProbabilityMeasure P]

def levelVariance (n : ℕ) (w : List Bool → ℝ) :=
  (∑ l ∈ binaryLevel n, binaryMass P l * (w l)^2) -
    (∑ l ∈ binaryLevel n, binaryMass P l * w l)^2

theorem exists_sum_binaryLevel_eq_sum_shallowNodes (n : ℕ) (w : List Bool → ℝ) :
    ∃ v : List Bool → Bool → ℝ,
      (∀ z, (∑ l ∈ binaryLevel n, w l * bridgeMass P z l) =
        ∑ l ∈ shallowNodes Bool n, pairContrast (v l) (z l)) ∧
      levelVariance P n w = ∑ l ∈ shallowNodes Bool n, ∑ b, (v l b)^2 := by
  induction n generalizing w with
  | zero =>
    have h0 : shallowNodes Bool 0 = ∅ := by ext; simp [shallowNodes]
    refine ⟨0,?_⟩
    simp [h0,binaryLevel_zero,bridgeMass,levelVariance,(binaryFlow_binaryMass P).1]
  | succ n ih =>
    obtain ⟨v,hv,hs⟩ := ih (mergeTest P w)
    let u := fun l => innovationWeights P l (w (false::l)-w (true::l))
    refine ⟨fun l => if l.length = n then u l else v l,?_,?_⟩
    · intro z
      rw [sum_binaryLevel_succ,sum_shallow_extend n v u (fun l x => pairContrast x (z l)),← hv,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => bridgeMass_add_bridgeMass_eq_mergeTest P w l z
    rw [sum_shallow_extend n v u (fun _ x => ∑ b, (x b)^2),← hs]
    unfold levelVariance
    rw [sum_binaryLevel_succ,sum_binaryLevel_succ]
    simp_rw [merge_first_eq P w,merge_second_eq P w]
    rw [Finset.sum_add_distrib]
    unfold u
    ring

theorem bridge_contrasts_charFun_eq (n : ℕ) (w : List Bool → ℝ) (t : ℝ) :
    charFun ((normalRows (List Bool)).map
      (fun z => ∑ l ∈ binaryLevel n, w l * bridgeMass P z l)) t =
      Complex.exp (-((levelVariance P n w : ℂ)*t^2/2)) := by
  obtain ⟨v,hv,hs⟩ := exists_sum_binaryLevel_eq_sum_shallowNodes P n w
  rw [funext hv,hs,normalRows_charFun_eq]

end NonparametricBayes
