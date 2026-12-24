/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.StickSupport

/-! # Support from finite coordinate laws
GV (2017), Lemma 3.4, p. 31. Passing from finite neighborhoods to the
product topology works without countability assumptions on the state space.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace NonparametricBayes
variable {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X] {P : Measure Ω}

/-- Positive probability in every prefix neighborhood implies the same
statement on the infinite product. -/
theorem positive_product_of_prefix {Z : Ω → ℕ → X} {z : ℕ → X}
    (h : ∀ n : ℕ, ∀ U ∈ 𝓝 (fun i : Fin n => z i.val),
      0 < P ((fun ω (i : Fin n) => Z ω i.val) ⁻¹' U))
    {U : Set (ℕ → X)} (hU : U ∈ 𝓝 z) : 0 < P (Z ⁻¹' U) := by
  rw [nhds_pi, Filter.mem_pi] at hU
  obtain ⟨s,hs,t,ht,hu⟩ := hU
  obtain ⟨m,hm⟩ := hs.bddAbove
  let T := fun i : Fin (m+1) => t i.val
  have hT : univ.pi T ∈ 𝓝 (fun i : Fin (m+1) => z i.val) := by
    rw [nhds_pi]
    exact Filter.pi_mem_pi finite_univ fun i _ => ht _
  apply (h _ _ hT).trans_le
  apply measure_mono
  intro ω hω
  apply hu
  intro i hi
  exact hω (⟨i, Nat.lt_succ_of_le (hm hi)⟩ : Fin (m+1)) (mem_univ _)

/-- Independent coordinates need only marginal neighborhood positivity.
The index type can be uncountable. -/
theorem positive_product_of_independent {I : Type*} [MeasurableSpace X] [OpensMeasurableSpace X]
    {Z : I → Ω → X} {z : I → X} (hi : iIndepFun Z P)
    (h : ∀ i, ∀ U ∈ 𝓝 (z i), 0 < P (Z i ⁻¹' U))
    {U : Set (I → X)} (hU : U ∈ 𝓝 z) : 0 < P ((fun ω i => Z i ω) ⁻¹' U) := by
  classical
  rw [nhds_pi, Filter.mem_pi] at hU
  obtain ⟨s,hs,t,ht,hu⟩ := hU
  have hh : 0 < P (⋂ i ∈ hs.toFinset, Z i ⁻¹' interior (t i)) := by
    rw [hi.measure_inter_preimage_eq_mul _ (sets := fun i => interior (t i))
      (fun _ _ => isOpen_interior.measurableSet)]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
      (h i _ (interior_mem_nhds.mpr (ht i))).ne')
  apply hh.trans_le
  apply measure_mono
  intro ω hω
  apply hu
  intro i hi'
  exact interior_subset (show Z i ω ∈ interior (t i) from
    mem_iInter₂.mp hω i (hs.mem_toFinset.mpr hi'))

/-- Full support of every finite vector of breaks gives positive mass
in every ℓ¹ neighborhood of every probability vector. -/
theorem stick_l1_support_of_prefix {V : Ω → ℕ → ℝ}
    (hv : ∀ᵐ ω ∂P, ∀ i, V ω i ∈ Icc 0 1)
    (hf : ∀ n : ℕ, ∀ v : Fin n → ℝ, (∀ i, v i ∈ Icc 0 1) → ∀ U ∈ 𝓝 v,
      0 < P ((fun ω (i : Fin n) => V ω i.val) ⁻¹' U))
    {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : HasSum p 1) {ε : ℝ} (hε : 0 < ε) :
    0 < P {ω | (∑' i, |p i - stickWeight (V ω) i|) < ε} := by
  refine stick_l1_support hv (fun v h U hU => ?_) hp hs hε
  exact positive_product_of_prefix (fun n => hf n _ (fun i => h i.val)) hU

end NonparametricBayes
