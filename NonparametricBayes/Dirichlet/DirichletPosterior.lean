/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.DirichletConjugacy
public import NonparametricBayes.Posterior.Atom

/-!
# Dirichlet conjugacy at a positive sampling atom
GV (2017), Proposition G.8, p. 566. Constants independent of the parameter
are allowed, so ordered data and the corresponding count likelihood can use
the same theorem. Density identities need hold only prior-almost everywhere.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
namespace NonparametricBayes
variable {I : Type*} [Fintype I]

/-- A single impossible label annihilates the likelihood on the Dirichlet face. -/
theorem categoricalWeight_ae_eq_zero {a : I → ℝ≥0} (ha : ∃ i, 0 < a i)
    {l : List I} {j : I} (hj : j ∈ l) (hz : a j = 0) :
    categoricalWeight l =ᵐ[dirichletLaw a] 0 := by
  filter_upwards [dirichletLaw_onFace ha] with x hx
  have hh : x j = 0 := le_antisymm (le_of_not_gt (fun he => by
    have h := (hx.2 j).2.mp he
    simp [hz] at h)) (hx.2 j).1
  change (l.map (fun i => ENNReal.ofReal (x i))).prod = 0
  exact List.prod_eq_zero (List.mem_map.mpr ⟨j, hj, by simp [hh]⟩)

/-- A zero-shape observation makes the fallback observable. -/
theorem weightedUpdate_dirichlet_impossible {a : I → ℝ≥0} (ha : ∃ i, 0 < a i)
    {l : List I} {j : I} (hj : j ∈ l) (hz : a j = 0) (F : Measure (I → ℝ)) :
    weightedUpdate (dirichletLaw a) (categoricalWeight l) F = F := by
  have he := lintegral_eq_zero_of_ae_eq_zero (categoricalWeight_ae_eq_zero ha hj hz)
  simp [weightedUpdate, he]

/-- Every posterior version has the count-increment law whenever every
observed category has positive prior shape. No statement at predictive-null
observations is needed. -/
theorem IsPosterior.eq_dirichletLaw [DecidableEq I] {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X]
    {a : I → ℝ≥0} {K : Kernel (I → ℝ) X} [IsMarkovKernel K]
    {R : Kernel X (I → ℝ)} [IsMarkovKernel R]
    (hR : IsPosterior (dirichletLaw a) K R)
    (x : X) (l : List I) (ha : ∀ i ∈ l, 0 < a i) {b : ℝ≥0∞} (hb : b ∈ Ioo 0 ∞)
    (hk : ∀ᵐ p ∂dirichletLaw a, K p {x} = b * categoricalWeight l p) :
    R x = dirichletLaw (fun i => a i + l.count i) := by
  obtain ⟨c,hc,h⟩ := exists_dirichlet_weighted_list a l ha
  have hz : (∫⁻ p, categoricalWeight l p ∂dirichletLaw a) = c := by
    simpa using h (fun _ => 1) measurable_const
  have ht : (∫⁻ p, K p {x} ∂dirichletLaw a) = b * c := by
    rw [lintegral_congr_ae hk, lintegral_const_mul' _ _ hb.2.ne, hz]
  have hn : (∫⁻ p, K p {x} ∂dirichletLaw a) ≠ 0 := by rw [ht]; exact mul_ne_zero hb.1.ne' hc.1.ne'
  rw [← weightedUpdate_dirichlet a l ha (dirichletLaw a)]
  ext s hs
  have hu : (∫⁻ p, categoricalWeight l p ∂dirichletLaw a) ∈ Ioo 0 ∞ := hz.symm ▸ hc
  rw [hR.apply_atom_eq hn hs, ht, lintegral_congr_ae (ae_restrict_of_ae hk),
    lintegral_const_mul' _ _ hb.2.ne, weightedUpdate_apply hu hs, hz,
    ENNReal.mul_div_mul_left _ _ hb.1.ne' hb.2.ne]

end NonparametricBayes
