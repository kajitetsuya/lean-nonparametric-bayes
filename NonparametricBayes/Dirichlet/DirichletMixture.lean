/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.GammaVector
public import NonparametricBayes.Dirichlet.GammaRatio

/-! # Mixing independent Dirichlet vectors
GV (2017), Proposition G.10, p. 567. Zero coordinates and overlapping
faces are allowed. Both total shapes are positive.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace NonparametricBayes

variable {I : Type*} [Fintype I]

/-- Draw two proportions and their radial components, then normalize
the sum of the two independent gamma vectors. -/
theorem dirichlet_pool_gamma_eq (a b : I → ℝ≥0) :
    (((dirichletLaw a).prod (dirichletLaw b)).prod
      ((gammaCell (∑ i, a i)).prod (gammaCell (∑ i, b i)))).map
        (fun z => proportions (restoreMass (z.1.1,z.2.1) + restoreMass (z.1.2,z.2.2))) =
      dirichletLaw (a+b) := by
  let S := (dirichletLaw a).prod (gammaCell (∑ i, a i))
  let T := (dirichletLaw b).prod (gammaCell (∑ i, b i))
  have he := measurePreserving_regroup (dirichletLaw a) (dirichletLaw b)
    (gammaCell (∑ i, a i)) (gammaCell (∑ i, b i))
  let F := fun z : (I → ℝ) × (I → ℝ) => z.1 + z.2
  have hf : Measurable F := measurable_fst.add measurable_snd
  have h : ((S.prod T).map (Prod.map restoreMass restoreMass)).map F =
      Measure.pi (fun i => gammaCell ((a+b) i)) := by
    rw [← Measure.map_prod_map _ _ measurable_restoreMass measurable_restoreMass]
    unfold S T
    rw [map_restoreMass_eq_pi_gammaCell, map_restoreMass_eq_pi_gammaCell]
    exact map_fst_eq_pi_gammaCell _ _
  conv_rhs => rw [dirichletLaw]
  rw [← h, show S.prod T = _ from he.map_eq.symm,
    Measure.map_map (measurable_restoreMass.prodMap measurable_restoreMass) he.measurable,
    Measure.map_map hf ((measurable_restoreMass.prodMap measurable_restoreMass).comp he.measurable),
    Measure.map_map measurable_proportions (hf.comp
      ((measurable_restoreMass.prodMap measurable_restoreMass).comp he.measurable))]
  rfl

/-- Scalar convex mixture, with first coordinate weight v. -/
def convexVector (z : ((I → ℝ) × (I → ℝ)) × ℝ) : I → ℝ :=
  z.2 • z.1.1 + (1-z.2) • z.1.2

omit [Fintype I] in
theorem measurable_convexVector : Measurable (convexVector (I := I)) := by
  apply Measurable.of_eval
  intro i
  simp only [convexVector, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fun_prop

theorem proportions_eq_convexVector (x y : I → ℝ) (hx : ∑ i, x i = 1) (hy : ∑ i, y i = 1)
    {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    proportions (restoreMass (x,t) + restoreMass (y,u)) =
      convexVector ((x,y),gammaShare (u,t)) := by
  funext i
  simp only [proportions, restoreMass, Pi.add_apply, Finset.sum_add_distrib, ← Finset.sum_mul,
    hx, hy, one_mul, convexVector, gammaShare, Pi.smul_apply, smul_eq_mul]
  rw [add_comm u t]
  field_simp
  ring

theorem map_convexVector_eq_dirichletLaw (a b : I → ℝ≥0)
    (ha : 0 < ∑ i, a i) (hb : 0 < ∑ i, b i) :
    (((dirichletLaw a).prod (dirichletLaw b)).prod
      (betaMeasure (∑ i, a i : ℝ≥0) (∑ i, b i : ℝ≥0))).map convexVector =
      dirichletLaw (a+b) := by
  let P := (dirichletLaw a).prod (dirichletLaw b)
  let G := (gammaCell (∑ i, a i)).prod (gammaCell (∑ i, b i))
  have hg : G.map (gammaShare ∘ Prod.swap) =
      betaMeasure (∑ i, a i : ℝ≥0) (∑ i, b i : ℝ≥0) := by
    rw [← Measure.map_map measurable_gammaShare measurable_swap]
    unfold G
    rw [Measure.prod_swap, map_gammaShare_eq_betaMeasure hb ha]
  have hf := measurable_gammaShare.comp measurable_swap
  have he : (P.prod G).map (Prod.map id (gammaShare ∘ Prod.swap)) =
      P.prod (betaMeasure (∑ i, a i : ℝ≥0) (∑ i, b i : ℝ≥0)) := by
    rw [← Measure.map_prod_map _ _ measurable_id hf, Measure.map_id, hg]
  have hs (c : I → ℝ≥0) (hc : 0 < ∑ i, c i) :
      ∀ᵐ x ∂dirichletLaw c, ∑ i, x i = 1 := by
    have hp : ∃ i, 0 < c i := by
      by_contra! h
      exact hc.ne' (Finset.sum_eq_zero fun i _ => le_antisymm (h i) bot_le)
    exact (dirichletLaw_onFace hp).mono fun _ h => h.1
  have hv : ∀ᵐ z ∂P, (∑ i, z.1 i) = 1 ∧ (∑ i, z.2 i) = 1 :=
    (Measure.quasiMeasurePreserving_fst.ae (hs a ha)).and
      (Measure.quasiMeasurePreserving_snd.ae (hs b hb))
  have hw : ∀ᵐ z ∂G, 0 < z.1 ∧ 0 < z.2 :=
    (Measure.quasiMeasurePreserving_fst.ae ((gammaCell_support _).mono fun _ h => h.2.mpr ha)).and
      (Measure.quasiMeasurePreserving_snd.ae ((gammaCell_support _).mono fun _ h => h.2.mpr hb))
  rw [← he, Measure.map_map measurable_convexVector (measurable_id.prodMap hf),
    ← dirichlet_pool_gamma_eq]
  apply Measure.map_congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hv,
    Measure.quasiMeasurePreserving_snd.ae hw] with z hz hz'
  exact (proportions_eq_convexVector z.1.1 z.1.2 hz.1 hz.2 hz'.1 hz'.2).symm

end NonparametricBayes
