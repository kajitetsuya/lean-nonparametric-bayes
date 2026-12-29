/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.GammaThickness
public import NonparametricBayes.Dirichlet.ThickGeometry

/-! # Lower bounds on Dirichlet neighborhoods
A normalized-gamma proof for GV (2017), Lemma G.13, p. 568.
The total shape may vary, and the minimum-coordinate scale δ is
kept distinct from the ℓ¹ approximation scale ε.
-/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes

variable {I : Type*} [Fintype I]

theorem le_dirichlet_thickness_product (a : I → ℝ≥0) (x : I → ℝ)
    {δ ε M G : ℝ} (ha : ∀ i, 0 < a i) (hm : ∀ i, (a i : ℝ) ≤ M)
    (hg : ∀ i, Real.Gamma ((a i : ℝ)+1) ≤ G)
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hk : Fintype.card I * δ ≤ ε) (he : ε ≤ 1/2) :
    (∏ i, ENNReal.ofReal ((a i : ℝ)/G * ((δ/2)^M / 2) * Real.exp (-2) * (δ/4))) ≤
      dirichletLaw a (thickRegion x ε δ) := by
  let U := fun i => Ioo (x i+3*δ/4) (x i+δ)
  let P := fun i => gammaCell (a i)
  have hu (i) : x i ∈ Icc 0 1 :=
    ⟨hx i, (Finset.single_le_sum (f := x) (fun j _ => hx j) (Finset.mem_univ i)).trans_eq hs⟩
  rw [dirichletLaw, Measure.map_apply measurable_proportions (measurableSet_thickRegion _ _ _)]
  calc
    _ ≤ ∏ i, P i (U i) := Finset.prod_le_prod fun i _ =>
      le_gammaCell_interval (ha i) (hm i) (hg i) (hu i) hd hd'
    _ = Measure.pi P (univ.pi U) := (Measure.pi_pi _ _).symm
    _ ≤ _ := measure_mono (fun y hy => proportions_mem_thickRegion hx hs hd hk he
      (fun i => hy i (mem_univ i)))

omit [Fintype I] in
/-- A single constant works simultaneously for all finite dimensions
and all shape vectors bounded above by M. -/
theorem dirichlet_thickness_uniform {M : ℝ} (hM : 0 < M) :
    ∃ c : ℝ, 0 < c ∧ ∀ {I : Type*} [Fintype I] (a : I → ℝ≥0) (x : I → ℝ)
      {δ ε L : ℝ}, 0 < L → (∀ i, L ≤ a i) → (∀ i, (a i : ℝ) ≤ M) →
      (∀ i, 0 ≤ x i) → (∑ i, x i = 1) → 0 < δ → δ ≤ 1 → Fintype.card I * δ ≤ ε →
      ε ≤ 1/2 → ENNReal.ofReal ((c * L * δ^(M+1)) ^ Fintype.card I) ≤
        dirichletLaw a (thickRegion x ε δ) := by
  obtain ⟨G,hG,hg⟩ := exists_gamma_add_one_le hM
  let c := Real.exp (-2) / (8 * G * (2:ℝ)^M)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,?_⟩
  intro J _ a x δ ε L hL hl hm hx hs hd hd' hk he
  have ha (i) : 0 < a i := by exact_mod_cast (hL.trans_le (hl i))
  have hh := le_dirichlet_thickness_product a x ha hm
    (fun i => hg _ (hL.trans_le (hl i)) (hm i)) hx hs hd hd' hk he
  apply le_trans _ hh
  rw [ENNReal.ofReal_pow (by positivity : 0 ≤ c * L * δ^(M+1)),
    ← Finset.card_univ, ← Finset.prod_const]
  apply Finset.prod_le_prod
  intro i _
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ c * (a i : ℝ) * δ^(M+1) := by gcongr; exact hl i
    _ = _ := by
      unfold c
      rw [Real.rpow_add hd, Real.rpow_one, Real.div_rpow hd.le (by norm_num)]
      field_simp
      ring

end NonparametricBayes
