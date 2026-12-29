/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.OneStepTheorem
public import NonparametricBayes.Semiparametric.JointGaussian

/-! # Joint limits for several one-step functionals
An extension of Yiu, Fong, Holmes, and Rousseau, JRSS-B 87 (2025), Theorem 1, pp. 1032–1033, to finitely many functionals at the same time. Each functional satisfies the assumptions of `one_step_bernstein_von_mises` on the same sets `H n`. The corrected draws use the same draw from the initial posterior and the same Bayesian bootstrap for all functionals. The limit is the centered normal law whose covariance matrix has the entries `∫ ψ₀ i * ψ₀ j`. The assumptions pass to linear combinations.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.OneStep

open LaplaceTransform BridgeLimit FractionalPosterior LaplaceVector

variable {Z : Type*} [MeasurableSpace Z] {P : Measure Z} [IsProbabilityMeasure P] {Θ : ℕ → Type*} {J : Type*} [Fintype J]
  {χ : J → ∀ n, Θ n → ℝ} {χ₀ : J → ℝ} {ψ : J → ∀ n, Θ n → Z → ℝ} {ψ₀ : J → Z → ℝ} {H : ∀ n, Set (Θ n)}

/-- A common constant for the weights of a linear combination. -/
theorem exists_weight_budget (t : J → ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ (∑ j, |t j|)*δ ≤
    ε := by
  have h : 0 ≤ ∑ j, |t j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨ε/(∑ j, |t j|+1),by positivity,?_⟩
  rw [mul_div_assoc',div_le_iff₀ (by positivity)]
  nlinarith

theorem weighted_le (t : J → ℝ) {f : J → ℝ} {δ : ℝ} (h : ∀ j, |f j| ≤ δ) : |∑ j, t j*f j| ≤
    (∑ j, |t j|)*δ := by
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)

theorem NoBias.sum (hψ : ∀ j n, ∀ θ ∈ H n, MemLp (ψ j n θ) 2 P) (h : ∀ j, NoBias P (χ j) (χ₀ j) (ψ j) H) (t : J → ℝ) :
    NoBias P (fun n θ => ∑ j, t j*χ j n θ) (∑ j, t j*χ₀ j) (fun n θ z => ∑ j, t j*ψ j n θ z) H := by
  intro ε hε
  obtain ⟨δ,hδ,hb⟩ := exists_weight_budget t hε
  filter_upwards [eventually_all.mpr fun j => h j δ hδ] with n hn θ hθ
  refine le_trans (le_of_eq ?_) ((weighted_le t fun j => hn j θ hθ).trans hb)
  rw [integral_finsetSum _ fun j _ => ((hψ j n θ hθ).integrable one_le_two).const_mul _]
  simp_rw [integral_const_mul]
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

theorem InfluenceProcess.sum (hψ : ∀ j n, ∀ θ ∈ H n, MemLp (ψ j n θ) 2 P) (hψ₀ : ∀ j, MemLp (ψ₀ j) 2 P) (h : ∀ j, InfluenceProcess P (ψ j) (ψ₀ j) H) (t : J → ℝ) :
    InfluenceProcess P (fun n θ z => ∑ j, t j*ψ j n θ z) (fun z => ∑ j, t j*ψ₀ j z) H := by
  intro ε hε
  obtain ⟨δ,hδ,hb⟩ := exists_weight_budget t hε
  filter_upwards [eventually_all.mpr fun j => h j δ hδ] with p hp θ hθ
  refine le_trans (le_of_eq ?_) ((weighted_le t fun j => hp j θ hθ).trans ?_)
  · have e (z : Z) : ∑ j, t j*ψ j p.1 θ z-∑ j, t j*ψ₀ j z = ∑ j, t j*(ψ j p.1 θ z-ψ₀ j z) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [e]
    have hi (j) : Integrable (fun z => ψ j p.1 θ z-ψ₀ j z) P := ((hψ j _ θ hθ).sub (hψ₀ j)).integrable one_le_two
    rw [integral_finsetSum _ fun j _ => (hi j).const_mul _]
    simp_rw [integral_const_mul]
    rw [Finset.sum_comm,Finset.mul_sum,← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]
    ring
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb (sqrt_nonneg _)

omit [IsProbabilityMeasure P] in
theorem InfluenceDistance.sum (hψ : ∀ j n, ∀ θ ∈ H n, MemLp (ψ j n θ) 2 P) (hψ₀ : ∀ j, MemLp (ψ₀ j) 2 P) (h : ∀ j, InfluenceDistance P (ψ j) (ψ₀ j) H) (t : J → ℝ) :
    InfluenceDistance P (fun n θ z => ∑ j, t j*ψ j n θ z) (fun z => ∑ j, t j*ψ₀ j z) H := by
  intro ε hε
  have hT : 0 ≤ ∑ j, t j^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hδ : 0 < ε/√((∑ j, t j^2)*Fintype.card J+1) := by positivity
  filter_upwards [eventually_all.mpr fun j => h j _ hδ] with n hn θ hθ
  have hi (j) : Integrable (fun z => (ψ j n θ z-ψ₀ j z)^2) P := ((hψ j n θ hθ).sub (hψ₀ j)).integrable_sq
  calc ∫ z, (∑ j, t j*ψ j n θ z-∑ j, t j*ψ₀ j z)^2 ∂P
      ≤ ∫ z, (∑ j, t j^2)*∑ j, (ψ j n θ z-ψ₀ j z)^2 ∂P := by
        refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((integrable_finsetSum _ fun j _ => hi j).const_mul _) (.of_forall fun z => ?_)
        change (∑ j, t j*ψ j n θ z-∑ j, t j*ψ₀ j z)^2 ≤ _
        rw [← Finset.sum_sub_distrib]
        simp_rw [← mul_sub]
        exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (∑ j, t j^2)*∑ j, ∫ z, (ψ j n θ z-ψ₀ j z)^2 ∂P := by rw [integral_const_mul,integral_finsetSum _ fun j _ => hi j]
    _ ≤ (∑ j, t j^2)*∑ _j : J, (ε/√((∑ j, t j^2)*Fintype.card J+1))^2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hn j θ hθ) hT
    _ = ((∑ j, t j^2)*Fintype.card J)/((∑ j, t j^2)*Fintype.card J+1)*ε^2 := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,div_pow,sq_sqrt (by positivity)]
        ring
    _ ≤ ε^2 := mul_le_of_le_one_left (sq_nonneg _) ((div_le_one (by positivity)).mpr (by linarith))

variable [∀ n, MeasurableSpace (Θ n)] [DecidableEq J]

/-- An extension of Theorem 1 of Yiu, Fong, Holmes, and Rousseau to finitely many functionals. The measure `G p` is the initial posterior, and `Q p` is the Bayesian bootstrap. The joint law of the corrected draws converges weakly in outer probability. -/
theorem tendsto_familyLaw {G : ∀ p : Σ n : ℕ, Fin n → Z, Measure (Θ p.1)}
    [∀ p, IsProbabilityMeasure (G p)]
    {Q : (Σ n : ℕ, Fin n → Z) → Measure (ProbabilityMeasure Z)} [∀ p, IsProbabilityMeasure (Q p)]
    (hQ : ∀ᶠ p in outerLimit atTop (fun n => Measure.pi fun _ : Fin n => P), IsDirichletProcess (∑ i, Measure.dirac (p.2 i)) (Q p))
    (hχ : ∀ j n, Measurable (χ j n)) (hψ : ∀ j n, Measurable (Function.uncurry (ψ j n))) (hψ₁ : ∀ j n, ∀ θ ∈ H n, MemLp (ψ j n θ) 2 P)
    (hψ₀ : ∀ j, Measurable (ψ₀ j)) (hψ₂ : ∀ j, MemLp (ψ₀ j) 2 P) (h₀ : ∀ j, ∫ z, ψ₀ j z ∂P = 0) (hH : ∀ n, MeasurableSet (H n))
    (hmass : Tendsto (fun p : Σ n : ℕ, Fin n → Z => G p (H p.1)) (outerLimit atTop fun n => Measure.pi fun _ : Fin n => P) (𝓝 1))
    (ha : ∀ j, NoBias P (χ j) (χ₀ j) (ψ j) H) (hb : ∀ j, InfluenceDistance P (ψ j) (ψ₀ j) H) (hc : ∀ j, InfluenceProcess P (ψ j) (ψ₀ j) H) :
    Tendsto (fun p : Σ n : ℕ, Fin n → Z => familyLaw ((G p).prod (Q p)) fun j =>
      (((measurable_corrected (hχ j p.1) (hψ j p.1)).sub_const (χ₀ j+empirical (ψ₀ j) p.2)).const_mul √p.1))
      (outerLimit atTop fun n => Measure.pi fun _ : Fin n => P) (𝓝 (gaussianLaw (moments P ψ₀))) := by
  refine tendsto_joint_normal (moments_posSemidef hψ₂) fun t => ?_
  rw [dotProduct_mulVec_moments_eq hψ₂]
  have hm (n) : Measurable (Function.uncurry fun θ z => ∑ j, t j*ψ j n θ z) := Finset.measurable_sum _ fun j _ => (hψ j n).const_mul (t j)
  have hs := one_step_bernstein_von_mises (P := P) (G := G) (Q := Q) (H := H) (χ := fun n θ => ∑ j, t j*χ j n θ) (χ₀ := ∑ j, t j*χ₀ j)
    (ψ := fun n θ z => ∑ j, t j*ψ j n θ z) (ψ₀ := fun z => ∑ j, t j*ψ₀ j z) hQ (fun n => Finset.measurable_sum _ fun j _ => (hχ j n).const_mul (t j)) hm
    (fun n θ hθ => memLp_finsetSum _ fun j _ => (hψ₁ j n θ hθ).const_mul (t j)) (Finset.measurable_sum _ fun j _ => (hψ₀ j).const_mul (t j))
    (memLp_finsetSum _ fun j _ => (hψ₂ j).const_mul (t j)) (by
      rw [integral_finsetSum _ fun j _ => ((hψ₂ j).integrable one_le_two).const_mul _]
      simp_rw [integral_const_mul,h₀,mul_zero,Finset.sum_const_zero]) hH hmass (NoBias.sum hψ₁ ha t) (InfluenceDistance.sum hψ₁ hψ₂ hb t) (InfluenceProcess.sum hψ₁ hψ₂ hc t)
  refine hs.congr' ?_
  filter_upwards [hQ] with p hp
  refine (projected_eq_law _ _ t _ ?_).symm
  have hm₁ (j) := ((measurable_corrected (hχ j p.1) (hψ j p.1)).sub_const (χ₀ j+empirical (ψ₀ j) p.2)).const_mul √p.1
  have hm₂ := ((measurable_corrected (Finset.measurable_fun_sum Finset.univ fun j _ => (hχ j p.1).const_mul (t j)) (hm p.1)).sub_const
    (∑ j, t j*χ₀ j+empirical (fun z => ∑ j, t j*ψ₀ j z) p.2)).const_mul √p.1
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hm₂ (Finset.measurable_fun_sum Finset.univ fun j _ => (hm₁ j).const_mul (t j)))).mpr
    (.of_forall fun θ => ?_)
  filter_upwards [ae_all_iff.mpr fun j => draw_integrable hp (counts_integrable p.2 ((hψ j p.1).comp (measurable_prodMk_left (x := θ))))] with q hq
  have e₁ : atMeasure (fun z => ∑ j, t j*ψ j p.1 θ z) q = ∑ j, t j*atMeasure (ψ j p.1 θ) q := by
    unfold atMeasure
    have hi (j) : Integrable (fun z => ψ j p.1 θ z) q := hq j
    rw [integral_finsetSum _ fun j _ => (hi j).const_mul (t j)]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  have e₂ : empirical (fun z => ∑ j, t j*ψ₀ j z) p.2 = ∑ j, t j*empirical (ψ₀ j) p.2 := by
    simp only [empirical]
    rw [Finset.sum_comm,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]; ring
  simp only [corrected,e₁,e₂]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

end NonparametricBayes.OneStep
