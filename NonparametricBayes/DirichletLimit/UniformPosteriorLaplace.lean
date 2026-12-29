/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.DirichletLimit.OuterContraction
import NonparametricBayes.DirichletLimit.UniformLaplace

/-! # Uniform posterior Laplace transforms from the ordinary GC hypothesis
Ray and van der Vaart, EJS 15 (2021), Theorem 1, p. 2225.
The sampling space is arbitrary and a second moment suffices.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter Real
open scoped Topology ENNReal
namespace NonparametricBayes.DirichletDonsker
open BridgeLimit LaplaceTransform

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {G : X → ℝ} {F : Set (X → ℝ)}

theorem uniformLaw_iff (hi : ∀ f ∈ F, Integrable f P) :
    UniformLaw (canonLaw P) P canonSample F ↔ IsGlivenkoCantelli P F := by
  have hu (n : ℕ) (ω : ℕ → X) (f : X → ℝ) :
      empDev P canonSample n f ω = empirical f (row canonSample n ω) - ∫ z, f z ∂P := by
    rw [empDev,empirical,Finset.sum_range]
    rfl
  unfold IsGlivenkoCantelli UniformLaw
  rw [and_iff_right hi]
  simp only [hu,iSup_le_iff]

/-- No pointwise separability, measurability of class suprema, or lifting
existence hypothesis is required for closure under squaring. -/
theorem isGlivenkoCantelli_squares (hm : Measurable G) (hi : Integrable (fun x => G x ^ 2) P)
    (hf : ∀ f ∈ F, Measurable f) (hg : ∀ f ∈ F, ∀ z, |f z| ≤ G z)
    (h : IsGlivenkoCantelli P F) : IsGlivenkoCantelli P (squares F) := by
  have hi₁ := ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi).integrable
    (by norm_num)
  have hq : ∀ f ∈ squares F, Integrable f P := by
    rintro _ ⟨f,hf',rfl⟩
    exact square_integrable hi (hf f hf') (hg f hf')
  refine (uniformLaw_iff hq).mp (uniformLaw_squares (fun i =>
    ⟨measurable_canonSample i,map_canonSample P i⟩) (iIndepFun_canonSample P)
    hm hi hf h.1 hg ?_)
  intro k
  have hk := Contraction.contraction_gc hi₁ hg hf h (abs_clipped_le_abs_sub k) (clipped_zero k)
  exact (uniformLaw_iff hk.1).mpr hk

/-- A common real measurable bound, uniform in both the class and all
arguments in the closed interval of radius T. No positive base is required. -/
theorem uniformLaplace_canonLaw {α : Measure X} [IsFiniteMeasure α] {C c T : ℝ}
    (R : ∀ n, Kernel (Fin n → X) (ProbabilityMeasure X)) [∀ n, IsMarkovKernel (R n)]
    (hr : ∀ n, 0 < n → ∀ x, IsDirichletProcess (α + ∑ j, Measure.dirac (x j)) (R n x))
    (hm : Measurable G) (hp : ∀ z, 0 ≤ G z) (hi : Integrable (fun z => G z^2) P)
    (hf : ∀ f ∈ F, Measurable f) (hg : ∀ f ∈ F, ∀ z, |f z| ≤ G z)
    (h : IsGlivenkoCantelli P F) (he : EnvelopeTail α G C c)
    (hC : 0 ≤ C) (hc : 0 ≤ c) (hT : 0 < T) (hT' : c*T^2 < 1) :
    UniformLaplace (canonLaw P) P canonSample
      (fun n ω => R n (row canonSample n ω)) F T := by
  have hs := isGlivenkoCantelli_squares hm hi hf hg h
  exact uniform_laplaceTransform_limit (fun i => ⟨measurable_canonSample i,map_canonSample P i⟩)
    (iIndepFun_canonSample P) _ (fun n hn ω => hr n hn _) hm hp hi hf hg
    he hC hc hT hT' ((uniformLaw_iff h.1).mpr h) ((uniformLaw_iff hs.1).mpr hs)

end NonparametricBayes.DirichletDonsker
