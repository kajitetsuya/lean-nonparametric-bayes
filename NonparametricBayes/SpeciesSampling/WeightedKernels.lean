/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Posterior.FiniteExperiment
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! # Kernels with normalized densities, and products of marked points
Used for GV (2017), Theorem 14.56, p. 483. A weight on a kernel is divided by its total mass. A product of marked intensities with weights is split into the locations and the marks.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.WeightedKernels

variable {Θ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Y]

/-- The total weight at a parameter. -/
def mass (κ : Kernel Θ Y) (g : Θ × Y → ℝ≥0∞) (θ : Θ) : ℝ≥0∞ := ∫⁻ y, g (θ,y) ∂κ θ

theorem measurable_mass (κ : Kernel Θ Y) [IsSFiniteKernel κ] {g : Θ × Y → ℝ≥0∞} (hg : Measurable g) : Measurable (mass κ g) := hg.lintegral_kernel_prod_right'

/-- The kernel with a density proportional to the weight. If the total weight is zero or infinite, the value is a fixed point mass. -/
def normalized (κ : Kernel Θ Y) [IsSFiniteKernel κ] {g : Θ × Y → ℝ≥0∞} (hg : Measurable g) (y₀ : Y) : Kernel Θ Y where
  toFun := {θ | mass κ g θ ≠ 0 ∧ mass κ g θ ≠ ⊤}.piecewise (fun θ => (mass κ g θ)⁻¹ • (κ θ).withDensity fun y => g (θ,y)) (fun _ => Measure.dirac y₀)
  measurable' := by
    have hm := measurable_mass κ hg
    have hs : MeasurableSet {θ | mass κ g θ ≠ 0 ∧ mass κ g θ ≠ ⊤} := (hm (measurableSet_singleton 0).compl).inter (hm (measurableSet_singleton ⊤).compl)
    refine Measurable.piecewise hs (Measure.measurable_of_measurable_coe _ fun A hA => ?_) measurable_const
    simp only [smul_apply,smul_eq_mul]
    refine hm.inv.mul ?_
    simp_rw [withDensity_apply _ hA,← lintegral_indicator hA]
    have h : Measurable fun p : Θ × Y => (Prod.snd ⁻¹' A).indicator g p := hg.indicator (measurable_snd hA)
    exact h.lintegral_kernel_prod_right'

theorem normalized_of_eq {κ : Kernel Θ Y} [IsSFiniteKernel κ] {g : Θ × Y → ℝ≥0∞} (hg : Measurable g)
    (y₀ : Y) {θ : Θ} (h₀ : mass κ g θ ≠ 0) (h₁ : mass κ g θ ≠ ⊤) :
    normalized κ hg y₀ θ = (mass κ g θ)⁻¹ • (κ θ).withDensity fun y => g (θ,y) :=
  piecewise_eq_of_mem {θ | mass κ g θ ≠ 0 ∧ mass κ g θ ≠ ⊤} (fun θ => (mass κ g θ)⁻¹ • (κ θ).withDensity fun y => g (θ,y)) (fun _ => Measure.dirac y₀) ⟨h₀,h₁⟩

instance (κ : Kernel Θ Y) [IsSFiniteKernel κ] {g : Θ × Y → ℝ≥0∞} (hg : Measurable g) (y₀ : Y) : IsMarkovKernel (normalized κ hg y₀) := ⟨fun θ => by
  by_cases h : θ ∈ {θ | mass κ g θ ≠ 0 ∧ mass κ g θ ≠ ⊤}
  · rw [normalized_of_eq hg y₀ h.1 h.2]
    refine ⟨?_⟩
    rw [smul_apply,withDensity_apply _ .univ,Measure.restrict_univ,smul_eq_mul]
    exact ENNReal.inv_mul_cancel h.1 h.2
  · have h₁ : normalized κ hg y₀ θ = Measure.dirac y₀ := piecewise_eq_of_notMem {θ | mass κ g θ ≠ 0 ∧ mass κ g θ ≠ ⊤} (fun θ => (mass κ g θ)⁻¹ • (κ θ).withDensity fun y => g (θ,y)) (fun _ => Measure.dirac y₀) h
    rw [h₁]
    infer_instance⟩

/-- The weighted integral is the total weight times the mean under the normalized kernel. -/
theorem lintegral_weight {κ : Kernel Θ Y} [IsSFiniteKernel κ] {g : Θ × Y → ℝ≥0∞} (hg : Measurable g) (y₀ : Y) {θ : Θ} (h₁ : mass κ g θ ≠ ⊤) {f : Y → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, g (θ,y)*f y ∂κ θ = mass κ g θ*∫⁻ y, f y ∂normalized κ hg y₀ θ := by
  have hg' : Measurable fun y => g (θ,y) := hg.comp measurable_prodMk_left
  by_cases h₀ : mass κ g θ = 0
  · rw [h₀,zero_mul]
    have h₂ := (lintegral_eq_zero_iff hg').mp h₀
    refine (lintegral_congr_ae (h₂.mono fun y hy => ?_)).trans lintegral_zero
    rw [show g (θ,y) = 0 from hy,zero_mul]
  · rw [normalized_of_eq hg y₀ h₀ h₁,lintegral_smul_measure,
      lintegral_withDensity_eq_lintegral_mul _ hg' hf,smul_eq_mul,← mul_assoc,ENNReal.mul_inv_cancel
        h₀ h₁,one_mul]
    rfl

section Split
variable {S : Type*} [MeasurableSpace S]

/-- Independent marks given the locations. -/
abbrev marks {K : ℕ} (J : Fin K → Kernel S Y) [∀ j, IsMarkovKernel (J j)] : Kernel (Fin K → S) (Fin K → Y) := finiteExperiment fun j => (J j).comap (fun x : Fin K → S => x j) (measurable_pi_apply j)

theorem marks_cons {K : ℕ} (J : Fin (K+1) → Kernel S Y) [∀ j, IsMarkovKernel (J j)] (x : S) (x' : Fin K → S) {f : (Fin (K+1) → Y) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ s, f s ∂marks J (Fin.cons (α := fun _ => S) x x') = ∫⁻ a, ∫⁻ s, f (Fin.cons (α := fun _ => Y) a s) ∂marks (fun j : Fin K => J j.succ) x' ∂J 0 x := by
  let μ (j : Fin (K+1)) : Measure Y := J j ((Fin.cons (α := fun _ => S) x x' : Fin (K+1) → S) j)
  have h₁ := (measurePreserving_piFinSuccAbove μ 0).symm
  change ∫⁻ s, f s ∂Measure.pi μ = _
  rw [← h₁.lintegral_comp hf]
  have h₂ (p : Y × (Fin K → Y)) : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K+1) => Y) 0).symm p = Fin.cons (α := fun _ => Y) p.1 p.2 := Fin.insertNth_zero' (β := Y) p.1 p.2
  simp_rw [h₂]
  have h₃ : Measurable fun p : Y × (Fin K → Y) => f (Fin.cons (α := fun _ => Y) p.1 p.2) := by
    simp_rw [← h₂]
    exact hf.comp (MeasurableEquiv.measurable _)
  exact lintegral_prod _ h₃.aemeasurable

theorem measurable_cons (T : Type*) [MeasurableSpace T] (K : ℕ) : Measurable fun p : T × (Fin K → T) => (Fin.cons (α := fun _ => T) p.1 p.2 : Fin (K+1) → T) := by
  refine Measurable.of_eval fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [Fin.cons_zero]
    exact measurable_fst
  · simp only [Fin.cons_succ]
    exact (measurable_pi_apply i).comp measurable_snd

theorem lintegral_pi_cons {T : Type*} [MeasurableSpace T] (μ : Measure T) [SigmaFinite μ] {K : ℕ} {f : (Fin (K+1) → T) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂(Measure.pi fun _ : Fin (K+1) => μ) = ∫⁻ a, ∫⁻ y, f (Fin.cons (α := fun _ => T) a y) ∂(Measure.pi fun _ : Fin K => μ) ∂μ := by
  have h₁ := (measurePreserving_piFinSuccAbove (fun _ : Fin (K+1) => μ) 0).symm
  rw [← h₁.lintegral_comp hf]
  have h₂ (p : T × (Fin K → T)) : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K+1) => T) 0).symm p = Fin.cons (α := fun _ => T) p.1 p.2 := Fin.insertNth_zero' (β := T) p.1 p.2
  simp_rw [h₂]
  exact lintegral_prod _ (hf.comp (measurable_cons T K)).aemeasurable

/-- Weighted marked points are locations with weights, and independent marks with normalized laws. -/
theorem lintegral_pi_compProd_eq_lintegral_pi {α : Measure S} [SigmaFinite α] {ρ : Kernel S Y}
    [IsSFiniteKernel ρ] [SigmaFinite (α ⊗ₘ ρ)] {K : ℕ} {w : Fin K → Y → ℝ≥0∞}
      (hw : ∀ j, Measurable (w j)) {κ : Fin K → S → ℝ≥0∞} (hκ : ∀ j, Measurable (κ j))
        (J : Fin K → Kernel S Y) [∀ j, IsMarkovKernel (J j)]
    (h : ∀ j, ∀ᵐ x ∂α, ∀ f : Y → ℝ≥0∞, Measurable f → ∫⁻ s, w j s*f s ∂ρ x = κ j x*∫⁻ s, f s ∂J j x) {H : (Fin K → S × Y) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ y, (∏ j, w j (y j).2)*H y ∂(Measure.pi fun _ : Fin K => α ⊗ₘ ρ) = ∫⁻ x, (∏ j, κ j (x j))*∫⁻ s, H (fun j => (x j,s j)) ∂marks J x ∂(Measure.pi fun _ : Fin K => α) := by
  induction K with
  | zero =>
    rw [Measure.pi_of_empty _ Fin.elim0,Measure.pi_of_empty _ Fin.elim0,lintegral_dirac,lintegral_dirac]
    simp only [Finset.univ_eq_empty,Finset.prod_empty,one_mul]
    have h₁ (s : Fin 0 → Y) : H (fun j => ((Fin.elim0 j : S),s j)) = H Fin.elim0 := congrArg H (Subsingleton.elim _ _)
    simp_rw [h₁]
    simp
  | succ K ih =>
    have pair : Measurable fun q : (Fin (K+1) → S) × (Fin (K+1) → Y) => H fun j => (q.1 j,q.2 j) := hH.comp (Measurable.of_eval fun j => ((measurable_pi_apply j).comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd))
    let L (x : S) (a : Y) (x' : Fin K → S) : ℝ≥0∞ := (∏ j, κ j.succ (x' j))*∫⁻ s, H (Fin.cons (α := fun _ => S × Y) (x,a) fun j => (x' j,s j)) ∂marks (fun j : Fin K => J j.succ) x'
    have e₀ (x : S) (a : Y) (x' : Fin K → S) (s : Fin K → Y) : (Fin.cons (α := fun _ => S × Y) (x,a) fun j => (x' j,s j) : Fin (K+1) → S × Y) = fun j => ((Fin.cons (α := fun _ => S) x x' : Fin (K+1) → S) j,(Fin.cons (α := fun _ => Y) a s : Fin (K+1) → Y) j) := by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp only [Fin.cons_zero]
      · simp only [Fin.cons_succ]
    have m₀ : Measurable fun q : ((S × Y) × (Fin K → S)) × (Fin K → Y) => H (Fin.cons (α := fun _ => S × Y) q.1.1 fun j => (q.1.2 j,q.2 j)) :=
      hH.comp ((measurable_cons (S × Y) K).comp (measurable_fst.fst.prodMk (Measurable.of_eval fun j => ((measurable_pi_apply j).comp measurable_fst.snd).prodMk ((measurable_pi_apply j).comp measurable_snd))))
    have m₁ : Measurable fun q : (S × Y) × (Fin K → S) => L q.1.1 q.1.2 q.2 := by
      refine Measurable.mul (Finset.measurable_fun_prod _ fun j _ => (hκ j.succ).comp ((measurable_pi_apply j).comp measurable_snd)) ?_
      exact m₀.lintegral_kernel_prod_right' (κ := (marks fun j : Fin K => J j.succ).comap Prod.snd measurable_snd)
    have e₁ (z : S × Y) : ∫⁻ y, (∏ j : Fin K, w j.succ (y j).2)*H (Fin.cons (α := fun _ => S × Y) z y) ∂(Measure.pi fun _ : Fin K => α ⊗ₘ ρ) = ∫⁻ x', L z.1 z.2 x' ∂(Measure.pi fun _ : Fin K => α) :=
      ih (fun j => hw j.succ) (fun j => hκ j.succ) (fun j => J j.succ) (fun j => h j.succ) (hH.comp ((measurable_cons (S × Y) K).comp measurable_prodMk_left))
    have m₂ : Measurable fun z : S × Y => ∫⁻ x', L z.1 z.2 x' ∂(Measure.pi fun _ : Fin K => α) := m₁.lintegral_prod_right'
    have m₃ : Measurable fun y : Fin (K+1) → S × Y => (∏ j, w j (y j).2)*H y := (Finset.measurable_fun_prod _ fun j _ => (hw j).comp (measurable_snd.comp (measurable_pi_apply j))).mul hH
    have m₄ : Measurable fun x : Fin (K+1) → S => (∏ j, κ j (x j))*∫⁻ s, H (fun j => (x j,s j)) ∂marks J x := (Finset.measurable_fun_prod _ fun j _ => (hκ j).comp (measurable_pi_apply j)).mul pair.lintegral_kernel_prod_right'
    rw [lintegral_pi_cons _ m₃,lintegral_pi_cons _ m₄]
    have e₂ (z : S × Y) : ∫⁻ y, (∏ j, w j ((Fin.cons (α := fun _ => S × Y) z y : Fin (K+1) → S × Y) j).2)*H (Fin.cons (α := fun _ => S × Y) z y) ∂(Measure.pi fun _ : Fin K => α ⊗ₘ ρ) = w 0 z.2*∫⁻ x', L z.1 z.2 x' ∂(Measure.pi fun _ : Fin K => α) := by
      rw [← e₁]
      have m₅ : Measurable fun y : Fin K → S × Y => (∏ j : Fin K, w j.succ (y j).2)*H (Fin.cons (α := fun _ => S × Y) z y) := (Finset.measurable_fun_prod _ fun j _ => (hw j.succ).comp (measurable_snd.comp (measurable_pi_apply j))).mul (hH.comp ((measurable_cons (S × Y) K).comp measurable_prodMk_left))
      rw [← lintegral_const_mul _ m₅]
      refine lintegral_congr fun y => ?_
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,mul_assoc]
    simp_rw [e₂]
    have m₁₁ : Measurable fun z : S × Y => w 0 z.2*∫⁻ x', L z.1 z.2 x' ∂(Measure.pi fun _ : Fin K => α) := ((hw 0).comp measurable_snd).mul m₂
    rw [Measure.lintegral_compProd m₁₁]
    refine lintegral_congr_ae ((h 0).mono fun x hx => ?_)
    beta_reduce
    have m₆ : Measurable fun a : Y => ∫⁻ x', L x a x' ∂(Measure.pi fun _ : Fin K => α) := m₂.comp measurable_prodMk_left
    refine (hx _ m₆).trans ?_
    have m₇ : Measurable fun q : Y × (Fin K → S) => L x q.1 q.2 := m₁.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    rw [lintegral_lintegral_swap m₇.aemeasurable,← lintegral_const_mul _ m₇.lintegral_prod_left']
    refine lintegral_congr fun x' => ?_
    have m₈ : Measurable fun q : Y × (Fin K → Y) => H (Fin.cons (α := fun _ => S × Y) (x,q.1) fun j => (x' j,q.2 j)) := m₀.comp (((measurable_const.prodMk measurable_fst).prodMk measurable_const).prodMk measurable_snd)
    have m₉ : Measurable fun a : Y => ∫⁻ s, H (Fin.cons (α := fun _ => S × Y) (x,a) fun j => (x' j,s j)) ∂marks (fun j : Fin K => J j.succ) x' := m₈.lintegral_prod_right'
    simp only [L]
    rw [lintegral_const_mul _ m₉,Fin.prod_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    have m₁₀ : Measurable fun s : Fin (K+1) → Y => H fun j => ((Fin.cons (α := fun _ => S) x x' : Fin (K+1) → S) j,s j) := pair.comp measurable_prodMk_left
    rw [marks_cons J x x' m₁₀,mul_assoc]
    simp_rw [e₀]

end Split

end NonparametricBayes.WeightedKernels
