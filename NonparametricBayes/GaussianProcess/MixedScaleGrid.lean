/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.KernelModulus
public import NonparametricBayes.Series.CoefficientCells

/-! # Gaussian mixtures with a Lipschitz covariance kernel
GV (2017), Theorem 11.57, pp. 345–348. A finite scale grid
replaces nesting of the RKHS balls. The criterion exposes the
centered and shifted small-ball costs separately.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real Metric
open scoped ENNReal
namespace NonparametricBayes

theorem exists_scale_grid_points {A δ : ℝ} (ha : 0 ≤ A) (hd : 0 < δ) :
    ∃ g : Fin (binCount A δ) → ℝ, (∀ j, g j ∈ Icc 0 A) ∧
    ∀ a ∈ Icc (0:ℝ) A, ∃ j, |a-g j| ≤ δ := by
  let g := fun j : Fin (binCount A δ) => max 0 (min A (j.val*δ-A))
  refine ⟨g,fun j => ⟨le_max_left _ _,max_le ha (min_le_left _ _)⟩,?_⟩
  intro a h
  have hx := (abs_of_nonneg h.1).le.trans h.2
  let j : Fin (binCount A δ) := ⟨_,coordBin_lt hd hx⟩
  obtain ⟨hl,hu⟩ := coordBin_mul_le_add_and_add_lt_coordBin hd hx
  have ht : (j.val:ℝ)*δ-A ≤ a := sub_le_iff_le_add.mpr hl
  have hg : g j ≤ a := max_le h.1 ((min_le_right _ _).trans ht)
  have hw : (j.val:ℝ)*δ-A ≤ g j := le_max_of_le_right (le_min (ht.trans h.2) le_rfl)
  refine ⟨j,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hg)]
  change a+A < ((j.val:ℝ)+1)*δ at hu
  linarith

theorem exists_mixed_scale_grid {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {K : Kernel ℝ E} [IsMarkovKernel K]
    (e : I → StrongDual ℝ E)
    (hn : ∀ x : E, ∀ r : ℝ, 0 ≤ r → (∀ i, |e i x| ≤ r) → ‖x‖ ≤ r)
    {A L M r u t d T U : ℝ} {H : Set ℝ} {w : E}
    (ha : 0 ≤ A) (hl : 0 < L) (hm : 0 < M) (hr : 0 < r) (hu : 0 < u)
    (hh : MeasurableSet H)
    (hcenter : ∀ a ∈ Icc 0 A, IsGaussian (K a) ∧ (∫ x, x ∂K a) = 0 ∧
      ENNReal.ofReal (exp (-t)) ≤ K a (ball 0 r))
    (hk : ∀ a ∈ Icc 0 A, ∀ b ∈ Icc 0 A, ∀ i j,
      |covarianceBilinDual (K a) (e i) (e j) - covarianceBilinDual (K b) (e i) (e j)| ≤ L*|a-b|)
    (hent : (2*A/((r/M)^2/L)+1)*exp (M^2/2+t) ≤ exp U)
    (hbig : t+4*T+log 2 ≤ M^2/5)
    (htail : ν (Icc 0 A)ᶜ ≤ ENNReal.ofReal (exp (-(4*T+log 2))))
    (hw : ENNReal.ofReal (exp (-d)) ≤ ν H)
    (hnear : ∀ a ∈ H, IsGaussian (K a) ∧ (∫ x, x ∂K a) = 0 ∧
      w ∈ (K a).support ∧ gaussianConcentration (K a) w u ≤ T-d) :
    ∃ (S : Set E) (F : Finset E), IsOpen S ∧ (F : Set E) ⊆ S ∧
      StrictNet S dist (9*r) F ∧ (F.card:ℝ) ≤ exp U ∧
      (K ∘ₘ ν) Sᶜ ≤ ENNReal.ofReal (exp (-(4*T))) ∧
      ENNReal.ofReal (exp (-T)) ≤ (K ∘ₘ ν) (ball w (2*u)) := by
  have hd : 0 < (r/M)^2/L := by positivity
  obtain ⟨g,hg,hc⟩ := exists_scale_grid_points ha hd
  let ρ := fun i => K (g i)
  have hρ : ∀ i, IsGaussian (ρ i) := fun i => (hcenter _ (hg i)).1
  have h₀ (i) : (∫ x, x ∂ρ i) = 0 := (hcenter _ (hg i)).2.1
  refine exists_mixed_gaussian_rates ρ hr hu hm hm.le measurableSet_Icc hh hcenter ?_ h₀
    (fun i => (hcenter _ (hg i)).2.2) ?_ hbig htail hw hnear
  · refine exists_dualSize_le_dualSize K _ ρ (fun a h => ⟨(hcenter a h).1,(hcenter a h).2.1⟩) h₀ e
      hn hm hr ?_
    intro a h
    obtain ⟨i,hi⟩ := hc a h
    rw [le_div_iff₀ hl,mul_comm] at hi
    exact ⟨i,fun j k => (hk _ h _ (hg i) j k).trans hi⟩
  rw [Fintype.card_fin]
  exact (mul_le_mul_of_nonneg_right (binCount_le ha hd) (exp_pos _).le).trans hent

end NonparametricBayes
