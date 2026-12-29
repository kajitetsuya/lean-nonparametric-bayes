/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.WaveBarrier
public import NonparametricBayes.Contraction.Disintegration

/-! # A uniform posterior lower bound under flat first layers
Finocchio and Schmidt-Hieber, arXiv:2105.07410v3, Theorem 2. The design is uniform on [0,1]. The lower bound
is deterministic in the fitted function and does not require any
assumption on how the conditional prior distributes its heights.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.DeepGaussianProcess

open RegressionTree

def Flat (m : ℕ) (c : ℝ) (f : ℝ → ℝ) :=
  ∀ k < m, ∃ v, ∀ x ∈ gap c k, f x = v

theorem flat_comp {I : Type*} {c : ℝ} {m : ℕ} {f : I → ℝ → ℝ}
    (h : ∀ i, Flat m c (f i)) (g : (I → ℝ) → ℝ) :
    Flat m c (fun x => g (fun i => f i x)) := by
  intro k hk
  choose v hv using fun i => h i k hk
  exact ⟨g v,fun x hx => congrArg g (funext fun i => hv i x hx)⟩

def squareLoss (f g : ℝ → ℝ) :=
  ∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((f x-g x)^2)

theorem ofReal_le_squareLoss {c s : ℝ} {m : ℕ} (hc : 0 < c) (hs : 0 ≤ s) (hm : m*c = 1)
    {g : ℝ → ℝ} (hg : Flat m c g) :
    ENNReal.ofReal (s^2*c^2/512) ≤ squareLoss (wave c s) g := by
  let h (x : ℝ) := s*x-wave c s x+g x
  have hv (k) (hk : k < m) : ∃ v, ∀ x ∈ gap c k, h x = v := by
    obtain ⟨v,hv⟩ := hg k hk
    refine ⟨s*((k+1:ℝ)*c)+v,fun x hx => ?_⟩
    unfold h wave
    rw [clipped_eq hc hx,hv x hx]
    ring
  refine (le_gap_error hc hs hm 0 h hv).trans_eq ?_
  apply setLIntegral_congr_fun measurableSet_Icc
  intro x _
  unfold linearError h
  rw [show 0+s*x-(s*x-wave c s x+g x) = wave c s x-g x by ring]

variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    {prior : Measure Θ} [IsProbabilityMeasure prior] {P : Measure X} [IsProbabilityMeasure P]
    {K : Kernel Θ X} [IsMarkovKernel K] {R : Kernel X Θ} [IsMarkovKernel R]

theorem full_event_eq_one (hR : IsPosterior prior K R) (hd : P ≪ K ∘ₘ prior)
    {A : Set Θ} (ha : MeasurableSet A) (he : ∀ᵐ θ ∂prior, θ ∈ A) :
    (∫⁻ x, R x A ∂P) = 1 := by
  have hz : prior Aᶜ = 0 := ae_iff.mp he
  have h : (∫⁻ x, R x Aᶜ ∂(K ∘ₘ prior)) = 0 := by
    simpa [hz] using hR.integrate_eq ha.compl (measurable_const (a := (1:ℝ≥0∞)))
  have hh := hd.ae_le ((lintegral_eq_zero_iff (R.measurable_coe ha.compl)).mp h)
  refine (lintegral_congr_ae (g := fun _ => 1) ?_).trans (by simp)
  filter_upwards [hh] with x hx
  have hu := measure_add_measure_compl ha (μ := R x)
  change R x Aᶜ = 0 at hx
  simpa [hx] using hu

theorem grid_failure_eq_one (hR : IsPosterior prior K R) (hd : P ≪ K ∘ₘ prior)
    {c s t : ℝ} {m : ℕ} (hc : 0 < c) (hs : 0 ≤ s) (hm : m*c = 1)
    (q : Θ → ℝ → ℝ) (hq : ∀ᵐ θ ∂prior, Flat m c (q θ))
    (ha : MeasurableSet {θ | ENNReal.ofReal t ≤ squareLoss (wave c s) (q θ)})
    (ht : t ≤ s^2*c^2/512) :
    (∫⁻ x, R x {θ | ENNReal.ofReal t ≤ squareLoss (wave c s) (q θ)} ∂P) = 1 :=
  full_event_eq_one hR hd ha (hq.mono fun _ h =>
    (ENNReal.ofReal_le_ofReal ht).trans (ofReal_le_squareLoss hc hs hm h))

end NonparametricBayes.DeepGaussianProcess
