/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.LatticeSignals
public import NonparametricBayes.Dirichlet.BootstrapIntegral

/-! # An exact two-stage signal prior
Han, arXiv:1704.07513v3, Equations (2.1), (2.6), and (2.7), PDF pp. 5–7.
Finite support allows arbitrary real observables. The mixture identity
on observables includes all event indicators.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LatticeCounterexample

def live (N : ℕ) (i : Fin N) := spike (N+i.val)

def location (N : ℕ) (i : Option (Fin N)) := i.elim 0 (live N)

def allocation (N : ℕ) (p : ℝ) (i : Option (Fin N)) := i.elim (1-p) (fun _ => p/N)

def prior (N : ℕ) (p : ℝ) := atomicMass (location N) (allocation N p)

def component (N : ℕ) (m : Label) := prior N (if m = heavy N then 1 else 0)

variable {N : ℕ} {p t : ℝ}

theorem allocation_nonneg (N : ℕ) (hp : 0 ≤ p) (hu : p ≤ 1) (i) :
    0 ≤ allocation N p i := by
  cases i <;> simp only [allocation,Option.elim]
  · linarith
  positivity

theorem allocation_total_eq_one (hN : 0 < N) (p : ℝ) : ∑ i, allocation N p i = 1 := by
  rw [Fintype.sum_option]
  simp only [allocation,Option.elim,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  ring

theorem isProbabilityMeasure_prior (hN : 0 < N) (hp : 0 ≤ p) (hu : p ≤ 1) :
    IsProbabilityMeasure (prior N p) := by
  constructor
  rw [prior,measure_atomicMass_univ_eq _ (allocation_nonneg _ hp hu),allocation_total_eq_one hN,
      ENNReal.ofReal_one]

theorem isProbabilityMeasure_component (hN : 0 < N) (m) : IsProbabilityMeasure (component N m) := by
  unfold component
  split <;> exact isProbabilityMeasure_prior hN (by norm_num) (by norm_num)

theorem prior_integral (N : ℕ) (hp : 0 ≤ p) (hu : p ≤ 1) (g : Signal → ℝ) :
    (∫ f, g f ∂prior N p) = (1-p)*g 0 + p*((∑ i, g (live N i))/N) := by
  rw [prior,integral_atomicMass_any _ (allocation_nonneg _ hp hu),Fintype.sum_option]
  simp only [location,allocation,Option.elim,smul_eq_mul,← Finset.mul_sum]
  ring

theorem hasSum_weight_mul_integral_component (ht : 2 ≤ t) (N : ℕ) (g : Signal → ℝ) :
    HasSum (fun m => weight t N m * ∫ f, g f ∂component N m)
      (∫ f, g f ∂prior N (weight t N (heavy N))) := by
  obtain ⟨hl,hu⟩ := heavy_weight ht N
  rw [prior_integral N (by linarith) hu]
  let u := (∑ i, g (live N i))/N
  have h := ((hasSum_weight ht N).mul_right (g 0)).add
    (hasSum_ite_eq (heavy N) (weight t N (heavy N)*(u-g 0)))
  convert h using 1
  · ext m
    by_cases he : m = heavy N
    · subst m
      simp only [component,ite_true,prior_integral N zero_le_one le_rfl,u]
      ring
    simp [component,he,prior_integral N (le_refl 0) zero_le_one]
  unfold u
  ring

theorem ofLp_block_live_eq_ite (i j : Fin N) : block N (live N i) j = if j = i then 1 else 0 := by
  change (if N+j.val = N+i.val then (1:ℝ) else 0) = _
  simp [Fin.ext_iff]

theorem live_norm (i : Fin N) : ‖block N (live N i)‖ = 1 := by
  have he : ‖block N (live N i)‖^2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [ofLp_block_live_eq_ite]
  nlinarith [norm_nonneg (block N (live N i))]

theorem loss_eq_two (i : Fin N) : loss N (live N i) 0 = 2 := by
  rw [loss,map_zero,sub_zero,live_norm]
  norm_num [live,spike]

theorem live_mem (i : Fin N) : live N i ∈ model (heavy N) :=
  (spike_mem_model_iff_le_fst _ _).mpr (by simp only [heavy];omega)

theorem live_notMem_model (m : Label) (hm : m.1 < N) (i : Fin N) : live N i ∉ model m :=
  fun he => by
    have := (spike_mem_model_iff_le_fst (N+i.val) m).mp he
    omega

end NonparametricBayes.LatticeCounterexample
