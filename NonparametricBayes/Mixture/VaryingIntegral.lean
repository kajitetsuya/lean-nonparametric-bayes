/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Integral.Layercake

/-! # A varying-integrand lower bound under weak convergence
GV (2017), Theorem 7.2, p. 167. Only local lower control on
a set of full limiting mass is needed. No uniform upper bound
or domination of the varying measures is assumed.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes

variable {Θ : Type*} [MeasurableSpace Θ] [TopologicalSpace Θ]

theorem measure_le_liminf_measure {μ : Measure Θ} {ν : ℕ → Measure Θ}
    (h : ∀ U, IsOpen U → μ U ≤ atTop.liminf (fun n => ν n U))
    {A : Set Θ} {B : ℕ → Set Θ}
    (ha : ∀ᵐ θ ∂μ, θ ∈ A → ∃ k, ∀ᶠ η in 𝓝 θ, ∀ n ≥ k, η ∈ B n) :
    μ A ≤ atTop.liminf (fun n => ν n (B n)) := by
  let U := fun k => interior {η | ∀ n ≥ k, η ∈ B n}
  have hm : Monotone U := by
    intro i j hij
    exact interior_mono fun _ hx n hn => hx n (hij.trans hn)
  have he : μ A ≤ μ (⋃ k, U k) := by
    refine measure_mono_ae ?_
    filter_upwards [ha] with θ hθ
    intro hθ'
    obtain ⟨k,hk⟩ := hθ hθ'
    exact mem_iUnion.mpr ⟨k,mem_interior_iff_mem_nhds.mpr hk⟩
  rw [hm.measure_iUnion] at he
  refine he.trans (iSup_le fun k => (h (U k) isOpen_interior).trans ?_)
  refine liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  exact measure_mono fun η hη => (show ∀ j ≥ k, η ∈ B j from interior_subset hη) n hn

theorem lintegral_ofReal_le_liminf {μ : Measure Θ} {ν : ℕ → Measure Θ}
    (h : ∀ U, IsOpen U → μ U ≤ atTop.liminf (fun n => ν n U))
    {g : Θ → ℝ} {f : ℕ → Θ → ℝ}
    (hg : Measurable g) (hf : ∀ n, Measurable (f n))
    (hg' : ∀ θ, 0 ≤ g θ) (hf' : ∀ n θ, 0 ≤ f n θ)
    (hl : ∀ᵐ θ ∂μ, ∀ t < g θ, ∃ k, ∀ᶠ η in 𝓝 θ, ∀ n ≥ k, t < f n η) :
    (∫⁻ θ, ENNReal.ofReal (g θ) ∂μ) ≤
      atTop.liminf (fun n => ∫⁻ θ, ENNReal.ofReal (f n θ) ∂ν n) := by
  rw [lintegral_eq_lintegral_meas_lt _ (ae_of_all μ hg') hg.aemeasurable]
  have he (n) := lintegral_eq_lintegral_meas_lt (ν n) (ae_of_all (ν n) (hf' n)) (hf n).aemeasurable
  simp_rw [he]
  refine le_trans ?_ (lintegral_liminf_le
    (f := fun n (t : ℝ) => ν n {θ | t < f n θ})
    (fun n => Antitone.measurable (fun _ _ hst =>
      measure_mono (fun _ hθ => lt_of_le_of_lt hst hθ))))
  refine lintegral_mono fun t => measure_le_liminf_measure h ?_
  exact hl.mono fun θ hθ ht => hθ t ht

end NonparametricBayes
