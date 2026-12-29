/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Variational.GridAssumptions
public import NonparametricBayes.Contraction.Disintegration

/-! # A sufficient exponential bound on a common data event
Nieman and Szabó, arXiv:2504.03321v1, Theorem 1, PDF p. 7,
Appendix A.3, pp. 22–23. Keep the common test event explicit.
Conditional design tests may ignore all observations off that
event. No counting or uniform design assumption is implicit.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    {prior : Measure Θ} [IsProbabilityMeasure prior] {P : Measure X}
    {K : Kernel Θ X} [IsMarkovKernel K] {R : Kernel X Θ} [IsMarkovKernel R]

theorem IsPosterior.risk_on_event_le (hR : IsPosterior prior K R)
    {A S : Set Θ} (ha : MeasurableSet A)
    {G : Set X} (hg : MeasurableSet G)
    {z α β : ℝ≥0∞} (hz : z ≠ 0) (ht : z ≠ ∞)
    (he : z • P.restrict G ≤ K ∘ₘ prior)
    {φ : X → ℝ≥0∞} (hf : Measurable φ) (hb : ∀ x, φ x ≤ 1)
    (h₁ : (∫⁻ x in G, φ x ∂P) ≤ α)
    (h₂ : ∀ θ ∈ A ∩ S, (∫⁻ x in G, 1-φ x ∂K θ) ≤ β) :
    (∫⁻ x in G, R x A ∂P) ≤ α + (β*prior A + prior Sᶜ)/z := by
  let b := G.indicator (fun x => 1-φ x)
  have hm : Measurable b := (measurable_const.sub hf).indicator hg
  have hu : (∫⁻ x, R x A * b x ∂(K ∘ₘ prior)) ≤ β*prior A + prior Sᶜ := by
    rw [hR.integrate_eq ha hm]
    refine le_trans (b := ∫⁻ θ in A, β + Sᶜ.indicator 1 θ ∂prior) ?_ ?_
    · refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem ha] with θ hθ
      by_cases hs : θ ∈ S
      · rw [show b = G.indicator (fun x => 1-φ x) from rfl,lintegral_indicator hg]
        exact (h₂ θ ⟨hθ,hs⟩).trans le_self_add
      rw [indicator_of_mem (mem_compl hs),Pi.one_apply]
      refine le_trans ?_ le_add_self
      have hh (x) : b x ≤ 1 := by
        by_cases hx : x ∈ G <;> simp [b,hx]
      exact (lintegral_mono hh).trans (by simp)
    rw [lintegral_add_left measurable_const,setLIntegral_const]
    exact add_le_add le_rfl ((setLIntegral_le_lintegral A _).trans (lintegral_indicator_one_le _))
  refine le_trans (b := ∫⁻ x in G, φ x + R x A * b x ∂P) ?_ ?_
  · refine setLIntegral_mono' hg fun x hx => ?_
    rw [mul_comm,show b x = 1-φ x from indicator_of_mem hx _]
    exact split_risk_le prob_le_one (add_tsub_cancel_of_le (hb x)).ge le_rfl
  rw [lintegral_add_left hf]
  refine add_le_add h₁ ((ENNReal.le_div_iff_mul_le (.inl hz) (.inl ht)).mpr ?_)
  rw [mul_comm,← smul_eq_mul,← lintegral_smul_measure]
  exact (lintegral_mono' he le_rfl).trans hu

theorem IsPosterior.exponential_event_le (hR : IsPosterior prior K R)
    {A S : Set Θ} (ha : MeasurableSet A)
    {G : Set X} (hg : MeasurableSet G)
    {b t : ℝ} (he : ENNReal.ofReal (Real.exp (-b)) • P.restrict G ≤ K ∘ₘ prior)
    (hs : prior Sᶜ ≤ ENNReal.ofReal (Real.exp (-(b+t))))
    {φ : X → ℝ≥0∞} (hf : Measurable φ) (hb : ∀ x, φ x ≤ 1)
    (h₁ : (∫⁻ x in G, φ x ∂P) ≤ ENNReal.ofReal (Real.exp (-t)))
    (h₂ : ∀ θ ∈ A ∩ S, (∫⁻ x in G, 1-φ x ∂K θ) ≤ ENNReal.ofReal (Real.exp (-(b+t)))) :
    (∫⁻ x in G, R x A ∂P) ≤ ENNReal.ofReal (3*Real.exp (-t)) := by
  refine (hR.risk_on_event_le ha hg (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    ENNReal.ofReal_ne_top he hf hb h₁ h₂).trans ?_
  refine le_trans (add_le_add le_rfl (ENNReal.div_le_div_right
    (add_le_add (mul_le_mul' le_rfl prob_le_one) hs) _)) ?_
  rw [mul_one,← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
    ← ENNReal.ofReal_div_of_pos (Real.exp_pos _),
    ← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity),add_div,← Real.exp_sub,
    show -(b+t) - -b = -t by ring]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end NonparametricBayes
