/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.VaryingIntegral
public import NonparametricBayes.Mixture.KLNeighborhood
public import NonparametricBayes.Mixture.SupportProduct

/-! # Mixture lower bounds and an integrable excess envelope
GV (2017), Theorem 7.2, p. 167. Restriction of the mixing
measure is unnecessary. Nearby laws need only retain enough
mass in one open set. The kernel is evaluated under the full law.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes

variable {T Θ X : Type*} [TopologicalSpace T] [MeasurableSpace Θ]
    [TopologicalSpace Θ] [OpensMeasurableSpace Θ] [HasOuterApproxClosed Θ]

def componentIntegral (M : T → ProbabilityMeasure Θ) (w : T → X → Θ → ℝ)
    (t : T) (x : X) := ∫⁻ θ, ENNReal.ofReal (w t x θ) ∂(M t : Measure Θ)

theorem componentIntegral_le_liminf_componentIntegral {t : T} {M : T → ProbabilityMeasure Θ}
    (hM : ContinuousAt M t) {w : T → X → Θ → ℝ} {x : X}
    (hm : ∀ y, Measurable (w y x)) (hn : ∀ y θ, 0 ≤ w y x θ)
    (hl : ∀ᵐ θ ∂(M t : Measure Θ), ContinuousAt (fun z : T × Θ => w z.1 x z.2) (t,θ))
    {y : ℕ → T} (hy : Tendsto y atTop (𝓝 t)) :
    componentIntegral M w t x ≤ atTop.liminf (fun n => componentIntegral M w (y n) x) := by
  have hu := hM.tendsto.comp hy
  refine lintegral_ofReal_le_liminf (μ := (M t : Measure Θ)) (ν := fun n => (M (y n) : Measure Θ))
    (fun _ hU => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hu hU)
    (hm t) (fun n => hm (y n)) (hn t) (fun n => hn (y n)) ?_
  filter_upwards [hl] with θ hθ
  intro s hs
  have he : {z : T × Θ | s < w z.1 x z.2} ∈ 𝓝 (t,θ) := hθ (lt_mem_nhds hs)
  obtain ⟨A,hA,B,hB,hsub⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hy.eventually hA)
  refine ⟨k,?_⟩
  filter_upwards [hB] with η hη
  exact fun n hn' => hsub (show (y n,η) ∈ A ×ˢ B from ⟨hk n hn',hη⟩)

omit [TopologicalSpace T] [TopologicalSpace Θ] [OpensMeasurableSpace Θ] [HasOuterApproxClosed Θ] in
theorem ofReal_two_le_componentIntegral {t : T} {M : T → ProbabilityMeasure Θ}
    {w : T → X → Θ → ℝ} {x : X} {D : Set Θ} (hD : MeasurableSet D)
    (hd : ENNReal.ofReal (1/2) ≤ (M t : Measure Θ) D)
    {b : ℝ} (hb : 0 < b) (h : ∀ θ ∈ D, b ≤ w t x θ) :
    ENNReal.ofReal (b/2) ≤ componentIntegral M w t x := by
  unfold componentIntegral
  calc
    _ = ENNReal.ofReal b * ENNReal.ofReal (1/2) := by
      rw [← ENNReal.ofReal_mul hb.le,mul_one_div]
    _ ≤ ENNReal.ofReal b * (M t : Measure Θ) D := mul_le_mul' le_rfl hd
    _ = ∫⁻ _ in D, ENNReal.ofReal b ∂(M t : Measure Θ) := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ θ in D, ENNReal.ofReal (w t x θ) ∂(M t : Measure Θ) :=
      setLIntegral_mono' hD fun θ hθ => ENNReal.ofReal_le_ofReal (h θ hθ)
    _ ≤ _ := setLIntegral_le_lintegral _ _

theorem extraLogLoss_floor {b : ℝ} (hb : 0 < b) {r q : ℝ≥0∞}
    (ht : q < ∞) (he : ENNReal.ofReal (b/2) ≤ q) :
    0 < q ∧ extraLogLoss r q ≤ |Real.log r.toReal - Real.log b| + Real.log 2 := by
  have hpos : 0 < b/2 := half_pos hb
  have hh := ENNReal.toReal_mono ht.ne he
  rw [ENNReal.toReal_ofReal hpos.le] at hh
  have hl := Real.log_le_log hpos hh
  rw [Real.log_div hb.ne' (by norm_num)] at hl
  exact ⟨(ENNReal.ofReal_pos.mpr hpos).trans_le he, max_le
    (by linarith [le_abs_self (Real.log r.toReal - Real.log b)])
    (add_nonneg (abs_nonneg _) (Real.log_nonneg (by norm_num)))⟩

end NonparametricBayes
