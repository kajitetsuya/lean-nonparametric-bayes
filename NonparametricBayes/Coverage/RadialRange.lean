/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.RadialSupport

/-! # Full support on the nonnegative half-line
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, equations (3.1)–(3.2), p. 7. The support proof extends almost-sure closed constraints to every vector of finite energy.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open WhiteNoise
open scoped Topology
variable {w : ℕ → ℝ≥0} {u z : Seq}

theorem tendsto_energy (hu : finiteEnergy w u) (hz : finiteEnergy w z) :
    Tendsto (fun n => energy w (impose u n z)) atTop (𝓝 (energy w u)) := by
  let g := fun n i => (w i:ℝ)*(impose u n z i)^2
  let f := fun i => (w i:ℝ)*u i^2
  let b := fun i => (w i:ℝ)*u i^2+(w i:ℝ)*z i^2
  have hb : Summable b := Summable.add hu hz
  have he (n i) : ‖g n i‖ ≤ b i := by
    rw [Real.norm_of_nonneg (show 0 ≤ g n i by unfold g;positivity)]
    unfold g b impose
    split
    · exact le_add_of_nonneg_right (by positivity)
    exact le_add_of_nonneg_left (by positivity)
  have ht (i) : Tendsto (fun n => g n i) atTop (𝓝 (f i)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop i] with n hn
    simp [g,f,impose,hn]
  have ha := tendsto_tsum_of_dominated_convergence hb ht (.of_forall he)
  rw [energy,← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) hu]
  refine (ENNReal.tendsto_ofReal ha).congr fun n => ?_
  exact ENNReal.ofReal_tsum_of_nonneg (fun i => by unfold g;positivity)
    (hb.of_norm_bounded (he n))

theorem closed_energy_mem {A : Set ℝ≥0∞} (hA : IsClosed A)
    (hw : Summable fun i => (w i:ℝ))
    (h : ∀ᵐ z ∂standard ℕ, energy w z ∈ A) (hu : finiteEnergy w u) :
    energy w u ∈ A := by
  obtain ⟨z,hz,he⟩ :=
      ((ae_finiteEnergy_standard w hw).and (ae_all_iff.mpr (ae_impose_mem hA h u))).exists
  exact hA.mem_of_tendsto (tendsto_energy hu hz) (.of_forall he)

theorem measure_radiusLaw_Ioo_pos (h₀ : 0 < w 0) (hw : Summable fun i => (w i:ℝ))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    0 < radiusLaw w (Ioo a b) := by
  obtain ⟨c,hc,hc'⟩ := exists_between hab
  let u := Function.update (fun _ : ℕ => (0:ℝ)) 0 (√(c/(w 0:ℝ)))
  have he : energy w u = ENNReal.ofReal c := by
    have hp : 0 < (w 0:ℝ) := h₀
    have ht := ha.trans hc.le
    unfold u
    rw [energy_eq,sq_sqrt (by positivity),mul_div_cancel₀ _ hp.ne']
    simp [energy]
  have hu : finiteEnergy w u := energy_iff.mpr (show energy w u ≠ ⊤ by rw [he];exact ENNReal.ofReal_ne_top)
  by_contra! ht
  rw [radiusLaw,Measure.map_apply (radial_measurable _) measurableSet_Ioo] at ht
  let J := Ioo (ENNReal.ofReal a) (ENNReal.ofReal b)
  have h : ∀ᵐ z ∂standard ℕ, energy w z ∈ Jᶜ := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (le_bot_iff.mp ht),
      ae_energy_ne_top hw] with z hz hf
    intro hx
    apply hz
    change (energy w z).toReal ∈ Ioo a b
    exact ⟨(ENNReal.ofReal_lt_iff_lt_toReal ha hf).mp hx.1,
      (ENNReal.lt_ofReal_iff_toReal_lt hf).mp hx.2⟩
  have hh := closed_energy_mem isOpen_Ioo.isClosed_compl hw h hu
  rw [he] at hh
  exact hh ⟨(ENNReal.ofReal_lt_ofReal_iff (ha.trans_lt hc)).mpr hc,
    (ENNReal.ofReal_lt_ofReal_iff (ha.trans_lt hab)).mpr hc'⟩

end NonparametricBayes.AdaptiveCredibleBall
