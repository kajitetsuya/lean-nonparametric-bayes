/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.DirichletLimit.OuterOscillation
import EmpiricalProcess.Statistics.ExchangeableBootstrapWeightLaws
import EmpiricalProcess.Donsker.Characterization

/-! # Almost-sure wild bootstrap limits without a pointwise dense subclass
GV (2017), Theorem 12.2, pp. 364–365. Restrict only the finite
marginal argument to a countable family of deterministic nets.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Real Set Filter
open scoped ENNReal NNReal Topology Classical BoundedContinuousFunction
noncomputable section
namespace NonparametricBayes.OuterTest

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {F : Set (X → ℝ)} {G : X → ℝ}
    {ν : Measure (LInf F)} [IsProbabilityMeasure ν] {R : Measure ℝ} [IsProbabilityMeasure R]

theorem ae_exists_gt_zero_and_abs_sub_le (hd : IsDonskerL2 P F) (hi : Integrable G P)
    (hg : ∀ f ∈ F, ∀ z, |f z| ≤ G z)
    (hw : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInf P hi hg (fun i : Fin n => canonSample i ω)) atTop ν) :
    ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ s t, l2Dist P F s t < δ → |z s-z t| ≤ ε := by
  have h (Q : Measure X) (hq : (canonLaw P).map (canonSample 0) = Q)
      (hj : Integrable G Q) (hd' : ∀ f ∈ F, MemLp f 2 Q)
      (hc : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
        canonLaw P {ω | ∃ f ∈ F, ∃ g ∈ F, eLpNorm (f-g) 2 Q < ENNReal.ofReal δ ∧
          x < |empProc Q (f-g) (fun i : Fin n => canonSample i ω)|} ≤ η)
      (hu : WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => empProcLInf Q hj hg (fun i : Fin n => canonSample i ω)) atTop ν) :
      ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ s t : F,
        eLpNorm ((s : X → ℝ) - (t : X → ℝ)) 2 Q < ENNReal.ofReal δ → |z s-z t| ≤ ε := by
    subst Q
    exact ae_uniformContinuous_empProcLInf_limit hj hg hd' hc hu
  filter_upwards [h P (map_canonSample P 0) hi hd.1 hd.2.2 hw] with z hz
  intro ε hε
  obtain ⟨δ,hδ,hh⟩ := hz ε hε
  refine ⟨δ,hδ,fun s t hst => hh s t ?_⟩
  rw [← ENNReal.ofReal_toReal ((hd.1 s s.2).sub (hd.1 t t.2)).eLpNorm_ne_top]
  exact (ENNReal.ofReal_lt_ofReal_iff hδ).mpr hst

theorem ae_tendsto_dBL_wild_marginal (hd : IsDonskerL2 P F) (hf : ∀ f ∈ F, Measurable f)
    (hG : MemLp G 2 P) (hg : ∀ f ∈ F, ∀ z, |f z| ≤ G z)
    (hw : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInf P (hG.integrable one_le_two) hg
        (fun i : Fin n => canonSample i ω)) atTop ν)
    (h₀ : ∫ y, y ∂R = 0) (h₁ : ∫ y, y^2 ∂R = 1) (hL : lorentzNorm R 2 ≠ ⊤)
    {k : ℕ} (φ : Fin k → F) :
    ∀ᵐ ω ∂canonLaw P, Tendsto (fun n =>
      dBL ((wildCondLaw hg R (fun i : Fin n => ω i)).map (coordVec φ))
        (ν.map (coordVec φ))) atTop (𝓝 0) := by
  obtain ⟨hex,_,_,hmax,hvar⟩ := pi_exchangeableWeightConditions R hL
  rw [h₀,h₁,zero_pow (by decide : 2 ≠ 0),sub_zero] at hvar
  apply ae_tendsto_dBL_map_coordVec_exchCondLaw rankCLT measurable_canonSample
    (iIndepFun_canonSample P) (identDistrib_canonSample P) (map_canonSample P 0)
    hf hG hg φ (fun n => Measure.pi fun _ : Fin n => R) hex hvar
    (tendsto_measure_exists_sq_gt hmax)
  rw [one_smul]
  exact (hw.map (continuous_coordVec φ)).unique
    (weakConv_coordVec_empProcLInfOf (isPointwiseCenteredBounded_of_envelope
      (hG.integrable one_le_two) hg) hf hd.1 φ)

theorem ae_tendsto_dBL_wildCondLaw (hd : IsDonskerL2 P F) (hf : ∀ f ∈ F, Measurable f)
    (hm : AEMeasurable G P) (hG : MemLp G 2 P) (hg : ∀ f ∈ F, ∀ z, |f z| ≤ G z)
    (hw : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInf P (hG.integrable one_le_two) hg
        (fun i : Fin n => canonSample i ω)) atTop ν)
    (h₀ : ∫ y, y ∂R = 0) (h₁ : ∫ y, y^2 ∂R = 1) (hL : lorentzNorm R 2 ≠ ⊤) :
    ∀ᵐ ω ∂canonLaw P, Tendsto (fun n => dBL
      (wildCondLaw hg R (fun i : Fin n => ω i)) ν) atTop (𝓝 0) := by
  choose k a j hj using fun m : ℕ =>
    exists_fin_net hd.2.1 (show 0 < 1/((m:ℝ)+1) by positivity)
  let I := Σ m : ℕ, Fin (k m)
  let atIndex := fun i : I => a i.1 i.2
  have hnet : ∀ δ > 0, ∃ m, ∃ φ : Fin m → F, (∀ i, φ i ∈ range atIndex) ∧
      ∀ f, ∃ i, l2Dist P F f (φ i) < δ := by
    intro δ hδ
    obtain ⟨m,hm⟩ := exists_nat_one_div_lt hδ
    exact ⟨k m,a m,fun i => ⟨⟨m,i⟩,rfl⟩,fun f => ⟨j m f,(hj m f).trans hm⟩⟩
  have hfin : ∀ᵐ ω ∂canonLaw P, ∀ u : Σ m : ℕ, Fin m → I,
      Tendsto (fun n => dBL
        ((wildCondLaw hg R (fun i : Fin n => ω i)).map (coordVec (atIndex ∘ u.2)))
        (ν.map (coordVec (atIndex ∘ u.2)))) atTop (𝓝 0) :=
    ae_all_iff.mpr fun u => ae_tendsto_dBL_wild_marginal hd hf hG hg hw h₀ h₁ hL _
  filter_upwards [hfin,ae_exists_eventually_exchSupMean_pairDiff_le hd hf hm hG hg h₀ hL] with ω hω
      hs
  refine tendsto_dBL_of_marginals_of_osc (L := fun n =>
    wildCondLaw hg R (fun i : Fin n => ω i)) hnet
    (ae_exists_gt_zero_and_abs_sub_le hd (hG.integrable one_le_two) hg hw) ?_ ?_
  · intro m φ hφ
    choose u hu using hφ
    have he : φ = atIndex ∘ u := funext fun i => (hu i).symm
    rw [he]
    exact hω ⟨m,u⟩
  intro ε hε
  obtain ⟨d,hδ,he⟩ := hs ε hε
  refine ⟨d,hδ,limsup_le_of_le (by isBoundedDefault) ?_⟩
  filter_upwards [he] with n hn
  exact (lintegral_osc_exchCondLaw_le hg hd.1 d
    (Measure.pi fun _ : Fin n => R) (fun i => ω i)).trans hn

end NonparametricBayes.OuterTest
end
