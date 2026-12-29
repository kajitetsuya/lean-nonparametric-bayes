/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.CovarianceCover
public import NonparametricBayes.GaussianProcess.SpectralSupport

/-! # Two rates for arbitrary mixtures of centered Gaussian measures
GV (2017), conditions (11.21)–(11.23), p. 345. Specify
separate inputs for entropy, leakage, and witness cost. The
hyperprior need not have a density or even be nonatomic.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Metric
open scoped ENNReal
namespace NonparametricBayes

theorem two_leakages_le {p q : ℝ≥0∞} {t : ℝ}
    (hp : p ≤ ENNReal.ofReal (exp (-(t+log 2))))
    (hq : q ≤ ENNReal.ofReal (exp (-(t+log 2)))) :
    p+q ≤ ENNReal.ofReal (exp (-t)) := by
  refine (add_le_add hp hq).trans ?_
  rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le,neg_add,
    ← sub_eq_add_neg,exp_sub,exp_log zero_lt_two,add_halves]

variable {A J E : Type*} [MeasurableSpace A] [Fintype J]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {ν : Measure A} [IsProbabilityMeasure ν] {K : Kernel A E} [IsMarkovKernel K]
    {H G : Set A} {w : E}

/-- The signal need not belong to the support of every component.
The comparison laws need not be components of the mixture. -/
theorem exists_mixed_gaussian_rates (ρ : J → Measure E) [∀ i, IsGaussian (ρ i)]
    {r u M b t d v T U : ℝ} (hr : 0 < r) (hu : 0 < u) (hm : 0 < M) (hb : 0 ≤ b)
    (hg : MeasurableSet G) (hh : MeasurableSet H)
    (hcenter : ∀ a ∈ G, IsGaussian (K a) ∧ (∫ x, x ∂K a) = 0 ∧
      ENNReal.ofReal (exp (-t)) ≤ K a (ball 0 r))
    (hclose : ∀ a ∈ G, ∃ i, ∀ L : StrongDual ℝ E,
      M*dualSize (K a) L ≤ b*dualSize (ρ i) L + r*‖L‖)
    (hc : ∀ i, (∫ x, x ∂ρ i) = 0)
    (hp : ∀ i, ENNReal.ofReal (exp (-v)) ≤ ρ i (ball 0 r))
    (hent : Fintype.card J * exp (b^2/2+v) ≤ exp U)
    (hbig : t+4*T+log 2 ≤ M^2/5)
    (htail : ν Gᶜ ≤ ENNReal.ofReal (exp (-(4*T+log 2))))
    (hw : ENNReal.ofReal (exp (-d)) ≤ ν H)
    (hnear : ∀ a ∈ H, IsGaussian (K a) ∧ (∫ x, x ∂K a) = 0 ∧
      w ∈ (K a).support ∧ gaussianConcentration (K a) w u ≤ T-d) :
    ∃ (S : Set E) (F : Finset E), IsOpen S ∧ (F : Set E) ⊆ S ∧
      StrictNet S dist (9*r) F ∧ (F.card:ℝ) ≤ exp U ∧
      (K ∘ₘ ν) Sᶜ ≤ ENNReal.ofReal (exp (-(4*T))) ∧
      ENNReal.ofReal (exp (-T)) ≤ (K ∘ₘ ν) (ball w (2*u)) := by
  obtain ⟨F,hF,hn,he⟩ := exists_coe_le_mixedBody ρ hc hr hb hp
    (K := K) (G := G) (M := M) (fun a ha =>
      ⟨(hcenter a ha).1,(hcenter a ha).2.1,hclose a ha⟩)
  obtain ⟨hf,hc'⟩ := coe_le_mixedTube_and_strictNet_mixedTube hr hF hn
  refine ⟨mixedTube K G M r,F,mixedTube_open _ _ _ _,hf,?_,he.trans hent,?_,?_⟩
  · rwa [show 9*r = 8*r+r by ring]
  · refine (mixed_escape_le ν hg hr hm hcenter).trans (two_leakages_le ?_ htail)
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith))
  simpa only [sub_add_cancel] using mixed_witness_le hh hu hw hnear

omit [Fintype J] [SecondCountableTopology E] [CompleteSpace E] [IsMarkovKernel K] in
/-- A deterministic rule for producing comparison laws by covering
the scale space in any available modulus for the standard deviation. -/
theorem exists_dualSize_le_dualSize_of_modulus {d : A → A → ℝ} {j : J → A} {r L M : ℝ}
    (hM : 0 < M) (hL : 0 < L)
    (h : ∀ a ∈ G, ∃ i, d a (j i) ≤ r/(M*L))
    (hv : ∀ a ∈ G, ∀ i, ∀ l : StrongDual ℝ E,
      dualSize (K a) l ≤ dualSize (K (j i)) l + L*d a (j i)*‖l‖) :
    ∀ a ∈ G, ∃ i, ∀ l : StrongDual ℝ E,
      M*dualSize (K a) l ≤ M*dualSize (K (j i)) l + r*‖l‖ := by
  intro a ha
  obtain ⟨i,hi⟩ := h a ha
  rw [le_div_iff₀ (by positivity)] at hi
  refine ⟨i,fun l => ?_⟩
  linarith [mul_le_mul_of_nonneg_right hi (norm_nonneg l),
    mul_le_mul_of_nonneg_left (hv a ha i l) hM.le]

end NonparametricBayes
