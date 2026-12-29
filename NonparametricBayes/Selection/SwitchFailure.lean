/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.SwitchScale

/-! # Fixed-sequence failure of the selected-posterior claim
Rousseau and Szabó, arXiv:1504.04814v3, (2.1)–(2.3), PDF
p. 6 and Corollary 2.1, PDF p. 10. Use m_n=M_n=log n.
All active labels are good and the good set has a one-point
internal cover. The tested annuli start at 3 M_n ε₀, while
the movement hypothesis applies only through M_n ε₀.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Metric Filter
open scoped Topology ENNReal
namespace NonparametricBayes.SwitchGrid

attribute [local instance] discreteOption measurableSingletonClass_option neZero_tokens
    isProbabilityMeasure_tokenLaw isMarkovKernel_experiment

theorem oracle_eq {n : ℕ} (hn : 0 < n) :
    mmleOracleSq (fun _ : Fin (tokens n) => rate n) (log n * log n / (n:ℝ)) = (rate n)^2 := by
  refine le_antisymm (mmleOracleSq_le (a := (0 : Fin (tokens n))) ?_) ?_
  · exact (rate_square_eq hn).symm.le
  exact (rate_square_eq hn).le.trans (le_max_left _ _)

theorem eventually_all_good_le :
    ∀ᶠ n : ℕ in atTop, ∀ _ : Fin (tokens n),
      rate n ≤ log n * √(mmleOracleSq (fun _ : Fin (tokens n) => rate n)
        (log n*log n/(n:ℝ))) := by
  filter_upwards [valid_rows] with n hn
  intro _
  rw [oracle_eq hn.1,sqrt_sq hn.2.1.le]
  exact hn.2.2.1

variable [MeasurableSpace Space] [BorelSpace Space]

theorem eventually_rate_eq :
    ∀ᶠ n : ℕ in atTop, ∀ l : Fin (tokens n),
      prior (radius n) (nearMass n) l (closedBall 0 (rate n)) =
        ENNReal.ofReal (exp (-(n*(rate n)^2))) := by
  filter_upwards [valid_rows] with n hn
  obtain ⟨_,ha,har,hr,hu,_⟩ := hn
  exact fun l => prior_ball_eq hr hu ha.le har _ l

theorem switch_assumptions :
    ∀ᶠ n : ℕ in atTop, ∀ l : Fin (tokens n),
      IsProbabilityMeasure (prior (radius n) (nearMass n) l) ∧
      (∀ x : Space, ‖x‖ ≤ rate n → law (tokens n) (radius n) x = tokenLaw (tokens n)) ∧
      (∀ b : Fin (tokens n), dist (tag n l) (tag n b) < meshWidth n ∧
        Measurable (transport (radius n) l b) ∧
        (prior (radius n) (nearMass n) l).map (transport (radius n) l b) =
          prior (radius n) (nearMass n) b ∧
        ∀ x ∈ supportSet (radius n) l, ‖x‖ ≤ radius n →
          dist x (transport (radius n) l b x) = 0) ∧
      (∫⁻ θ in (supportSet (radius n) l)ᶜ, envelope (radius n) l θ univ
        ∂prior (radius n) (nearMass n) l) = 0 ∧
      TransportBands (tokenLaw (tokens n)) (envelope (radius n) l) (supportSet (radius n) l)
        norm dist (1/8) (1/2*n) (3*radius n) := by
  filter_upwards [valid_rows] with n hn
  obtain ⟨_,_,har,hr,hu,hp⟩ := hn
  intro l
  refine ⟨isProbabilityMeasure_prior _ hp.le _,fun x hx => law_eq_tokenLaw _ hr hu (hx.trans har),
    fun b => ⟨dist_tag_lt_meshWidth _ _ _,transport_measurable hr _ _,
      map_transport_eq_prior hr hu _ _ _,
      fun _ hx hd => dist_transport_eq_zero hr hu l b hx hd⟩,switch_residual_eq_zero _ _ _,
      transportBands_tokenLaw hr hu _ (by positivity) (inv_tokens_le_layerDecay n)⟩

theorem eventually_lintegral_tokenLaw_eq {M : ℝ} (hM : 0 < M) :
    ∀ᶠ n : ℕ in atTop, ∀ (hr : 0 < radius n) (ha : nearMass n ≤ 1)
      (L : Token (tokens n) → Fin (tokens n)), Wins (radius n) (nearMass n) L →
      ∀ (R : Fin (tokens n) → Kernel (Token (tokens n)) Space) [∀ i, IsMarkovKernel (R i)],
        Versions hr ha R →
        (∫⁻ y, R (L y) y {x | M*radius n ≤ ‖x‖} ∂tokenLaw (tokens n)) = 1-nearMass n := by
  have ht := tendsto_radius.const_mul M
  rw [mul_zero] at ht
  filter_upwards [valid_rows,ht.eventually (gt_mem_nhds zero_lt_one)] with n hn hm
  obtain ⟨_,_,_,hr,hu,hp⟩ := hn
  intro hr' ha L hL R hR hv
  exact lintegral_tokenLaw_eq_one_sub hr' hu hp hL hv (mul_pos hM hr) hm.le

/-- The canonical finite-row posterior gives an explicit sequence
on all sample sizes, with an arbitrary initial segment. -/
def switchRisk (M : ℝ) (n : ℕ) : ℝ≥0∞ :=
  if h : 0 < radius n ∧ nearMass n ≤ 1 then
    ∫⁻ y, switchUpdate h.1 h.2 (winner (tokens n) y) y
      {x | M*radius n ≤ ‖x‖} ∂tokenLaw (tokens n)
  else 0

theorem empiricalBayes_counterexample {M : ℝ} (hM : 0 < M) :
    Tendsto (switchRisk M) atTop (𝓝 1) := by
  have hh : Tendsto (fun n => (1:ℝ≥0∞)-nearMass n) atTop (𝓝 1) := by
    simpa using ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1:ℝ≥0∞))) tendsto_nearMass
      (Or.inl ENNReal.one_ne_top)
  refine hh.congr' ?_
  filter_upwards [valid_rows,eventually_lintegral_tokenLaw_eq hM] with n hn hi
  obtain ⟨_,_,_,hr,hu,hp⟩ := hn
  have hm (i : Fin (tokens n)) : IsMarkovKernel (switchUpdate hr hp.le i) := by
    have := isProbabilityMeasure_prior (radius n) hp.le i
    unfold switchUpdate
    infer_instance
  rw [switchRisk,dite_eq_left (And.intro hr hp.le)]
  exact (hi hr hp.le _ (winner_wins hr hu hp _) (switchUpdate hr hp.le)
    (fun i => isPosterior_switchUpdate_correct hr hp.le i)).symm

end NonparametricBayes.SwitchGrid
