/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.Survival.CoxSequence
import NonparametricBayes.Survival.CoxRisk
import NonparametricBayes.Survival.LimitTransfer
import NonparametricBayes.Survival.CoxGap

/-! # Typical data in the Cox model
Conditions in probability for the Bernstein–von Mises theorems of Ning and Castillo, arXiv:2205.12489v3, and their consequences for data sequences. The conditions are the posterior mass near the true parameters in (P), and the change of variables condition (C1).
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter
open scoped ENNReal Topology
noncomputable section
namespace NonparametricBayes.CoxTypicality
open HazardPath CoxExpansion CoxPairing CoxDirection CoxMarginal CoxFamily CoxScore CoxGap CoxMoments CoxRisk CoxSequence

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The rational linear combinations of functionals with indices in D. -/
abbrev Comb {T : Type*} (D : Set T) := Σ k : ℕ, (Fin k → D) × (Fin k → ℚ)

/-- The linear combination of the functionals. -/
def combined {T : Type*} {D : Set T} (x : T → Index V) (o : Comb D) : Index V := ∑ i, (o.2.2 i : ℝ) • x (o.2.1 i)

/-- The kinds of conditions with a tolerance: the bound for the covariates, the posterior mass, the ratios, and the scores of the projection errors. -/
abbrev Kind {T : Type*} (D : Set T) := Option (ℕ ⊕ (Comb D × ℕ) ⊕ (Comb D × ℕ))

variable [MeasurableSpace V]

/-- The conditions in probability under the law P of an observation. The first one is the condition on the posterior mass in (P), and the second one is (C1) for the linear combinations of the functionals. -/
structure Conditions {T : Type*} {Θ : ℕ → Type*} [∀ n, MeasurableSpace (Θ n)] (P : Measure (ℝ × Bool × V)) (Pi : ∀ n, Measure (Θ n)) (th : ∀ n, Θ n → V) (lam : ∀ n, Θ n → ℝ → ℝ) (A : ∀ n, Set (Θ n)) (K : ℕ → ℕ) (M : Moments V) (D : Set T) (x : T → Index V) : Prop where
  close : ∀ η : ℝ, 0 < η → Tendsto (fun n => (Measure.pi fun _ : Fin n => P) {d | TiltPosterior.posterior (Pi n) (logLikelihood d (th n) (lam n)) (A n) < ENNReal.ofReal (1-η)}) atTop (𝓝 0)
  ratio : ∀ (o : Comb D) (η : ℝ), 0 < η → Tendsto (fun n => (Measure.pi fun _ : Fin n => P) {d | ratioAt (Pi n) (th n) (lam n) (A n) (K n) M d (combined x o) ∉ Icc (1-ENNReal.ofReal η) (1+ENNReal.ofReal η)}) atTop (𝓝 0)

/-- The data that satisfy a condition. -/
def good {T : Type*} {D : Set T} {Θ : ℕ → Type*} [∀ n, MeasurableSpace (Θ n)] (Pi : ∀ n, Measure (Θ n)) (th : ∀ n, Θ n → V) (lam : ∀ n, Θ n → ℝ → ℝ) (A : ∀ n, Set (Θ n)) (K : ℕ → ℕ) (θ₀ : V) (l₀ : ℝ → ℝ) (M : Moments V) (c : ℝ) (x : T → Index V) (n : ℕ) : Kind D → Set (Fin n → ℝ × Bool × V)
  | none => {d | ∀ i, ‖(d i).2.2‖ ≤ c}
  | some (.inl k) => {d | ENNReal.ofReal (1-1/((k : ℝ)+1)) ≤ TiltPosterior.posterior (Pi n) (logLikelihood d (th n) (lam n)) (A n)}
  | some (.inr (.inl (o,k))) => {d | ratioAt (Pi n) (th n) (lam n) (A n) (K n) M d (combined x o) ∈ Icc (1-ENNReal.ofReal (1/((k : ℝ)+1))) (1+ENNReal.ofReal (1/((k : ℝ)+1)))}
  | some (.inr (.inr (o,k))) => {d | |gapAt θ₀ l₀ (K n) M d (combined x o)| ≤ 1/((k : ℝ)+1)}

variable [BorelSpace V] {Θ : ℕ → Type*} [∀ n, MeasurableSpace (Θ n)] {Pi : ∀ n, Measure (Θ n)} {th : ∀ n, Θ n → V} {lam : ∀ n, Θ n → ℝ → ℝ} {A : ∀ n, Set (Θ n)} {K : ℕ → ℕ} {θ₀ : V} {l₀ : ℝ → ℝ} {M : Moments V} {C m L c κ : ℝ} {ε : ℕ → ℝ} {δ : ℝ} {P : Measure (ℝ × Bool × V)}

/-- The score of the projection error tends to zero in probability. -/
theorem tendsto_gap [IsProbabilityMeasure P] (h : Scheme Pi th lam A K θ₀ l₀ M C m L c κ ε)
    (hP : Compensated P unit θ₀ l₀) (hz : ∀ᵐ z ∂P, ‖z.2.2‖ ≤ c) {y : Index V}
      (hy : Admissible K l₀ M ε y.1 y.2.1 y.2.2) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => P) {d | η < |gapAt θ₀ l₀ (K n) M d y|}) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := hy.bounded
  obtain ⟨r,r₁,r₂,r₃⟩ := hy.bias
  have r₄ : Tendsto r atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall r₁) ?_ r₃
    filter_upwards [h.rate_lower] with n hn
    exact le_mul_of_one_le_left (r₁ n) hn
  have hη₂ : 0 < η^2 := by positivity
  have t : Tendsto (fun n => ENNReal.ofReal (r n^2*gapConstant θ₀ l₀ c)/ENNReal.ofReal (η^2)) atTop (𝓝 0) := by
    have h₁ := (r₄.pow 2).mul_const (gapConstant θ₀ l₀ c)
    rw [zero_pow two_ne_zero,zero_mul] at h₁
    have h₂ := ENNReal.Tendsto.div_const ((ENNReal.continuous_ofReal.tendsto 0).comp h₁) (Or.inr (ENNReal.ofReal_pos.mpr hη₂).ne')
    rw [ENNReal.ofReal_zero,ENNReal.zero_div] at h₂
    exact h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t (fun _ => zero_le) fun n => ?_
  have ms : Measurable fun d : Fin n → ℝ × Bool × V => gapAt θ₀ l₀ (K n) M d y := measurable_gap h.smooth h.integrable_true h.nonneg_true hy.measurable hB
  refine le_trans ?_
      (ENNReal.div_le_div_right
        (gap_square_le (n := n) h.smooth hP h.integrable_true h.nonneg_true hy.measurable hB
          h.covariate_nonneg hz (r₁ n) (r₂ n)) _)
  refine le_trans (measure_mono fun d hd => ?_) (meas_ge_le_lintegral_div (ms.pow_const 2).ennreal_ofReal.aemeasurable (ENNReal.ofReal_pos.mpr hη₂).ne' ENNReal.ofReal_ne_top)
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← sq_abs (gapAt θ₀ l₀ (K n) M d y)]
  exact pow_le_pow_left₀ hη.le (le_of_lt hd) 2

variable {T : Type*} {D : Set T} {x : T → Index V}

omit [BorelSpace V] in
theorem combined_admissible (h : Scheme Pi th lam A K θ₀ l₀ M C m L c κ ε) (hx : ∀ t ∈ D, Admissible K l₀ M ε (x t).1 (x t).2.1 (x t).2.2) (o : Comb D) : Admissible K l₀ M ε (combined x o).1 (combined x o).2.1 (combined x o).2.2 :=
  admissible_sum h.smooth h.integrable_true Finset.univ (fun i => (o.2.2 i : ℝ)) (x := fun i => x (o.2.1 i)) fun i => hx _ (o.2.1 i).2

/-- Every condition holds with probability tending to one. -/
theorem tendsto_measure_pi_compl_good [IsProbabilityMeasure P]
    (h : Scheme Pi th lam A K θ₀ l₀ M C m L c κ ε) (hP : Compensated P unit θ₀ l₀)
      (hz : ∀ᵐ z ∂P, ‖z.2.2‖ ≤ c) (hx : ∀ t ∈ D, Admissible K l₀ M ε (x t).1 (x t).2.1 (x t).2.2)
        (hc : Conditions P Pi th lam A K M D x) (o : Kind D) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => P) (good Pi th lam A K θ₀ l₀ M c x n o)ᶜ) atTop (𝓝 0) := by
  have p (k : ℕ) : (0 : ℝ) < 1/((k : ℝ)+1) := by positivity
  rcases o with _ | k | ⟨o,k⟩ | ⟨o,k⟩
  · refine tendsto_const_nhds.congr fun n => ?_
    have h₁ : ∀ᵐ d ∂(Measure.pi fun _ : Fin n => P), ∀ i, ‖(d i).2.2‖ ≤ c := eventually_all.mpr fun i => (measurePreserving_eval (fun _ : Fin n => P) i).quasiMeasurePreserving.ae hz
    exact (ae_iff.mp h₁).symm
  · refine (hc.close _ (p k)).congr fun n => congrArg _ ?_
    ext d
    simp [good]
  · exact hc.ratio o _ (p k)
  · refine (tendsto_gap h hP hz (combined_admissible h hx o) (p k)).congr fun n => congrArg _ ?_
    ext d
    simp [good]

/-- A number smaller than a tolerance. -/
theorem exists_inverse_le {η : ℝ≥0∞} (hη : 0 < η) : ∃ k : ℕ, ENNReal.ofReal (1/((k : ℝ)+1)) ≤
    η := by
  by_cases ht : η = ⊤
  · exact ⟨0,ht ▸ le_top⟩
  · obtain ⟨k,hk⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hη.ne' ht)
    exact ⟨k,ENNReal.ofReal_le_of_le_toReal hk.le⟩

/-- A sequence that satisfies every condition in the limit has a typical part. -/
theorem typical (h : Scheme Pi th lam A K θ₀ l₀ M C m L c κ ε) {N : ℕ → ℕ} (hN : StrictMono N) {d : ∀ j, Fin (N j) → ℝ × Bool × V} (hd : ∀ o : Kind D, ∀ᶠ j in atTop, d j ∈ good Pi th lam A K θ₀ l₀ M c x (N j) o) (hδ : 0 ≤ δ) (hr : ∀ j, Close θ₀ (d j) M δ) :
    ∃ a : ℕ, Typical Pi th lam A θ₀ M c δ (fun j => N (j+a)) (fun j => d (j+a)) ∧
      (∀ o : Comb D, Tendsto (fun j => ratioAt (Pi (N (j+a))) (th (N (j+a))) (lam (N (j+a))) (A (N (j+a))) (K (N (j+a))) M (d (j+a)) (combined x o)) atTop (𝓝 1)) ∧
      ∀ o : Comb D, Tendsto (fun j => gapAt θ₀ l₀ (K (N (j+a))) M (d (j+a)) (combined x o)) atTop (𝓝 0) := by
  have h₁ : ∀ᶠ j in atTop, 0 < N j ∧ (∀ i, ‖(d j i).2.2‖ ≤ c) ∧ TiltPosterior.mass (Pi (N j)) (logLikelihood (d j) (th (N j)) (lam (N j))) univ ≠ ⊤ := by
    filter_upwards [hd none,hd (some (.inl 1)),eventually_gt_atTop 0] with j h₀ hj hj'
    refine ⟨hj'.trans_le (hN.id_le j),h₀,fun ht => ?_⟩
    have h₂ : ENNReal.ofReal (1-1/(((1 : ℕ) : ℝ)+1)) ≤ TiltPosterior.posterior (Pi (N j)) (logLikelihood (d j) (th (N j)) (lam (N j))) (A (N j)) := hj
    rw [TiltPosterior.posterior,TiltPosterior.restricted,ht,ENNReal.inv_top,zero_smul,FunLike.coe_zero,_root_.Pi.zero_apply,nonpos_iff_eq_zero,ENNReal.ofReal_eq_zero] at h₂
    norm_num at h₂
  obtain ⟨a,ha⟩ := eventually_atTop.mp h₁
  have ha' (j : ℕ) := ha (j+a) (Nat.le_add_left a j)
  have shift {p : ℕ → Prop} (hp : ∀ᶠ j in atTop, p j) : ∀ᶠ j in atTop, p (j+a) := (tendsto_add_atTop_nat a).eventually hp
  refine ⟨a,⟨fun j => (ha' j).1,hN.tendsto_atTop.comp (tendsto_add_atTop_nat a),fun j => (ha' j).2.1,hδ,fun j => hr (j+a),fun j => (ha' j).2.2,?_⟩,fun o => ?_,fun o => ?_⟩
  · refine ENNReal.tendsto_nhds_zero.mpr fun η hη => ?_
    obtain ⟨k,hk⟩ := exists_inverse_le hη
    filter_upwards [shift (hd (some (.inl k)))] with j hj
    have hp : IsProbabilityMeasure (TiltPosterior.posterior (Pi (N (j+a))) (logLikelihood (d (j+a)) (th (N (j+a))) (lam (N (j+a))))) :=
      TiltPosterior.isProbabilityMeasure_posterior
        (mass_ne_zero (h.prior_ne_zero _)
          (measurable_logLikelihood (h.measurable_vector _) (h.measurable _) _)) (ha' j).2.2
    have h₂ : ENNReal.ofReal (1-1/((k : ℝ)+1)) ≤ TiltPosterior.posterior (Pi (N (j+a))) (logLikelihood (d (j+a)) (th (N (j+a))) (lam (N (j+a)))) (A (N (j+a))) := hj
    rw [prob_compl_eq_one_sub (h.measurable_close _)]
    refine le_trans (tsub_le_iff_right.mpr ?_) hk
    refine le_trans (le_of_eq ?_) (add_le_add_right h₂ _)
    have h₃ : 1/((k : ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    rw [← ENNReal.ofReal_add (by positivity) (sub_nonneg.mpr h₃),add_sub_cancel,ENNReal.ofReal_one]
  · refine (ENNReal.tendsto_nhds ENNReal.one_ne_top).mpr fun η hη => ?_
    obtain ⟨k,hk⟩ := exists_inverse_le hη
    filter_upwards [shift (hd (some (.inr (.inl (o,k)))))] with j hj
    exact Icc_subset_Icc (tsub_le_tsub_left hk 1) (add_le_add_right hk 1) hj
  · refine Metric.tendsto_nhds.mpr fun η hη => ?_
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt hη
    filter_upwards [shift (hd (some (.inr (.inr (o,k)))))] with j hj
    rw [Real.dist_eq,sub_zero]
    exact lt_of_le_of_lt hj hk

/-- The data for which the averages over the risk sets are close to their means, with a tolerance r. -/
def closeData (θ₀ : V) (P : Measure (ℝ × Bool × V)) (r n : ℕ) : Set (Fin n → ℝ × Bool × V) := {d | Close θ₀ d (population θ₀ P) ((1+Module.finrank ℝ V : ℝ)^2*(r+1))}

theorem exists_eventually_close_likely_le [FiniteDimensional ℝ V] [IsProbabilityMeasure P] {R ρ : ℝ}
    (hD : Design P c R ρ) (θ₀ : V) {η : ℝ≥0∞} (hη : 0 < η) : ∃ r : ℕ, ∀ᶠ n in atTop,
      (Measure.pi fun _ : Fin n => P) (closeData θ₀ P r n)ᶜ ≤ η := by
  have t : Tendsto (fun r : ℕ => (Fintype.card (Option (Fin (Module.finrank ℝ V)) × Option (Fin (Module.finrank ℝ V))) : ℝ≥0∞)*ENNReal.ofReal (momentBound θ₀ c*weightConstant/((r : ℝ)+1))) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun r : ℕ => momentBound θ₀ c*weightConstant/((r : ℝ)+1)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h₂ := (ENNReal.continuous_ofReal.tendsto 0).comp h₁
    rw [ENNReal.ofReal_zero] at h₂
    have h₃ := ENNReal.Tendsto.const_mul (a := (Fintype.card (Option (Fin (Module.finrank ℝ V)) × Option (Fin (Module.finrank ℝ V))) : ℝ≥0∞)) h₂ (Or.inr (ENNReal.natCast_ne_top _))
    rw [mul_zero] at h₃
    exact h₃
  obtain ⟨r,hr⟩ := (t.eventually (ge_mem_nhds hη)).exists
  refine ⟨r,(eventually_gt_atTop 0).mono fun n hn => ?_⟩
  exact (close_le hD θ₀ hn (by positivity : (0 : ℝ) < r+1)).trans hr

end NonparametricBayes.CoxTypicality
