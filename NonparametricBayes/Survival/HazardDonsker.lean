/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.Survival.HazardSequence
import NonparametricBayes.Survival.RiskProcess
import NonparametricBayes.Survival.ProbabilityTransfer
import NonparametricBayes.Survival.SurvivalStudy

/-! # The Donsker theorem for the cumulative hazard
Theorem 3 of Castillo and van der Pas, arXiv:2005.02889v3, p. 10 of the PDF. The posterior law of the scaled cumulative hazard, with the centering (13) of the paper, is close to the law of a Brownian motion with a time change, with probability tending to one under the true law. The distance is the bounded-Lipschitz distance.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter unitInterval
open scoped ENNReal Topology
noncomputable section
namespace NonparametricBayes.HazardDonsker
open DyadicMean HaarDensity HaarBias HazardExpansion HazardScore HazardPath PosteriorMass HazardLevels HazardScheme DyadicTime TentTail RiskProcess HazardSequence

/-- The bounded-Lipschitz distance between the law of a map and a limit law. -/
def distance {Ω : Type*} [MeasurableSpace Ω] {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D] (μ : Measure Ω) (X : Ω → D) (L : Measure D) : ℝ := supBL1 (fun _ : Unit => μ) (fun _ => X) L ()

theorem distance_tendsto {T : Type*} {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)] {μ : ∀ j, Measure (Ω j)} [∀ j, IsProbabilityMeasure (μ j)] {X : ∀ j, Ω j → LInf T} {L : Measure (LInf T)} [IsProbabilityMeasure L] (h : WeakConv μ X atTop L)
    (hL : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1-ε) ≤ L K) : Tendsto (fun j => distance (μ j) (X j) L) atTop (𝓝 0) := by
  choose Q hQ hQ' using fun k : ℕ => hL (1/((k : ℝ)+1)) (by positivity)
  have h₁ : TopologicalSpace.IsSeparable (⋃ k, Q k) := TopologicalSpace.IsSeparable.iUnion fun k => (hQ k).isSeparable
  have h₂ : L (⋃ k, Q k)ᶜ = 0 := by
    have hm : MeasurableSet (⋃ k, Q k) := MeasurableSet.iUnion fun k => (hQ k).isClosed.measurableSet
    rw [prob_compl_eq_zero_iff hm]
    refine le_antisymm prob_le_one ?_
    have h₃ : Tendsto (fun k : ℕ => ENNReal.ofReal (1-1/((k : ℝ)+1))) atTop (𝓝 1) := by
      have := (ENNReal.continuous_ofReal.tendsto (1-0)).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.const_sub 1)
      rw [sub_zero,ENNReal.ofReal_one] at this
      exact this
    exact le_of_tendsto' h₃ fun k => (hQ' k).trans (measure_mono (subset_iUnion Q k))
  exact h.tendsto_supBL1 h₁ h₂

/-- The conditions (P1), (P2), (Q), and (T) of the paper, in probability under the law P of an observation. The function m is the mean number at risk. In (T), the absolute values of t are at most the logarithm of the sample size. -/
structure Conditions {Θ : ℕ → Type*} [∀ n, MeasurableSpace (Θ n)] (P : Measure (ℝ × Bool)) (Pi : ∀ n, Measure (Θ n)) (lam : ∀ n, Θ n → ℝ → ℝ) (A B : ∀ n, Set (Θ n)) (K : ℕ → ℕ) (m : ℝ → ℝ) (R : ℝ) : Prop where
  close : ∀ η : ℝ, 0 < η → Tendsto (fun n => (Measure.pi fun _ : Fin n => P) {d | posterior (Pi n) unit d (lam n) (A n) < ENNReal.ofReal (1-η)}) atTop (𝓝 0)
  uniform : ∀ η : ℝ, 0 < η → Tendsto (fun n => (Measure.pi fun _ : Fin n => P) {d | posterior (Pi n) unit d (lam n) (B n) < ENNReal.ofReal (1-η)}) atTop (𝓝 0)
  ratio : ∀ (J : ℕ) (b : ℝ → ℝ), IsStep J b → (∀ x, x ∉ Ioc (0 : ℝ) 1 → b x = 0) → ∀ t η : ℝ, 0 < η →
    Tendsto (fun n => (Measure.pi fun _ : Fin n => P) {d | fullRatio (Pi n) (A n) unit d (lam n) (direction (K n) m b) t ∉ Icc (1-ENNReal.ofReal η) (1+ENNReal.ofReal η)}) atTop (𝓝 0)
  shift_nonneg : 0 ≤ R
  shift : Tendsto (fun n => (Measure.pi fun _ : Fin n => P) {d | ∃ w : List Bool, w.length < K n ∧ ∃ t : ℝ, |t| ≤ Real.log n ∧ ENNReal.ofReal (Real.exp (R*(1+t^2))) < fullRatio (Pi n) (A n) unit d (lam n) (direction (K n) m (haar w)) t}) atTop (𝓝 0)

variable {Θ : ℕ → Type*} [∀ n, MeasurableSpace (Θ n)] {Pi : ∀ n, Measure (Θ n)} {lam : ∀ n, Θ n → ℝ → ℝ} {A B : ∀ n, Set (Θ n)} {K : ℕ → ℕ} {l₀ m : ℝ → ℝ} {c C M S : ℝ} {ε ζ : ℕ → ℝ} {R : ℝ} {P : Measure (ℝ × Bool)}

/-- The depth is at most the square of the logarithm of the sample size. -/
theorem eventually_depth_log_le (hS : ∀ᶠ n in atTop, (K n : ℝ)*2^(K n) ≤ S^2*n)
    (hK : Tendsto K atTop atTop) : ∀ᶠ n in atTop, √(K n : ℝ) ≤ Real.log n := by
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hS,hK.eventually_ge_atTop 1,hl.eventually_ge_atTop (Real.log (S^2+1)),hl.eventually_ge_atTop 4,eventually_gt_atTop 0] with n h₁ h₂ h₃ h₄ h₅
  have k₁ : (1 : ℝ) ≤ K n := by exact_mod_cast h₂
  have n₀ : (0 : ℝ) < n := by exact_mod_cast h₅
  have e₁ : (2 : ℝ)^(K n) ≤ (S^2+1)*n := by
    refine (le_mul_of_one_le_left (by positivity) k₁).trans (h₁.trans ?_)
    linarith
  have e₂ := Real.log_le_log (by positivity) e₁
  rw [Real.log_pow,Real.log_mul (by positivity) n₀.ne'] at e₂
  have e₃ : (K n : ℝ) ≤ Real.log n^2 := by
    have := Real.log_two_gt_d9
    nlinarith
  exact (Real.sqrt_le_sqrt e₃).trans_eq (Real.sqrt_sq (by linarith))

/-- The scores of bounded functions that tend to zero uniformly tend to zero in probability. -/
theorem tendsto_score [IsProbabilityMeasure P] (hP : Compensated P unit l₀)
    (hl : Integrable l₀ unit) (hp : ∀ x, 0 ≤ l₀ x) {g : ℕ → ℝ → ℝ} (hg : ∀ n, Measurable (g n))
      {b : ℕ → ℝ} (hb : ∀ n x, |g n x| ≤ b n) (h₀ : Tendsto b atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => P) {d | η < |scoreAt unit l₀ d (g n)|}) atTop (𝓝 0) := by
  have t : Tendsto (fun n => ENNReal.ofReal ((b n*(1+∫ x, l₀ x ∂unit))^2)/ENNReal.ofReal (η^2)) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun n => (b n*(1+∫ x, l₀ x ∂unit))^2) atTop (𝓝 0) := by simpa using (h₀.mul_const (1+∫ x, l₀ x ∂unit)).pow 2
    have h₂ := ENNReal.Tendsto.div_const ((ENNReal.continuous_ofReal.tendsto 0).comp h₁) (Or.inr (ENNReal.ofReal_pos.mpr (by positivity : 0 < η^2)).ne')
    rw [ENNReal.ofReal_zero,ENNReal.zero_div] at h₂
    exact h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t (fun _ => zero_le) fun n => ?_
  have ms := CenteringError.measurable_scoreAt (n := n) hl (hg n) (hb n) hp
  refine le_trans ?_
      (ENNReal.div_le_div_right (CenteringError.score_lintegral_le (n := n) hP hl (hg n) (hb n) hp)
        _)
  refine le_trans (measure_mono fun d hd => ?_) (meas_ge_le_lintegral_div (ms.pow_const 2).ennreal_ofReal.aemeasurable (ENNReal.ofReal_pos.mpr (by positivity : 0 < η^2)).ne' ENNReal.ofReal_ne_top)
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← sq_abs (scoreAt unit l₀ d (g n))]
  exact pow_le_pow_left₀ hη.le (le_of_lt hd) 2

/-- The projected directions are bounded, also when the depth of the projection is smaller than the level. -/
theorem abs_direction_le_sqrt {J : ℕ} (h : Regular m c C) (w : List Bool) (x : ℝ) :
    |direction J m (haar w) x| ≤ (√2)^w.length*c⁻¹ := by
  have hc := h.lower_pos
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · rw [direction,indicator_of_mem (s := Ioc (0 : ℝ) 1) hx]
    have hb (y : ℝ) (hy : y ∈ cell J x) : |haar w y*(m y)⁻¹| ≤ (√2)^w.length*c⁻¹ := by
      have h₁ := h.inv_pos_and_inv_le_inv (cell_unit_le hx hy)
      rw [abs_mul,abs_of_pos h₁.1]
      exact mul_le_mul (abs_haar_le_sqrt w y) h₁.2 h₁.1.le (by positivity)
    refine abs_cellMean_le
        (Measure.integrableOn_of_bounded (volume_cell_ne_top J x) (M := (√2)^w.length*c⁻¹)
          ((haar_isStep w).measurable.mul h.measurable.inv).aestronglyMeasurable ?_) hb
    exact (ae_restrict_iff' (measurableSet_cell J x)).mpr (ae_of_all _ hb)
  · rw [direction_zero hx,abs_zero]
    positivity

/-- The projection error of the centering tends to zero in probability. -/
theorem tendsto_error [IsProbabilityMeasure P] (h : Scheme Pi lam A B K l₀ m c C M S ε ζ)
    (hP : Compensated P unit l₀) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => P) {d | η < error (K n) l₀ m d}) atTop (𝓝 0) := by
  have h₂ : (1 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have t₁ : Tendsto (fun k : ℕ => (k : ℝ)*(√2)^k/2^k) atTop (𝓝 0) := by
    refine (tendsto_pow_const_div_const_pow_of_one_lt 1 h₂).congr fun k => ?_
    have e : (2 : ℝ)^k = (√2)^k*(√2)^k := by rw [← mul_pow,Real.mul_self_sqrt zero_le_two]
    rw [e,pow_one]
    field_simp
  have t : Tendsto (fun n => ENNReal.ofReal (C/c^2*(1+∫ x, l₀ x ∂unit)*((K n : ℝ)*(√2)^(K n)/2^(K n)))/ENNReal.ofReal η) atTop (𝓝 0) := by
    have h₁ := (t₁.comp h.depth).const_mul (C/c^2*(1+∫ x, l₀ x ∂unit))
    rw [mul_zero] at h₁
    have h₃ := ENNReal.Tendsto.div_const ((ENNReal.continuous_ofReal.tendsto 0).comp h₁) (Or.inr (ENNReal.ofReal_pos.mpr hη).ne')
    rw [ENNReal.ofReal_zero,ENNReal.zero_div] at h₃
    exact h₃
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t (fun _ => zero_le) fun n => ?_
  have hc := h.regular.lower_pos
  have ms (w : List Bool) : Measurable fun d : Fin n → ℝ × Bool => scoreAt unit l₀ d (CenteringError.gap (K n) m (haar w)) := by
    have hq (x : ℝ) : |direction (K n) m (haar w) x| ≤ (√2)^w.length*c⁻¹ :=
        abs_direction_le_sqrt h.regular w x
    refine CenteringError.measurable_scoreAt (B := (√2)^w.length*(c⁻¹+c⁻¹)) h.integrable_true (CenteringError.measurable_gap h.regular.measurable (haar_isStep w).measurable) (fun x => ?_) h.nonneg_true
    refine (abs_sub _ _).trans ?_
    rw [mul_add]
    exact add_le_add
        (HazardMarginal.quotient_le h.regular (fun x hx => haar_zero w hx) (abs_haar_le_sqrt w) x)
          (hq x)
  have me : Measurable fun d : Fin n → ℝ × Bool => error (K n) l₀ m d := by
    unfold error tailBound
    exact Finset.measurable_fun_sum _ fun k _ => (measurable_levelMax (X := fun w d => scoreAt unit l₀ d (CenteringError.gap (K n) m (haar w))) ms k).div_const _
  refine le_trans ?_
      (ENNReal.div_le_div_right
        (CenteringError.centering_mean_le (n := n) h.regular hP h.integrable_true h.nonneg_true
          (K n)) _)
  exact le_trans (measure_mono fun d hd => ENNReal.ofReal_le_ofReal (le_of_lt hd)) (meas_ge_le_lintegral_div me.ennreal_ofReal.aemeasurable (ENNReal.ofReal_pos.mpr hη).ne' ENNReal.ofReal_ne_top)

/-- The kinds of conditions with a tolerance: the two posterior masses, the ratios, the scores, the projection error, and the condition (T). -/
abbrev Kind := (Bool × ℕ) ⊕ (Index × ℚ × ℕ) ⊕ (Index × ℕ) ⊕ Option ℕ

/-- The data that satisfy a condition. -/
def good (Pi : ∀ n, Measure (Θ n)) (lam : ∀ n, Θ n → ℝ → ℝ) (A B : ∀ n, Set (Θ n)) (K : ℕ → ℕ) (l₀ m : ℝ → ℝ) (R : ℝ) (n : ℕ) : Kind → Set (Fin n → ℝ × Bool)
  | .inl (s,k) => {d | ENNReal.ofReal (1-1/((k : ℝ)+1)) ≤ posterior (Pi n) unit d (lam n) (if s then A n else B n)}
  | .inr (.inl (i,q,k)) => {d | fullRatio (Pi n) (A n) unit d (lam n) (direction (K n) m (combine i.2.1 fun a => i.2.2 a)) q ∈ Icc (1-ENNReal.ofReal (1/((k : ℝ)+1))) (1+ENNReal.ofReal (1/((k : ℝ)+1)))}
  | .inr (.inr (.inl (i,k))) => {d | |scoreAt unit l₀ d (CenteringError.gap (K n) m (combine i.2.1 fun a => i.2.2 a))| ≤ 1/((k : ℝ)+1)}
  | .inr (.inr (.inr (some k))) => {d | error (K n) l₀ m d ≤ 1/((k : ℝ)+1)}
  | .inr (.inr (.inr none)) => {d | ∀ w : List Bool, w.length < K n → ∀ t : ℝ, |t| ≤ Real.log n → fullRatio (Pi n) (A n) unit d (lam n) (direction (K n) m (haar w)) t ≤ ENNReal.ofReal (Real.exp (R*(1+t^2)))}

/-- Every condition holds with probability tending to one. -/
theorem tendsto_measure_pi_compl_good [IsProbabilityMeasure P]
    (h : Scheme Pi lam A B K l₀ m c C M S ε ζ) (hP : Compensated P unit l₀)
      (hc : Conditions P Pi lam A B K m R) (o : Kind) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => P) (good Pi lam A B K l₀ m R n o)ᶜ) atTop (𝓝 0) := by
  have p (k : ℕ) : (0 : ℝ) < 1/((k : ℝ)+1) := by positivity
  rcases o with ⟨s,k⟩ | ⟨i,q,k⟩ | ⟨i,k⟩ | _ | k
  · cases s
    · refine (hc.uniform _ (p k)).congr fun n => congrArg _ ?_
      ext d
      simp [good]
    · refine (hc.close _ (p k)).congr fun n => congrArg _ ?_
      ext d
      simp [good]
  · exact hc.ratio _ _ (combine_isStep i.2.1 _) (fun _ hx => combine_zero _ _ hx) q _ (p k)
  · have t : Tendsto (fun n => (∑ a, |(i.2.2 a : ℝ)|)*(C/c^2*((2 : ℝ)^(max (K n) (∑ a, (i.2.1 a).1)))⁻¹)) atTop (𝓝 0) := by
      have h₁ : Tendsto (fun k : ℕ => ((2 : ℝ)^k)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
      have h₂ : Tendsto (fun n => max (K n) (∑ a, (i.2.1 a).1)) atTop atTop := tendsto_atTop_mono (fun n => le_max_left _ _) h.depth
      simpa using ((h₁.comp h₂).const_mul (C/c^2)).const_mul (∑ a, |(i.2.2 a : ℝ)|)
    have mg (J : ℕ) : Measurable (CenteringError.gap J m (combine i.2.1 fun a => i.2.2 a)) := CenteringError.measurable_gap h.regular.measurable (combine_isStep _ _).measurable
    have t₂ :=
        tendsto_score
          (g := fun n => CenteringError.gap (max (K n) (∑ a, (i.2.1 a).1)) m
            (combine i.2.1 fun a => i.2.2 a)) hP h.integrable_true h.nonneg_true (fun n => mg _)
              (fun n x => CenteringError.gap_le h.regular
                ((combine_isStep _ _).mono (le_max_right _ _)) (fun _ hx => combine_zero _ _ hx)
                  (abs_combine_le_sum _ _) x) t (p k)
    refine t₂.congr' ?_
    filter_upwards [h.depth.eventually_ge_atTop (∑ a, (i.2.1 a).1)] with n hn
    rw [max_eq_left hn]
    refine congrArg _ ?_
    ext d
    simp [good]
  · refine hc.shift.congr fun n => congrArg _ ?_
    ext d
    simp [good]
  · refine (tendsto_error h hP (p k)).congr fun n => congrArg _ ?_
    ext d
    simp [good]

/-- A sequence that satisfies every condition in the limit has a typical part. -/
theorem typical (h : Scheme Pi lam A B K l₀ m c C M S ε ζ) (hR : 0 ≤ R) {N : ℕ → ℕ} (hN : StrictMono N) {d : ∀ j, Fin (N j) → ℝ × Bool} (hd : ∀ o, ∀ᶠ j in atTop, d j ∈ good Pi lam A B K l₀ m R (N j) o) {r : ℝ} (hr : ∀ j x, √(N j : ℝ)*|atRisk (d j) x-m x| ≤ r) :
    ∃ a : ℕ, Typical Pi lam A B K l₀ m r R (fun j => N (j+a)) fun j => d (j+a) := by
  have small (η : ℝ) (hη : 0 < η) : ∃ k : ℕ, 1/((k : ℝ)+1) < η := exists_nat_one_div_lt hη
  have h₁ : ∀ᶠ j in atTop, 0 < N j ∧ total (Pi (N j)) univ unit (d j) (lam (N j)) ≠ ⊤ := by
    filter_upwards [hd (.inl (true,1)),eventually_gt_atTop 0] with j hj hj'
    refine ⟨hj'.trans_le (hN.id_le j),fun ht => ?_⟩
    have h₂ : ENNReal.ofReal (1-1/(((1 : ℕ) : ℝ)+1)) ≤ posterior (Pi (N j)) unit (d j) (lam (N j)) (A (N j)) := hj
    rw [posterior_apply (h.measurable_close _),ht,ENNReal.inv_top,zero_mul,nonpos_iff_eq_zero,ENNReal.ofReal_eq_zero] at h₂
    norm_num at h₂
  obtain ⟨a,ha⟩ := eventually_atTop.mp h₁
  have shift {p : ℕ → Prop} (hp : ∀ᶠ j in atTop, p j) : ∀ᶠ j in atTop, p (j+a) := (tendsto_add_atTop_nat a).eventually hp
  have mass (s : Bool) : Tendsto (fun j => posterior (Pi (N (j+a))) unit (d (j+a)) (lam (N (j+a))) (if s then A (N (j+a)) else B (N (j+a)))ᶜ) atTop (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.mpr fun η hη => ?_
    obtain ⟨k,hk⟩ : ∃ k : ℕ, ENNReal.ofReal (1/((k : ℝ)+1)) ≤ η := by
      by_cases ht : η = ⊤
      · exact ⟨0,ht ▸ le_top⟩
      · obtain ⟨k,hk⟩ := small η.toReal (ENNReal.toReal_pos hη.ne' ht)
        exact ⟨k,ENNReal.ofReal_le_of_le_toReal hk.le⟩
    filter_upwards [shift (hd (.inl (s,k)))] with j hj
    have hp : IsProbabilityMeasure (posterior (Pi (N (j+a))) unit (d (j+a)) (lam (N (j+a)))) :=
        isProbabilityMeasure_posterior (total_ne_zero (h.prior_ne_zero _) (h.measurable _) _)
          (ha (j+a) (Nat.le_add_left a j)).2
    have hs : MeasurableSet (if s then A (N (j+a)) else B (N (j+a))) := by
      cases s
      · exact h.measurable_uniform _
      · exact h.measurable_close _
    have h₂ : ENNReal.ofReal (1-1/((k : ℝ)+1)) ≤ posterior (Pi (N (j+a))) unit (d (j+a)) (lam (N (j+a))) (if s then A (N (j+a)) else B (N (j+a))) := hj
    rw [prob_compl_eq_one_sub hs]
    refine le_trans (tsub_le_iff_right.mpr ?_) hk
    refine le_trans (le_of_eq ?_) (add_le_add_right h₂ _)
    have h₃ : 1/((k : ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    rw [← ENNReal.ofReal_add (by positivity) (sub_nonneg.mpr h₃),add_sub_cancel,ENNReal.ofReal_one]
  refine ⟨a,⟨fun j => (ha (j+a) (Nat.le_add_left a j)).1,hN.tendsto_atTop.comp (tendsto_add_atTop_nat a),fun j => hr (j+a),fun j => (ha (j+a) (Nat.le_add_left a j)).2,mass true,mass false,fun i q => ?_,hR,?_,fun i => ?_,?_⟩⟩
  · refine (ENNReal.tendsto_nhds ENNReal.one_ne_top).mpr fun η hη => ?_
    obtain ⟨k,hk⟩ : ∃ k : ℕ, ENNReal.ofReal (1/((k : ℝ)+1)) ≤ η := by
      by_cases ht : η = ⊤
      · exact ⟨0,ht ▸ le_top⟩
      · obtain ⟨k,hk⟩ := small η.toReal (ENNReal.toReal_pos hη.ne' ht)
        exact ⟨k,ENNReal.ofReal_le_of_le_toReal hk.le⟩
    filter_upwards [shift (hd (.inr (.inl (i,q,k))))] with j hj
    exact Icc_subset_Icc (tsub_le_tsub_left hk 1) (add_le_add_right hk 1) hj
  · filter_upwards
      [shift (hd (.inr (.inr (.inr none)))),
        (tendsto_add_atTop_nat a).eventually
          (hN.tendsto_atTop.eventually (eventually_depth_log_le h.scale h.depth))] with j h₁ h₂ w hw
            t ht
    refine h₁ w hw t (ht.le.trans (le_trans (Real.sqrt_le_sqrt ?_) h₂))
    exact_mod_cast hw
  · refine Metric.tendsto_nhds.mpr fun η hη => ?_
    obtain ⟨k,hk⟩ := small η hη
    filter_upwards [shift (hd (.inr (.inr (.inl (i,k)))))] with j hj
    rw [Real.dist_eq,sub_zero]
    exact lt_of_le_of_lt hj hk
  · refine Metric.tendsto_nhds.mpr fun η hη => ?_
    obtain ⟨k,hk⟩ := small η hη
    filter_upwards [shift (hd (.inr (.inr (.inr (some k)))))] with j hj
    have h₀ : 0 ≤ error (K (N (j+a))) l₀ m (d (j+a)) := HazardLevels.error_nonneg
    rw [Real.dist_eq,sub_zero,abs_of_nonneg h₀]
    exact lt_of_le_of_lt hj hk

/-- Castillo and van der Pas, Theorem 3, for a law of an observation with the compensator of the hazard rate. -/
theorem donsker [IsProbabilityMeasure P] (hs : ∀ᵐ z ∂P, z.1 ∈ Icc (0 : ℝ) 1) (hP : Compensated P unit l₀) (h : Scheme Pi lam A B K l₀ (riskMean P) c C M S ε ζ) (hc : Conditions P Pi lam A B K (riskMean P) R) :
    ∃ L : Measure (LInf I), HazardLimit.IsLimit (clock l₀ (riskMean P)) 0 1 L ∧ ∀ η : ℝ, 0 < η → Tendsto (fun n => (Measure.pi fun _ : Fin n => P) {d | η < distance (posterior (Pi n) unit d (lam n)) (fun θ => process (K n) l₀ (riskMean P) d (lam n θ)) L}) atTop (𝓝 0) := by
  obtain ⟨f,hf⟩ := exists_surjective_nat Kind
  let U (r : ℝ) (n : ℕ) : Set (Fin n → ℝ × Bool) := {d | ∀ x, √(n : ℝ)*|atRisk d x-riskMean P x| ≤ r}
  have hU (r : ℝ) (hr : 0 < r) : ∀ᶠ n in atTop, (Measure.pi fun _ : Fin n => P) (U r n)ᶜ ≤ ENNReal.ofReal (riskConstant/r) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    refine le_trans (measure_mono fun d hd => ?_) (risk_le zero_le_one hs hn hr)
    change ¬∀ x, _ at hd
    push Not at hd
    exact hd
  -- the transfer to sequences of data
  have key (r : ℝ) (V : ∀ n, Set (Fin n → ℝ × Bool)) (hV : ∀ (N : ℕ → ℕ) (d : ∀ j, Fin (N j) → ℝ × Bool), Typical Pi lam A B K l₀ (riskMean P) r R N d → ∃ j, d j ∉ V (N j)) :
      Tendsto (fun n => (Measure.pi fun _ : Fin n => P) (V n ∩ U r n)) atTop (𝓝 0) := by
    refine ProbabilityTransfer.tendsto_zero
        (C := fun n k => good Pi lam A B K l₀ (riskMean P) R n (f k))
          (fun k => tendsto_measure_pi_compl_good h hP hc (f k)) fun N hN d hd => ?_
    by_contra hn
    push Not at hn
    obtain ⟨a,ha⟩ := typical h hc.shift_nonneg hN (fun o => by
      obtain ⟨k,rfl⟩ := hf o
      exact hd k) fun j => (hn j).2
    obtain ⟨j,hj⟩ := hV _ _ ha
    exact hj (hn (j+a)).1
  -- a typical sequence exists
  obtain ⟨L,hL⟩ : ∃ L : Measure (LInf I), HazardLimit.IsLimit (clock l₀ (riskMean P)) 0 1 L := by
    by_contra hn
    let r : ℝ := 2*riskConstant+1
    have hr : 0 < r := by linarith [riskConstant_nonneg]
    have t := key r (fun _ => univ) fun N d hd => by
      obtain ⟨L,hL,-⟩ := sequence_limit h hd
      exact absurd ⟨L,hL⟩ hn
    obtain ⟨n,h₁,h₂⟩ := ((t.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1/2)))).and (hU r hr)).exists
    have h₃ : (1 : ℝ≥0∞) ≤ (Measure.pi fun _ : Fin n => P) (univ ∩ U r n)+(Measure.pi fun _ : Fin n => P) (U r n)ᶜ := by
      rw [univ_inter,← measure_univ (μ := Measure.pi fun _ : Fin n => P),← union_compl_self (U r n)]
      exact measure_union_le _ _
    have h₄ : riskConstant/r ≤ 1/2 := by
      rw [div_le_iff₀ hr]
      change riskConstant ≤ 1/2*(2*riskConstant+1)
      linarith
    have h₅ := ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h₂) h₁ (h₂.trans (ENNReal.ofReal_le_ofReal h₄))
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),show (1/2+1/2 : ℝ) = 1 by norm_num,ENNReal.ofReal_one] at h₅
    exact absurd h₃ (not_le.mpr h₅)
  refine ⟨L,hL,fun η hη => ?_⟩
  have hLp := hL.probability
  let V (n : ℕ) : Set (Fin n → ℝ × Bool) := {d | η < distance (posterior (Pi n) unit d (lam n)) (fun θ => process (K n) l₀ (riskMean P) d (lam n θ)) L}
  have t (r : ℝ) := key r V fun N d hd => by
    obtain ⟨L',hL',hw⟩ := sequence_limit h hd
    rw [hL'.unique hL] at hw
    have hp := isProbabilityMeasure_posterior h hd
    obtain ⟨j,hj⟩ := ((distance_tendsto hw hL.tight).eventually (gt_mem_nhds hη)).exists
    exact ⟨j,not_lt.mpr hj.le⟩
  refine ENNReal.tendsto_nhds_zero.mpr fun ρ hρ => ?_
  obtain ⟨r,hr,hr'⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal (riskConstant/r) ≤ ρ/2 := by
    have h₁ : Tendsto (fun r : ℝ => ENNReal.ofReal (riskConstant/r)) atTop (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_const_nhds (x := riskConstant).div_atTop tendsto_id)
      rw [ENNReal.ofReal_zero] at this
      exact this
    exact ((eventually_gt_atTop 0).and (h₁.eventually (ge_mem_nhds (ENNReal.half_pos hρ.ne')))).exists
  filter_upwards [(t r).eventually (ge_mem_nhds (ENNReal.half_pos hρ.ne')),hU r hr] with n h₁ h₂
  have h₃ : V n ⊆ (V n ∩ U r n) ∪ (U r n)ᶜ := fun d hd => by
    by_cases hu : d ∈ U r n
    · exact Or.inl ⟨hd,hu⟩
    · exact Or.inr hu
  exact (measure_mono h₃).trans ((measure_union_le _ _).trans ((add_le_add h₁ (h₂.trans hr')).trans_eq (ENNReal.add_halves ρ)))

/-- Castillo and van der Pas, Theorem 3, in the model (M) with independent censoring. -/
theorem bernstein_von_mises_cumulativeHazard {F G : Measure ℝ} {M' D : ℝ}
    (hM : SurvivalStudy.Model F G l₀ M' D)
      (h : Scheme Pi lam A B K l₀ (SurvivalStudy.risk F G) c C M S ε ζ)
        (hc : Conditions (dataLaw F G) Pi lam A B K (SurvivalStudy.risk F G) R) :
    ∃ L : Measure (LInf I), HazardLimit.IsLimit (clock l₀ (SurvivalStudy.risk F G)) 0 1 L ∧ ∀ η : ℝ, 0 < η → Tendsto (fun n => (Measure.pi fun _ : Fin n => dataLaw F G) {d | η < distance (posterior (Pi n) unit d (lam n)) (fun θ => process (K n) l₀ (SurvivalStudy.risk F G) d (lam n θ)) L}) atTop (𝓝 0) := by
  have := hM.survival
  have := hM.censoring
  have := SurvivalStudy.isProbabilityMeasure_dataLaw (F := F) (G := G)
  exact donsker hM.data_support hM.compensated h hc

end NonparametricBayes.HazardDonsker
