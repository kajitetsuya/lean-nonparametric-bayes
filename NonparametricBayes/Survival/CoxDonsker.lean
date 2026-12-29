/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.Survival.CoxTypicality
import NonparametricBayes.Survival.CoxTightness
import NonparametricBayes.Survival.CoxPoint
import NonparametricBayes.Survival.CoxGapLevels

/-! # The joint Bayesian Donsker theorem in the Cox model
Theorem 2 of Ning and Castillo, arXiv:2205.12489v3, p. 14 of the PDF. The joint posterior law of the scaled regression vector and the scaled cumulative baseline hazard is close to a Gaussian law with continuous paths, in the bounded-Lipschitz distance and with probability tending to one.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter unitInterval
open EmpiricalProcess.CubeRoot (toLInf toLInf_apply)
open scoped ENNReal Topology
noncomputable section
namespace NonparametricBayes.CoxDonsker
open DyadicMean HaarDensity HazardExpansion HazardPath HazardFunctional HazardSequence DyadicTime TentTail PathModulus CoxExpansion CoxPairing CoxDirection CoxMarginal CoxFamily CoxHaar CoxLevels CoxEfficient CoxScore CoxMoments CoxSequence CoxTypicality CoxTightness CoxPoint CoxGapLevels HazardDonsker LimitTransfer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {k : ℕ}

/-- The values of the joint process: the scaled linear functions of the regression vector, and the scaled cumulative baseline hazard. -/
def jointAt {n : ℕ} (K : ℕ) (θ₀ : V) (l₀ : ℝ → ℝ) (M : Moments V) (e : Fin k → V) (d : Fin n → ℝ × Bool × V) (θ : V) (l : ℝ → ℝ) : Point k → ℝ
  | Sum.inl i => valueAt θ₀ l₀ M d (functionalAt l₀ M e (linear i)) θ l
  | Sum.inr s => CoxCenter.path K θ₀ l₀ M d l s

/-- The joint process as a bounded function. -/
def joint {n : ℕ} (K : ℕ) (θ₀ : V) (l₀ : ℝ → ℝ) (M : Moments V) (e : Fin k → V) (d : Fin n → ℝ × Bool × V) (θ : V) (l : ℝ → ℝ) : LInf (Point k) := toLInf (jointAt K θ₀ l₀ M e d θ l)

section fixed
variable {n J : ℕ} {θ₀ θ : V} {M : Moments V} {e : Fin k → V} {d : Fin n → ℝ × Bool × V} {l l₀ : ℝ → ℝ} (hn : 0 < n) (hs : IsStep J l) (hl : Integrable l unit) (hl₀ : Integrable l₀ unit)
include hn hs hl hl₀

theorem path_continuous : Continuous (CoxCenter.path J θ₀ l₀ M d l) := by
  rw [CoxTightness.path_eq_tentPath hn hs hl hl₀]
  exact continuous_tentPath _ _ _

theorem joint_apply (t : Point k) : joint J θ₀ l₀ M e d θ l t = jointAt J θ₀ l₀ M e d θ l t := by
  refine toLInf_apply (f := jointAt J θ₀ l₀ M e d θ l) ?_ t
  obtain ⟨a,ha⟩ := (finite_range fun i : Fin k => ‖jointAt J θ₀ l₀ M e d θ l (linear i)‖).bddAbove
  obtain ⟨b,hb⟩ := (isCompact_range (path_continuous (θ₀ := θ₀) (M := M) (d := d) hn hs hl hl₀).norm).bddAbove
  refine ⟨max a b,?_⟩
  rintro _ ⟨i | s,rfl⟩
  · exact (ha ⟨i,rfl⟩).trans (le_max_left _ _)
  · exact (hb ⟨s,rfl⟩).trans (le_max_right _ _)

/-- Every joint path is uniformly continuous on the index set. -/
theorem exists_abs_joint_le {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ s t : Point k, dist s t < δ →
    |joint J θ₀ l₀ M e d θ l s-joint J θ₀ l₀ M e d θ l t| ≤ ε := by
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous (path_continuous (θ₀ := θ₀) (M := M) (d := d) hn hs hl hl₀)) ε hε
  refine ⟨min 1 δ,lt_min one_pos hδ,fun s t hst => ?_⟩
  rw [joint_apply hn hs hl hl₀,joint_apply hn hs hl hl₀]
  rcases near_cases (hst.trans_le (min_le_left _ _)) with rfl | ⟨a,b,rfl,rfl⟩
  · rw [sub_self,abs_zero]
    exact hε.le
  · have h₁ : dist a b < δ := hst.trans_le (min_le_right _ _)
    exact (h h₁).le
end fixed

/-- Condition (C2) of the paper in probability, for the directions of the Haar functions below the cut-off. The absolute values of t are at most the logarithm of the sample size. -/
structure Levels [MeasurableSpace V] {Θ : ℕ → Type*} [∀ n, MeasurableSpace (Θ n)] (P : Measure (ℝ × Bool × V)) (Pi : ∀ n, Measure (Θ n)) (th : ∀ n, Θ n → V) (lam : ∀ n, Θ n → ℝ → ℝ) (A : ∀ n, Set (Θ n)) (K : ℕ → ℕ) (l₀ : ℝ → ℝ) (M : Moments V) (R : ℝ) : Prop where
  shift_nonneg : 0 ≤ R
  shift : Tendsto (fun n => (Measure.pi fun _ : Fin n => P) {d | ∃ w : List Bool, w.length < K n ∧ ∃ t : ℝ, |t| ≤ Real.log n ∧ ENNReal.ofReal (Real.exp (R*(1+t^2))) <
    TiltPosterior.changeRatio (Pi n) (logLikelihood d (th n) (lam n)) (A n) (movedLikelihood d (th n) (lam n) (haarVector l₀ M w) (projection (K n) M (haarVector l₀ M w) (haar w)) t)}) atTop (𝓝 0)

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {Θ : ℕ → Type*} [∀ n, MeasurableSpace (Θ n)] {Pi : ∀ n, Measure (Θ n)} {th : ∀ n, Θ n → V} {lam : ∀ n, Θ n → ℝ → ℝ} {A : ∀ n, Set (Θ n)} {K : ℕ → ℕ} {θ₀ : V} {l₀ : ℝ → ℝ} {M : Moments V} {C m L c κ F S : ℝ} {ε ζ : ℕ → ℝ} {δ R : ℝ} {e : Fin k → V}

section sequence
variable {N : ℕ → ℕ} {d : ∀ j, Fin (N j) → ℝ × Bool × V} (h : Scheme Pi th lam A K θ₀ l₀ M C m L c κ ε) (hf : Fine lam A K l₀ F S ε ζ) (hd : Typical Pi th lam A θ₀ M c δ N d) (hs : Shifted Pi th lam A K θ₀ l₀ M R N d)
  (hr : ∀ o : Comb (dyadic k), Tendsto (fun j => ratioAt (Pi (N j)) (th (N j)) (lam (N j)) (A (N j)) (K (N j)) M (d j) (combined (functionalAt l₀ M e) o)) atTop (𝓝 1))
  (hg : ∀ o : Comb (dyadic k), Tendsto (fun j => gapAt θ₀ l₀ (K (N j)) M (d j) (combined (functionalAt l₀ M e) o)) atTop (𝓝 0))
include h hf hd

omit [FiniteDimensional ℝ V] in
theorem joint_measurable (j : ℕ) (t : Point k) : Measurable fun θ => joint (K (N j)) θ₀ l₀ M e (d j) (th (N j) θ) (lam (N j) θ) t := by
  simp only [joint_apply (hd.size_pos j) (hf.step _ _) (h.integrable _ _) h.integrable_true]
  rcases t with i | s
  · exact measurable_scaled (h.measurable_vector _) (h.measurable _) h.measurable_true (functionalAt_measurable (linear i)) θ₀ _ _ _ _
  · change Measurable fun θ => CoxCenter.path (K (N j)) θ₀ l₀ M (d j) (lam (N j) θ) s
    simp only
        [CoxTightness.path_eq_tentPath (hd.size_pos j) (hf.step _ _) (h.integrable _ _)
          h.integrable_true]
    have h₁ : Measurable fun θ => CoxCenter.coefficientAt θ₀ l₀ M (d j) base (lam (N j) θ) := measurable_scaled (th := fun _ : Θ (N j) => θ₀) measurable_const (h.measurable _) h.measurable_true (measurable_one.indicator measurableSet_Ioc) θ₀ M (d j) 0 (leastVector l₀ M 0 base)
    have h₂ := measurable_coefficients (N := N) (d := d) (θ₀ := θ₀) (M := M) h j
    unfold tentPath tentLevel
    exact (h₁.mul_const _).add (Finset.measurable_fun_sum _ fun k _ => Finset.measurable_fun_sum _ fun w _ => ((h₂ w).div_const _).mul_const _)

omit [BorelSpace V] in
/-- At the linear functions and the dyadic times, the joint process has the values of the functionals. -/
theorem eventually_joint_eq_valueAt {t : Point k} (ht : t ∈ dyadic k) : ∀ᶠ j in atTop, ∀ θ,
    joint (K (N j)) θ₀ l₀ M e (d j) (th (N j) θ) (lam (N j) θ) t =
      valueAt θ₀ l₀ M (d j) (functionalAt l₀ M e t) (th (N j) θ) (lam (N j) θ) := by
  rcases ht with ⟨i,rfl⟩ | ⟨p,rfl⟩
  · exact Eventually.of_forall fun j θ => joint_apply (hd.size_pos j) (hf.step _ θ) (h.integrable _ θ) h.integrable_true _
  · filter_upwards [(hf.depth.comp hd.size).eventually_ge_atTop p.1] with j hj θ
    rw [joint_apply (hd.size_pos j) (hf.step _ θ) (h.integrable _ θ) h.integrable_true]
    exact (CoxCenter.path_eq_coefficientAt h.smooth h.information_pos h.information (hd.size_pos j)
        (hf.step _ θ) (h.integrable _ θ) h.integrable_true ((before_isStep p).mono hj)).trans
          (CoxCenter.scaled_eq_coefficientAt _).symm

include hs hr hg

/-- Equicontinuity of the joint process. -/
theorem asymptoticallyEquicontinuous_posterior :
    AsymptoticallyEquicontinuous
      (fun j => TiltPosterior.posterior (Pi (N j)) (logLikelihood (d j) (th (N j)) (lam (N j))))
        (fun j θ => joint (K (N j)) θ₀ l₀ M e (d j) (th (N j) θ) (lam (N j) θ)) atTop := by
  let t₀ : Point k := instant (time (0,1))
  have ht : t₀ ∈ dyadic k := Or.inr ⟨(0,1),rfl⟩
  have one (y : Index V) : ∑ _i : Fin 1, ((1 : ℚ) : ℝ) • y = y := by rw [Finset.univ_unique,Finset.sum_singleton,Rat.cast_one,one_smul]
  have E := combination_expansion h hd (x := fun _ : Fin 1 => functionalAt l₀ M e t₀) (fun _ => functionalAt_admissible h.smooth h.integrable_true h.information_pos h.information hf.depth hf.cutoff ht)
    (fun _ => by
      have h₁ := hg ⟨1,fun _ => ⟨t₀,ht⟩,fun _ => 1⟩
      simp only [combined,one] at h₁
      exact h₁)
    (fun q => hr ⟨1,fun _ => ⟨t₀,ht⟩,q⟩) fun _ => 1
  have e₁ : (fun j (θ : Θ (N j)) => valueAt θ₀ l₀ M (d j) (∑ _i : Fin 1, ((1 : ℚ) : ℝ) • functionalAt l₀ M e t₀) (th (N j) θ) (lam (N j) θ)) = fun j θ => CoxCenter.coefficientAt θ₀ l₀ M (d j) base (lam (N j) θ) := by
    funext j θ
    rw [one]
    refine (CoxCenter.scaled_eq_coefficientAt (b := before (time (0,1))) (th (N j) θ)).trans ?_
    rw [time_one]
    rfl
  rw [e₁] at E
  have hq := CoxTightness.asymptoticallyEquicontinuous_posterior h hf hd hs E
  intro η ρ hη hρ
  obtain ⟨r,hr₀,h₁⟩ := hq η ρ hη hρ
  refine ⟨min 1 r,lt_min one_pos hr₀,lt_of_le_of_lt (limsup_le_limsup (Eventually.of_forall fun j => measure_mono fun θ hθ => ?_)) h₁⟩
  obtain ⟨s,t,hst,hv⟩ := hθ
  rw [joint_apply (hd.size_pos j) (hf.step _ θ) (h.integrable _ θ) h.integrable_true,joint_apply (hd.size_pos j) (hf.step _ θ) (h.integrable _ θ) h.integrable_true] at hv
  rcases near_cases (hst.trans_le (min_le_left _ _)) with rfl | ⟨a,b,rfl,rfl⟩
  · rw [sub_self,abs_zero] at hv
    exact absurd hv (not_lt.mpr hη.le)
  · refine ⟨a,b,hst.trans_le (min_le_right _ _),?_⟩
    change η < |(CoxTightness.process (K (N j)) θ₀ l₀ M (d j) (lam (N j) θ)) a-(CoxTightness.process (K (N j)) θ₀ l₀ M (d j) (lam (N j) θ)) b|
    rw [CoxTightness.process_apply (hd.size_pos j) (hf.step _ θ) (h.integrable _ θ) h.integrable_true,CoxTightness.process_apply (hd.size_pos j) (hf.step _ θ) (h.integrable _ θ) h.integrable_true]
    exact hv

/-- The weak limit of the joint process for a sequence of data. -/
theorem exists_sequence : ∃ Q : Measure (LInf (Point k)),
    GaussianLimit (fun s t => covariance l₀ M (functionalAt l₀ M e s) (functionalAt l₀ M e t)) Q ∧
      (∀ᵐ z ∂Q, Continuous fun s : I => z (instant s)) ∧
    WeakConv (fun j => TiltPosterior.posterior (Pi (N j)) (logLikelihood (d j) (th (N j)) (lam (N j)))) (fun j θ => joint (K (N j)) θ₀ l₀ M e (d j) (th (N j) θ) (lam (N j) θ)) atTop Q := by
  have hp := isProbabilityMeasure_posterior h hd
  obtain ⟨Q,q₁,q₂,q₃,q₄⟩ :=
      exists_family h hd totallyBounded_point dense_dyadic (x := functionalAt l₀ M e)
        (fun t ht => functionalAt_admissible h.smooth h.integrable_true h.information_pos
          h.information hf.depth hf.cutoff ht)
    (continuous_covariance h.smooth h.integrable_true h.information_pos h.information h.nonneg_true
      hf.bound) (joint_measurable h hf hd) (fun t ht => eventually_joint_eq_valueAt h hf hd ht)
    (fun t ht => by
      have h₃ := hg ⟨1,fun _ => ⟨t,ht⟩,fun _ => 1⟩
      simpa [combined] using h₃)
    (fun a s hs q => hr ⟨a,fun i => ⟨s i,hs i⟩,q⟩)
      (asymptoticallyEquicontinuous_posterior h hf hd hs hr hg)
  refine ⟨Q,⟨q₁,q₂,q₃⟩,?_,q₄⟩
  filter_upwards
      [exists_paths q₄ fun j θ η hη => exists_abs_joint_le (hd.size_pos j) (hf.step _ θ)
        (h.integrable _ θ) h.integrable_true hη] with z hz
  refine Metric.continuous_iff.mpr fun b η hη => ?_
  obtain ⟨r,hr₀,h₁⟩ := hz (η/2) (by positivity)
  exact ⟨r,hr₀,fun a hab => (h₁ (instant a) (instant b) hab).trans_lt (by linarith)⟩
end sequence

variable {P : Measure (ℝ × Bool × V)} {T : Type*} {D : Set T} {x : T → Index V}

/-- The data that satisfy a condition. The last two kinds are the total projection error and the condition (C2). -/
def goodAll (Pi : ∀ n, Measure (Θ n)) (th : ∀ n, Θ n → V) (lam : ∀ n, Θ n → ℝ → ℝ) (A : ∀ n, Set (Θ n)) (K : ℕ → ℕ) (θ₀ : V) (l₀ : ℝ → ℝ) (M : Moments V) (c R : ℝ) (x : T → Index V) (n : ℕ) : Kind D ⊕ Option ℕ → Set (Fin n → ℝ × Bool × V)
  | .inl o => good Pi th lam A K θ₀ l₀ M c x n o
  | .inr (some i) => {d | shiftError (K n) (haarGap θ₀ l₀ (K n) M d (haarVector l₀ M)) ≤ 1/((i : ℝ)+1)}
  | .inr none => {d | ∀ w : List Bool, w.length < K n → ∀ t : ℝ, |t| ≤ Real.log n →
      TiltPosterior.changeRatio (Pi n) (logLikelihood d (th n) (lam n)) (A n) (movedLikelihood d (th n) (lam n) (haarVector l₀ M w) (projection (K n) M (haarVector l₀ M w) (haar w)) t) ≤ ENNReal.ofReal (Real.exp (R*(1+t^2)))}

/-- Every condition holds with probability tending to one. -/
theorem tendsto_measure_pi_compl_goodAll [IsProbabilityMeasure P]
    (h : Scheme Pi th lam A K θ₀ l₀ M C m L c κ ε) (hf : Fine lam A K l₀ F S ε ζ)
      (hP : Compensated P unit θ₀ l₀) (hz : ∀ᵐ z ∂P, ‖z.2.2‖ ≤ c)
        (hx : ∀ t ∈ D, Admissible K l₀ M ε (x t).1 (x t).2.1 (x t).2.2)
          (hc : Conditions P Pi th lam A K M D x) (hl : Levels P Pi th lam A K l₀ M R)
            (o : Kind D ⊕ Option ℕ) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => P) (goodAll Pi th lam A K θ₀ l₀ M c R x n o)ᶜ) atTop (𝓝 0) := by
  rcases o with o | _ | i
  · exact tendsto_measure_pi_compl_good h hP hz hx hc o
  · refine hl.shift.congr fun n => congrArg _ ?_
    ext d
    simp [goodAll]
  · refine (tendsto_haarGap (a := haarVector l₀ M) (H := F*C*m⁻¹/κ) h.smooth hP h.integrable_true
      h.nonneg_true h.covariate_nonneg hz
        (fun w => norm_leastVector_le_inv_div h.smooth h.integrable_true h.information_pos
          h.information h.nonneg_true hf.bound (haar_isStep w).measurable (abs_haar_le_sqrt w)
            (HazardBounds.integral_haar_abs_le w)) hf.depth
              (by positivity : (0 : ℝ) < 1/((i : ℝ)+1))).congr fun n => congrArg _ ?_
    ext d
    simp [goodAll]

omit [FiniteDimensional ℝ V] in
/-- A sequence that satisfies every condition in the limit has a typical part, with the conditions for the high levels. -/
theorem typical_all (h : Scheme Pi th lam A K θ₀ l₀ M C m L c κ ε) (hf : Fine lam A K l₀ F S ε ζ) (hR : 0 ≤ R) {N : ℕ → ℕ} (hN : StrictMono N) {d : ∀ j, Fin (N j) → ℝ × Bool × V} (hd : ∀ o : Kind D ⊕ Option ℕ, ∀ᶠ j in atTop, d j ∈ goodAll Pi th lam A K θ₀ l₀ M c R x (N j) o) (hδ : 0 ≤ δ) (hr : ∀ j, Close θ₀ (d j) M δ) :
    ∃ a : ℕ, Typical Pi th lam A θ₀ M c δ (fun j => N (j+a)) (fun j => d (j+a)) ∧ Shifted Pi th lam A K θ₀ l₀ M R (fun j => N (j+a)) (fun j => d (j+a)) ∧
      (∀ o : Comb D, Tendsto (fun j => ratioAt (Pi (N (j+a))) (th (N (j+a))) (lam (N (j+a))) (A (N (j+a))) (K (N (j+a))) M (d (j+a)) (combined x o)) atTop (𝓝 1)) ∧
      ∀ o : Comb D, Tendsto (fun j => gapAt θ₀ l₀ (K (N (j+a))) M (d (j+a)) (combined x o)) atTop (𝓝 0) := by
  obtain ⟨a,h₁,h₂,h₃⟩ := typical h hN (fun o => hd (.inl o)) hδ hr
  refine ⟨a,h₁,⟨hR,?_,?_⟩,h₂,h₃⟩
  · filter_upwards
      [(tendsto_add_atTop_nat a).eventually (hd (.inr none)),
        h₁.size.eventually (eventually_depth_log_le hf.scale hf.depth)] with j h₄ h₅ w hw t ht
    refine h₄ w hw t (ht.le.trans (le_trans (Real.sqrt_le_sqrt ?_) h₅))
    exact_mod_cast hw
  · refine Metric.tendsto_nhds.mpr fun η hη => ?_
    obtain ⟨i,hi⟩ := exists_nat_one_div_lt hη
    filter_upwards [(tendsto_add_atTop_nat a).eventually (hd (.inr (some i)))] with j hj
    have h₀ : 0 ≤ shiftError (K (N (j+a))) (haarGap θ₀ l₀ (K (N (j+a))) M (d (j+a)) (haarVector l₀ M)) := by
      unfold shiftError tailBound
      exact Finset.sum_nonneg fun i _ => div_nonneg (levelMax_nonneg _ i) (by positivity)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg h₀]
    exact lt_of_le_of_lt hj hi

/-- Ning and Castillo, Theorem 2. The limit is the Gaussian law with the covariance of the efficient limits. Its paths are continuous. -/
theorem bernstein_von_mises_joint [IsProbabilityMeasure P] {ρ B : ℝ} (hD : Design P c B ρ)
    (hP : Compensated P unit θ₀ l₀) (h : Scheme Pi th lam A K θ₀ l₀ (population θ₀ P) C m L c κ ε)
      (hf : Fine lam A K l₀ F S ε ζ) (e : Fin k → V)
    (hc : Conditions P Pi th lam A K (population θ₀ P) (dyadic k) (functionalAt l₀ (population θ₀ P) e)) (hl : Levels P Pi th lam A K l₀ (population θ₀ P) R) :
    ∃ Q : Measure (LInf (Point k)), GaussianLimit (fun s t => covariance l₀ (population θ₀ P) (functionalAt l₀ (population θ₀ P) e s) (functionalAt l₀ (population θ₀ P) e t)) Q ∧ (∀ᵐ z ∂Q, Continuous fun s : I => z (instant s)) ∧
      ∀ η : ℝ, 0 < η → Tendsto (fun n => (Measure.pi fun _ : Fin n => P) {d | η < distance (TiltPosterior.posterior (Pi n) (logLikelihood d (th n) (lam n))) (fun θ => joint (K n) θ₀ l₀ (population θ₀ P) e d (th n θ) (lam n θ)) Q}) atTop (𝓝 0) := by
  have : Countable (dyadic k) := countable_dyadic.to_subtype
  have hC :=
      tendsto_measure_pi_compl_goodAll h hf hP hD.covariate
        (fun t ht => functionalAt_admissible h.smooth h.integrable_true h.information_pos
          h.information hf.depth hf.cutoff ht) hc hl
  have hU (η : ℝ≥0∞) (hη : 0 < η) := exists_eventually_close_likely_le hD θ₀ hη
  have key (r : ℕ) (N : ℕ → ℕ) (hN : StrictMono N) (d : ∀ j, Fin (N j) → ℝ × Bool × V) (hd : ∀ o : Kind (dyadic k) ⊕ Option ℕ, ∀ᶠ j in atTop, d j ∈ goodAll Pi th lam A K θ₀ l₀ (population θ₀ P) c R (functionalAt l₀ (population θ₀ P) e) (N j) o) (hu : ∀ j, d j ∈ closeData θ₀ P r (N j)) :
      ∃ (a : ℕ) (Q : Measure (LInf (Point k))), GaussianLimit (fun s t => covariance l₀ (population θ₀ P) (functionalAt l₀ (population θ₀ P) e s) (functionalAt l₀ (population θ₀ P) e t)) Q ∧ (∀ᵐ z ∂Q, Continuous fun s : I => z (instant s)) ∧
        (∀ j, IsProbabilityMeasure (TiltPosterior.posterior (Pi (N (j+a))) (logLikelihood (d (j+a)) (th (N (j+a))) (lam (N (j+a)))))) ∧
        WeakConv (fun j => TiltPosterior.posterior (Pi (N (j+a))) (logLikelihood (d (j+a)) (th (N (j+a))) (lam (N (j+a))))) (fun j θ => joint (K (N (j+a))) θ₀ l₀ (population θ₀ P) e (d (j+a)) (th (N (j+a)) θ) (lam (N (j+a)) θ)) atTop Q := by
    obtain ⟨a,h₁,h₂,h₃,h₄⟩ := typical_all h hf hl.shift_nonneg hN hd (by positivity) hu
    obtain ⟨Q,q₁,q₂,q₃⟩ := exists_sequence h hf h₁ h₂ h₃ h₄
    exact ⟨a,Q,q₁,q₂,isProbabilityMeasure_posterior h h₁,q₃⟩
  obtain ⟨Q,hQ,hd⟩ :=
      exists_in (P := P)
        (μ := fun n d => TiltPosterior.posterior (Pi n) (logLikelihood d (th n) (lam n)))
          (X := fun n d θ => joint (K n) θ₀ l₀ (population θ₀ P) e d (th n θ) (lam n θ))
    (C := fun (o : Kind (dyadic k) ⊕ Option ℕ) n => goodAll Pi th lam A K θ₀ l₀ (population θ₀ P) c R (functionalAt l₀ (population θ₀ P) e) n o) (U := fun r n => closeData θ₀ P r n) hC hU fun r N hN d hd hu => by
      obtain ⟨a,Q,q₁,-,q₂,q₃⟩ := key r N hN d hd hu
      exact ⟨a,Q,q₁,q₂,q₃⟩
  obtain ⟨r,N,d,hN,hd',hu⟩ := exists_typical (P := P) (C := fun (o : Kind (dyadic k) ⊕ Option ℕ) n => goodAll Pi th lam A K θ₀ l₀ (population θ₀ P) c R (functionalAt l₀ (population θ₀ P) e) n o) (U := fun r n => closeData θ₀ P r n) hC hU
  obtain ⟨-,Q',q₁,q₂,-,-⟩ := key r N hN d hd' hu
  rw [q₁.unique hQ] at q₂
  exact ⟨Q,hQ,q₂,hd⟩

end NonparametricBayes.CoxDonsker
