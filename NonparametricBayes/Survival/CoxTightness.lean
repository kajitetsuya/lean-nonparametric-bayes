/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.Survival.HazardSequence
import NonparametricBayes.Survival.CoxSequence
import NonparametricBayes.Survival.CoxLevels
import NonparametricBayes.Survival.CoxCenter

/-! # Tightness of the cumulative baseline hazard in the Cox model
The posterior laws of the scaled cumulative baseline hazard, with the centering (19) of Ning and Castillo, arXiv:2205.12489v3, pp. 13 and 14 of the PDF, are asymptotically equicontinuous on the unit interval. This file is for sequences of data that satisfy the conditions in the limit.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter unitInterval
open EmpiricalProcess.CubeRoot (toLInf toLInf_apply)
open scoped ENNReal Topology
noncomputable section
namespace NonparametricBayes.CoxTightness
open DyadicMean HaarDensity HazardExpansion HazardPath HazardFunctional HazardSequence TentTail PathModulus CoxSequence CoxExpansion CoxPairing CoxDirection CoxMarginal CoxFamily CoxHaar CoxLevels CoxEfficient

/-- The mean absolute value is bounded if the Laplace transforms converge. -/
theorem exists_eventually_mean_le {Θ : ℕ → Type*} [∀ j, MeasurableSpace (Θ j)]
    {Pi : ∀ j, Measure (Θ j)} {G : ∀ j, Θ j → ℝ} {A : ∀ j, Set (Θ j)} {X : ∀ j, Θ j → ℝ}
      {G' : ℚ → ∀ j, Θ j → ℝ} {v : ℝ} (E : TiltPosterior.Expansion Pi G A X G' v) :
    ∃ M₀ : ℝ, ∀ᶠ j in atTop, ∫⁻ θ, ENNReal.ofReal |X j θ| ∂TiltPosterior.restricted (Pi j) (G j) (A j) ≤ ENNReal.ofReal M₀ := by
  let S : ℝ := Real.exp (v/2)+1
  have hS : 0 < S := by positivity
  have b (q : ℚ) (hq : (q : ℝ)^2 = 1) : ∀ᶠ j in atTop, ∫⁻ θ, ENNReal.ofReal (Real.exp (q*X j θ)) ∂TiltPosterior.restricted (Pi j) (G j) (A j) ≤ ENNReal.ofReal S := by
    have h₁ := E.tendsto_lintegral_restricted q
    rw [show (q : ℝ)^2/2*v = v/2 by rw [hq]; ring] at h₁
    exact h₁.eventually (ge_mem_nhds ((ENNReal.ofReal_lt_ofReal_iff hS).mpr (lt_add_one _)))
  refine ⟨S+S,?_⟩
  filter_upwards [b 1 (by norm_num),b (-1) (by norm_num)] with j h₁ h₂
  have m (q : ℚ) : Measurable fun θ => ENNReal.ofReal (Real.exp (q*X j θ)) := (Real.measurable_exp.comp ((E.measurable j).const_mul _)).ennreal_ofReal
  rw [ENNReal.ofReal_add hS.le hS.le]
  refine (lintegral_mono fun θ => ?_).trans ((lintegral_add_left (m 1) fun θ => ENNReal.ofReal (Real.exp (((-1 : ℚ) : ℝ)*X j θ))).le.trans (add_le_add h₁ h₂))
  change ENNReal.ofReal |X j θ| ≤ ENNReal.ofReal (Real.exp (((1 : ℚ) : ℝ)*X j θ))+ENNReal.ofReal (Real.exp (((-1 : ℚ) : ℝ)*X j θ))
  rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _),Rat.cast_one,Rat.cast_neg,Rat.cast_one,one_mul,neg_one_mul]
  refine ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨?_,?_⟩)
  · linarith [Real.add_one_le_exp (-X j θ),Real.exp_pos (X j θ)]
  · linarith [Real.add_one_le_exp (X j θ),Real.exp_pos (-X j θ)]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The vector part of the least favorable direction of a Haar function. -/
def haarVector (l₀ : ℝ → ℝ) (M : Moments V) (w : List Bool) : V := leastVector l₀ M 0 (haar w)

/-- The further conditions for the functional theorem. The hazard rates are step functions of depth K n, and they are uniformly close to the true one on the sets A n. The conditions on the rates follow from the conditions (P) and (20) of the paper. -/
structure Fine {Θ : ℕ → Type*} (lam : ∀ n, Θ n → ℝ → ℝ) (A : ∀ n, Set (Θ n)) (K : ℕ → ℕ) (l₀ : ℝ → ℝ) (F S : ℝ) (ε ζ : ℕ → ℝ) : Prop where
  bound : ∀ x ∈ Ioc (0 : ℝ) 1, l₀ x ≤ F
  step : ∀ n θ, IsStep (K n) (lam n θ)
  uniform : ∀ n, ∀ θ ∈ A n, ∀ x ∈ Ioc (0 : ℝ) 1, |lam n θ x-l₀ x| ≤ ζ n
  uniform_rate : Tendsto ζ atTop (𝓝 0)
  depth : Tendsto K atTop atTop
  cutoff : Tendsto (fun n : ℕ => √(n : ℝ)*ε n*((2 : ℝ)^(K n))⁻¹) atTop (𝓝 0)
  scale_nonneg : 0 ≤ S
  scale : ∀ᶠ n in atTop, (K n : ℝ)*2^(K n) ≤ S^2*n
  rate_level : Tendsto (fun n => ε n*K n) atTop (𝓝 0)
  square_level : Tendsto (fun n : ℕ => √(n : ℝ)*ε n^2*K n) atTop (𝓝 0)
  cutoff_level : Tendsto (fun n : ℕ => √(n : ℝ)*ε n*((2 : ℝ)^(K n))⁻¹*K n) atTop (𝓝 0)

/-- The further properties of a sequence of data: condition (C2) of the paper for the Haar functions, and the small projection errors of the scores. -/
structure Shifted {Θ : ℕ → Type*} [∀ n, MeasurableSpace (Θ n)] (Pi : ∀ n, Measure (Θ n)) (th : ∀ n, Θ n → V) (lam : ∀ n, Θ n → ℝ → ℝ) (A : ∀ n, Set (Θ n)) (K : ℕ → ℕ) (θ₀ : V) (l₀ : ℝ → ℝ) (M : Moments V) (R : ℝ) (N : ℕ → ℕ) (d : ∀ j, Fin (N j) → ℝ × Bool × V) : Prop where
  shift_nonneg : 0 ≤ R
  shift : ∀ᶠ j in atTop, ∀ w : List Bool, w.length < K (N j) → ∀ t : ℝ, |t| = √(w.length+1 : ℝ) →
    TiltPosterior.changeRatio (Pi (N j)) (logLikelihood (d j) (th (N j)) (lam (N j))) (A (N j)) (movedLikelihood (d j) (th (N j)) (lam (N j)) (haarVector l₀ M w) (projection (K (N j)) M (haarVector l₀ M w) (haar w)) t) ≤ ENNReal.ofReal (Real.exp (R*(1+t^2)))
  error : Tendsto (fun j => shiftError (K (N j)) (haarGap θ₀ l₀ (K (N j)) M (d j) (haarVector l₀ M))) atTop (𝓝 0)

/-- The scaled and centered cumulative baseline hazard, as a bounded function. -/
def process {n : ℕ} (K : ℕ) (θ₀ : V) (l₀ : ℝ → ℝ) (M : Moments V) (d : Fin n → ℝ × Bool × V) (l : ℝ → ℝ) : LInf I := toLInf (CoxCenter.path K θ₀ l₀ M d l)

section fixed
variable {n J : ℕ} {θ₀ : V} {M : Moments V} {e : Fin n → ℝ × Bool × V} {l l₀ : ℝ → ℝ}

/-- The path is a tent path. -/
theorem path_eq_tentPath (hn : 0 < n) (hs : IsStep J l) (hl : Integrable l unit)
    (hl₀ : Integrable l₀ unit) : CoxCenter.path J θ₀ l₀ M e l =
      tentPath (CoxCenter.coefficientAt θ₀ l₀ M e base l)
        (cut J fun w => CoxCenter.coefficientAt θ₀ l₀ M e (haar w) l) J := by
  funext x
  rw [CoxCenter.path_eq hn hs hl hl₀,tentPath]
  refine congrArg (_+·) (Finset.sum_congr rfl fun k hk => ?_)
  unfold tentLevel
  refine Finset.sum_congr rfl fun w hw => ?_
  have : w.length < J := (mem_binaryLevel_iff_length_eq.mp hw).trans_lt (Finset.mem_range.mp hk)
  rw [cut,ite_eq_left this]

theorem process_apply (hn : 0 < n) (hs : IsStep J l) (hl : Integrable l unit) (hl₀ : Integrable l₀ unit) (x : I) : process J θ₀ l₀ M e l x = CoxCenter.path J θ₀ l₀ M e l x := by
  refine toLInf_apply (f := CoxCenter.path J θ₀ l₀ M e l) ?_ x
  rw [path_eq_tentPath hn hs hl hl₀]
  exact (isCompact_range (continuous_tentPath _ _ _).norm).bddAbove

/-- The coefficients are the coefficients with the projected direction plus the scores of the projection errors. -/
theorem coefficientAt_eq_projectedValue (θ : V) (l : ℝ → ℝ) :
    (fun w => CoxCenter.coefficientAt θ₀ l₀ M e (haar w) l) =
      fun w => projectedValue θ₀ l₀ M J e (haar w) (haarVector l₀ M w) θ l+haarGap θ₀ l₀ J M e
        (haarVector l₀ M) w := by
  funext w
  have e₁ :=
      scaled_eq_projectedValue (θ₀ := θ₀) (l₀ := l₀) (J := J) (M := M) (d := e)
        (a := haarVector l₀ M) w θ l
  have e₂ : scaled θ₀ l₀ M e 0 (haar w) (haarVector l₀ M w) θ l =
      CoxCenter.coefficientAt θ₀ l₀ M e (haar w) l :=
        CoxCenter.scaled_eq_coefficientAt (b := haar w) θ
  exact e₂.symm.trans e₁
end fixed

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {Θ : ℕ → Type*} [∀ n, MeasurableSpace (Θ n)] {Pi : ∀ n, Measure (Θ n)} {th : ∀ n, Θ n → V} {lam : ∀ n, Θ n → ℝ → ℝ} {A : ∀ n, Set (Θ n)} {K : ℕ → ℕ} {θ₀ : V} {l₀ : ℝ → ℝ} {M : Moments V} {C m L c κ F S : ℝ} {ε ζ : ℕ → ℝ} {δ R : ℝ} {N : ℕ → ℕ} {d : ∀ j, Fin (N j) → ℝ × Bool × V}

section
variable (h : Scheme Pi th lam A K θ₀ l₀ M C m L c κ ε) (hf : Fine lam A K l₀ F S ε ζ) (hd : Typical Pi th lam A θ₀ M c δ N d) (hs : Shifted Pi th lam A K θ₀ l₀ M R N d)
include h hd

omit [FiniteDimensional ℝ V] in
/-- The reciprocal of the posterior mass of the set A is at most two. -/
theorem inv_mass_le : ∀ᶠ j in atTop, (TiltPosterior.posterior (Pi (N j)) (logLikelihood (d j) (th (N j)) (lam (N j))) (A (N j)))⁻¹ ≤ 2 := by
  filter_upwards [hd.close_mass.eventually (ge_mem_nhds (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top : (0 : ℝ≥0∞) < 2⁻¹))] with j hj
  have hp := isProbabilityMeasure_posterior h hd j
  have hA := h.measurable_close (N j)
  rw [ENNReal.inv_le_iff_inv_le,← compl_compl (A (N j)),prob_compl_eq_one_sub hA.compl]
  refine le_trans (le_of_eq ?_) (tsub_le_tsub_left hj 1)
  exact ENNReal.one_sub_inv_two.symm

include hf hs

/-- The conditions for a fixed sample size hold in the limit. -/
theorem eventually_near : ∀ᶠ j in atTop, Near (K (N j)) (Pi (N j)) (A (N j)) (d j) (th (N j)) (lam (N j)) θ₀ l₀ M (haarVector l₀ M) C m L F (F*C*m⁻¹/κ) c δ (ε (N j)) S (R+1) := by
  filter_upwards [inv_mass_le h hd,hs.shift,hd.size.eventually hf.scale,hd.size.eventually (hf.uniform_rate.eventually (ge_mem_nhds one_pos)),hd.size.eventually (h.rate.eventually (ge_mem_nhds one_pos))] with j h₁ h₂ h₃ h₄ h₅
  have hA := h.measurable_close (N j)
  have h₀ := mass_ne_zero (h.prior_ne_zero (N j)) (measurable_logLikelihood (h.measurable_vector _) (h.measurable _) (d j))
  exact
    { size_pos := hd.size_pos j
      smooth := h.smooth
      measurable_true := h.measurable_true
      integrable_true := h.integrable_true
      nonneg_true := h.nonneg_true
      bound := hf.bound
      vector :=
        fun w => norm_leastVector_le_inv_div h.smooth h.integrable_true h.information_pos
          h.information h.nonneg_true hf.bound (haar_isStep w).measurable (abs_haar_le_sqrt w)
            (HazardBounds.integral_haar_abs_le w)
      equation := fun w u => by
        rw [haarVector,
            efficient_eq_inner h.smooth h.integrable_true h.information_pos h.information
              (haar_isStep w).measurable (abs_haar_le_sqrt w),inner_zero_left,zero_sub]
      covariate_nonneg := h.covariate_nonneg
      covariate := hd.covariate j
      error_nonneg := hd.error_nonneg
      risk := hd.risk j
      measurableSet := hA
      measurable_vector := h.measurable_vector _
      measurable := h.measurable _
      integrable := h.integrable _
      pos := h.pos _
      close_vector := h.close_vector _
      close := h.close _
      upper := fun θ hθ x hx => by
        have k₁ := (abs_le.mp ((hf.uniform _ θ hθ x hx).trans h₄)).2
        have k₂ := hf.bound x hx
        linarith
      rate_nonneg := h.rate_nonneg _
      rate_le := h₅
      scale_nonneg := hf.scale_nonneg
      scale := h₃
      shift_nonneg := by linarith [hs.shift_nonneg]
      shift := fun w hw t ht => by
        rw [TiltPosterior.ratio_eq hA h₀ (hd.finite j)]
        refine (mul_le_mul' h₁ (h₂ w hw t ht)).trans ?_
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,← ENNReal.ofReal_mul zero_le_two]
        refine ENNReal.ofReal_le_ofReal ?_
        have k₄ : (2 : ℝ) ≤ Real.exp (1+t^2) := by nlinarith [Real.add_one_le_exp (1+t^2),sq_nonneg t]
        calc 2*Real.exp (R*(1+t^2)) ≤ Real.exp (1+t^2)*Real.exp (R*(1+t^2)) := mul_le_mul_of_nonneg_right k₄ (Real.exp_nonneg _)
          _ = _ := by rw [← Real.exp_add]; congr 1; ring }

omit [FiniteDimensional ℝ V] [BorelSpace V] h hs in
/-- The linear rate is small, also after multiplication with the number of the levels. -/
theorem tendsto_linearRate_mul (H : ℝ) :
    Tendsto (fun j => linearRate θ₀ C m L F H c δ (N j) (K (N j)) (ε (N j))*K (N j)) atTop
      (𝓝 0) := by
  have t₁ := (hf.cutoff_level.comp hd.size).mul_const (((1+C*H)*(L/m^2)+L*H*m⁻¹)*C*(1+F))
  have t₂ := (hf.rate_level.comp hd.size).mul_const (δ*directionConstant C m H c*(1+F))
  have t₃ := (hf.square_level.comp hd.size).mul_const (CoxFunctional.linkBound θ₀ c*directionConstant C m H c*(c+c^2*F))
  have t := (t₁.add t₂).add t₃
  simp only [zero_mul,add_zero] at t
  refine t.congr fun j => ?_
  simp only [Function.comp_apply]
  rw [linearRate]
  ring

omit [FiniteDimensional ℝ V] hf hd hs in
theorem measurable_coefficients (j : ℕ) (w : List Bool) : Measurable fun θ => cut (K (N j)) (fun w => CoxCenter.coefficientAt θ₀ l₀ M (d j) (haar w) (lam (N j) θ)) w := by
  unfold cut
  split_ifs
  · exact measurable_scaled (th := fun _ : Θ (N j) => θ₀) measurable_const (h.measurable _) h.measurable_true (haar_isStep w).measurable θ₀ M (d j) 0 (leastVector l₀ M 0 (haar w))
  · exact measurable_const

/-- The means of the first levels are bounded. -/
theorem exists_eventually_level_le (k : ℕ) : ∃ M₁ : ℝ, ∀ᶠ j in atTop, ∫⁻ θ,
    ENNReal.ofReal
      (levelMax
        (cut (K (N j)) fun w => CoxCenter.coefficientAt θ₀ l₀ M (d j) (haar w) (lam (N j) θ)) k)
          ∂TiltPosterior.restricted (Pi (N j)) (logLikelihood (d j) (th (N j)) (lam (N j)))
            (A (N j)) ≤ ENNReal.ofReal M₁ := by
  refine ⟨(quadraticConstant θ₀ C m F (F*C*m⁻¹/κ) c S+2*(R+1)+2)*√(k+1 : ℝ)+1*(√2)^k+2*(√2)^k*1,?_⟩
  filter_upwards
      [eventually_near h hf hd hs,(hf.depth.comp hd.size).eventually_gt_atTop k,
        (tendsto_linearRate_mul hf hd (θ₀ := θ₀) (C := C) (m := m) (L := L) (F*C*m⁻¹/κ)).eventually
          (ge_mem_nhds one_pos),hs.error.eventually (ge_mem_nhds one_pos)] with j h₁ h₂ h₃ h₄
  have k₁ :=
      lintegral_ofReal_levelMax_le h₁.moderate
        (e := haarGap θ₀ l₀ (K (N j)) M (d j) (haarVector l₀ M)) h₂
  have e (θ : Θ (N j)) :=
      coefficientAt_eq_projectedValue (θ₀ := θ₀) (l₀ := l₀) (J := K (N j)) (M := M) (e := d j)
        (th (N j) θ) (lam (N j) θ)
  simp only [e]
  refine k₁.trans (ENNReal.ofReal_le_ofReal ?_)
  have h₅ : linearRate θ₀ C m L F (F*C*m⁻¹/κ) c δ (N j) (K (N j)) (ε (N j)) ≤ 1 := by
    refine le_trans (le_mul_of_one_le_right h₁.moderate.rate_nonneg ?_) h₃
    have : 1 ≤ K (N j) := (Nat.zero_le k).trans_lt h₂
    exact_mod_cast this
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right h₅ (by positivity))) (mul_le_mul_of_nonneg_left h₄ (by positivity))

/-- The means of the bounds for the high levels are small. -/
theorem exists_eventually_tail_le {η : ℝ} (hη : 0 < η) : ∃ J, ∀ᶠ j in atTop, ∫⁻ θ,
    ENNReal.ofReal
      (tailBound
        (cut (K (N j)) fun w => CoxCenter.coefficientAt θ₀ l₀ M (d j) (haar w) (lam (N j) θ)) J
          (K (N j))) ∂TiltPosterior.restricted (Pi (N j))
            (logLikelihood (d j) (th (N j)) (lam (N j))) (A (N j)) ≤ ENNReal.ofReal η := by
  have hη₃ : 0 < η/3 := by positivity
  obtain ⟨J,hJ⟩ := exists_summable_le (quadraticConstant θ₀ C m F (F*C*m⁻¹/κ) c S+2*(R+1)+2) hη₃
  refine ⟨J,?_⟩
  filter_upwards
      [eventually_near h hf hd hs,
        (tendsto_linearRate_mul hf hd (θ₀ := θ₀) (C := C) (m := m) (L := L) (F*C*m⁻¹/κ)).eventually
          (ge_mem_nhds hη₃),hs.error.eventually (ge_mem_nhds hη₃)] with j h₁ h₂ h₃
  have k₁ :=
      lintegral_ofReal_tailBound_le h₁.moderate
        (e := haarGap θ₀ l₀ (K (N j)) M (d j) (haarVector l₀ M)) J
  have e (θ : Θ (N j)) :=
      coefficientAt_eq_projectedValue (θ₀ := θ₀) (l₀ := l₀) (J := K (N j)) (M := M) (e := d j)
        (th (N j) θ) (lam (N j) θ)
  simp only [e]
  refine k₁.trans (ENNReal.ofReal_le_ofReal ?_)
  refine (add_le_add (add_le_add (hJ (K (N j))) h₂) h₃).trans (le_of_eq ?_)
  ring

/-- Equicontinuity under the restricted posterior laws. -/
theorem asymptoticallyEquicontinuous_restricted {G' : ℚ → ∀ j, Θ (N j) → ℝ} {v : ℝ}
    (E : TiltPosterior.Expansion (fun j => Pi (N j))
      (fun j => logLikelihood (d j) (th (N j)) (lam (N j))) (fun j => A (N j))
        (fun j θ => CoxCenter.coefficientAt θ₀ l₀ M (d j) base (lam (N j) θ)) G' v) :
    AsymptoticallyEquicontinuous (fun j => TiltPosterior.restricted (Pi (N j)) (logLikelihood (d j) (th (N j)) (lam (N j))) (A (N j))) (fun j θ => process (K (N j)) θ₀ l₀ M (d j) (lam (N j) θ)) atTop := by
  have hX (j : ℕ) (θ : Θ (N j)) (x : I) : process (K (N j)) θ₀ l₀ M (d j) (lam (N j) θ) x = tentPath (CoxCenter.coefficientAt θ₀ l₀ M (d j) base (lam (N j) θ)) (cut (K (N j)) fun w => CoxCenter.coefficientAt θ₀ l₀ M (d j) (haar w) (lam (N j) θ)) (K (N j)) x := by
    rw [process_apply (hd.size_pos j) (hf.step _ θ) (h.integrable _ θ) h.integrable_true,
        path_eq_tentPath (hd.size_pos j) (hf.step _ θ) (h.integrable _ θ) h.integrable_true]
  have hz (j k : ℕ) := measurable_levelMax (measurable_coefficients (N := N) (d := d) (θ₀ := θ₀) (M := M) h j) k
  exact asymptoticallyEquicontinuous_equicontinuous (K := fun j => K (N j)) hX E.measurable hz
      (exists_eventually_mean_le E) (exists_eventually_level_le h hf hd hs) fun η hη =>
        exists_eventually_tail_le h hf hd hs hη

/-- Equicontinuity under the posterior laws. -/
theorem asymptoticallyEquicontinuous_posterior {G' : ℚ → ∀ j, Θ (N j) → ℝ} {v : ℝ}
    (E : TiltPosterior.Expansion (fun j => Pi (N j))
      (fun j => logLikelihood (d j) (th (N j)) (lam (N j))) (fun j => A (N j))
        (fun j θ => CoxCenter.coefficientAt θ₀ l₀ M (d j) base (lam (N j) θ)) G' v) :
    AsymptoticallyEquicontinuous (fun j => TiltPosterior.posterior (Pi (N j)) (logLikelihood (d j) (th (N j)) (lam (N j)))) (fun j θ => process (K (N j)) θ₀ l₀ M (d j) (lam (N j) θ)) atTop := by
  refine asymptoticallyEquicontinuous_transfer hd.close_mass (fun j U => ?_)
      (asymptoticallyEquicontinuous_restricted h hf hd hs E)
  let ν := TiltPosterior.restricted (Pi (N j)) (logLikelihood (d j) (th (N j)) (lam (N j))) (A (N j))
  refine (measure_mono (subset_toMeasurable ν U)).trans ((TiltPosterior.posterior_le (h.measurable_close _) (measurableSet_toMeasurable ν U)).trans ?_)
  change ν (toMeasurable ν U)+_ ≤ ν U+_
  rw [measure_toMeasurable]
end

end NonparametricBayes.CoxTightness
