/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.Survival.PathModulus
import NonparametricBayes.Survival.HazardLimit
import NonparametricBayes.Survival.HazardScheme

/-! # The Donsker theorem for the cumulative hazard, for data sequences
Theorem 3 of Castillo and van der Pas, arXiv:2005.02889v3, p. 10 of the PDF, for sequences of data that satisfy the conditions in the limit. The posterior law of the scaled cumulative hazard with the centering (13) of the paper converges weakly in the space of bounded functions on the unit interval to a Brownian motion with a time change.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter unitInterval
open EmpiricalProcess.CubeRoot (toLInf toLInf_apply)
open scoped ENNReal Topology
noncomputable section
namespace NonparametricBayes.HazardSequence
open DyadicMean HaarDensity HaarBias HazardExpansion HazardCoefficient HazardPath HazardFunctional PosteriorMass HazardBounds HazardMarginal HazardLevels HazardScheme DyadicTime TentTail PathLimit PathModulus

/-- The time change of the limit. -/
def clock (l₀ m : ℝ → ℝ) (t : ℝ) : ℝ := ∫ x in Ioc 0 t, l₀ x/m x

/-- The scaled and centered cumulative hazard, as a bounded function. -/
def process {n : ℕ} (K : ℕ) (l₀ m : ℝ → ℝ) (d : Fin n → ℝ × Bool) (l : ℝ → ℝ) : LInf I := toLInf (path K l₀ m d l)

/-- Laws whose masses differ by a sequence that tends to zero have the same equicontinuity. -/
theorem asymptoticallyEquicontinuous_transfer {T : Type*} [PseudoMetricSpace T] {Ω : ℕ → Type*}
    [∀ j, MeasurableSpace (Ω j)] {μ μ' : ∀ j, Measure (Ω j)} {X : ∀ j, Ω j → LInf T} {r : ℕ → ℝ≥0∞}
      (hr : Tendsto r atTop (𝓝 0)) (h : ∀ j (E : Set (Ω j)), μ' j E ≤ μ j E+r j)
    (he : AsymptoticallyEquicontinuous μ X atTop) : AsymptoticallyEquicontinuous μ' X atTop := by
  intro ε η hε hη
  obtain ⟨δ,hδ,hl⟩ := he ε (η/4) hε (by positivity)
  refine ⟨δ,hδ,(limsup_le_of_le (a := ENNReal.ofReal (η/2)) (by isBoundedDefault) ?_).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hη).mpr (by linarith))⟩
  filter_upwards [eventually_lt_of_limsup_lt hl,hr.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < η/4)))] with j h₁ h₂
  refine (h j _).trans ((add_le_add h₁.le h₂.le).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- The weak limit of continuous paths has continuous paths. -/
theorem exists_paths {T : Type*} [PseudoMetricSpace T] {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
    {μ : ∀ j, Measure (Ω j)} [∀ j, IsProbabilityMeasure (μ j)] {X : ∀ j, Ω j → LInf T}
      {L : Measure (LInf T)} [IsProbabilityMeasure L] (h : WeakConv μ X atTop L)
    (hX : ∀ j ω, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |X j ω s-X j ω t| ≤ ε) : ∀ᵐ z ∂L, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s-z t| ≤ ε := by
  let F : Set (LInf T) := {z | ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s-z t| ≤ ε}
  have hF : IsClosed F := by
    refine isClosed_of_closure_subset fun z hz ε hε => ?_
    obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp hz (ε/3) (by positivity)
    obtain ⟨δ,hδ,hm⟩ := hy (ε/3) (by positivity)
    refine ⟨δ,hδ,fun s t hst => ?_⟩
    have b (t : T) : |z t-y t| ≤ ε/3 := by
      have h₁ := lp.norm_apply_le_norm ENNReal.top_ne_zero (z-y) t
      rw [← dist_eq_norm] at h₁
      exact h₁.trans hd.le
    have h₂ := abs_le.mp (b s)
    have h₃ := abs_le.mp (b t)
    have h₄ := abs_le.mp (hm s t hst)
    exact abs_le.mpr ⟨by linarith [h₂.1,h₃.2,h₄.1],by linarith [h₂.2,h₃.1,h₄.2]⟩
  have h₁ := h.limsup_measure_le_of_isClosed hF
  have e : ∀ j, μ j {ω | X j ω ∈ F} = 1 := fun j => by
    have : {ω | X j ω ∈ F} = univ := eq_univ_of_forall fun ω => hX j ω
    rw [this,measure_univ]
  simp only [e,limsup_const] at h₁
  have h₂ : L F = 1 := le_antisymm prob_le_one h₁
  exact (prob_compl_eq_zero_iff hF.measurableSet).mpr h₂

variable {Θ : ℕ → Type*} [∀ n, MeasurableSpace (Θ n)] {Pi : ∀ n, Measure (Θ n)} {lam : ∀ n, Θ n → ℝ → ℝ} {A B : ∀ n, Set (Θ n)} {K : ℕ → ℕ} {l₀ m : ℝ → ℝ} {c C M S : ℝ} {ε ζ : ℕ → ℝ} {δ R : ℝ} {N : ℕ → ℕ} {d : ∀ j, Fin (N j) → ℝ × Bool}

section fixed
variable {n J : ℕ} {e : Fin n → ℝ × Bool} {l : ℝ → ℝ}

/-- The path is a tent path. -/
theorem path_eq_tentPath (hn : 0 < n) (hs : IsStep J l) (hl : Integrable l unit)
    (hl₀ : Integrable l₀ unit) (x : I) : path J l₀ m e l x =
      tentPath (value l₀ m e base l) (levels J l₀ m e l) J x := by
  rw [path_eq hn hs hl hl₀,tentPath]
  refine congrArg (_+·) (Finset.sum_congr rfl fun k hk => ?_)
  unfold tentLevel
  refine Finset.sum_congr rfl fun w hw => ?_
  have : w.length < J := (mem_binaryLevel_iff_length_eq.mp hw).trans_lt (Finset.mem_range.mp hk)
  rw [levels,ite_eq_left this]
  rfl

theorem continuous_tentPath (a : ℝ) (z : List Bool → ℝ) (J : ℕ) : Continuous (tentPath a z J) := by
  unfold tentPath
  have h : Continuous fun x : I => ∑ k ∈ Finset.range J, tentLevel z k x :=
    continuous_finsetSum _ fun k _ => continuous_tentLevel z k
  exact (continuous_const.mul continuous_subtypeVal).add h

theorem process_apply (hn : 0 < n) (hs : IsStep J l) (hl : Integrable l unit) (hl₀ : Integrable l₀ unit) (x : I) : process J l₀ m e l x = tentPath (value l₀ m e base l) (levels J l₀ m e l) J x := by
  have h₁ : path J l₀ m e l = tentPath (value l₀ m e base l) (levels J l₀ m e l) J :=
      funext fun x => path_eq_tentPath hn hs hl hl₀ x
  rw [process,h₁]
  exact toLInf_apply (isCompact_range (continuous_tentPath _ _ _).norm).bddAbove x
end fixed

theorem exists_summable_le (Q : ℝ) {η : ℝ} (hη : 0 < η) : ∃ J : ℕ, ∀ K, Q*∑ k ∈ Finset.Ico J K,
    √(k+1 : ℝ)/(√2)^k ≤ η := by
  have h₁ := (tendsto_sum_nat_add fun k : ℕ => √(k+1 : ℝ)/(√2)^k).const_mul |Q|
  rw [mul_zero] at h₁
  obtain ⟨J,hJ⟩ := (h₁.eventually (ge_mem_nhds hη)).exists
  refine ⟨J,fun K => ?_⟩
  have p (k : ℕ) : 0 ≤ √(k+1 : ℝ)/(√2)^k := by positivity
  have h₂ : ∑ k ∈ Finset.Ico J K, √(k+1 : ℝ)/(√2)^k ≤ ∑' i : ℕ, √(((i+J : ℕ) : ℝ)+1)/(√2)^(i+J) := by
    rw [Finset.sum_Ico_eq_sum_range]
    have h₃ := ((summable_nat_add_iff J).mpr summable_level).sum_le_tsum (Finset.range (K-J)) fun k _ => p (k+J)
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) h₃
    rw [add_comm J k]
  refine (mul_le_mul_of_nonneg_right (le_abs_self Q) (Finset.sum_nonneg fun k _ => p k)).trans ((mul_le_mul_of_nonneg_left h₂ (abs_nonneg Q)).trans hJ)

section
variable (h : Scheme Pi lam A B K l₀ m c C M S ε ζ) (hd : Typical Pi lam A B K l₀ m δ R N d)
include h hd

/-- Equicontinuity under the restricted posterior laws. -/
theorem asymptoticallyEquicontinuous_localLaw :
    AsymptoticallyEquicontinuous
      (fun j => localLaw (Pi (N j)) (A (N j) ∩ B (N j)) unit (d j) (lam (N j)))
        (fun j θ => process (K (N j)) l₀ m (d j) (lam (N j) θ)) atTop := by
  have hbase : Measurable base := measurable_one.indicator measurableSet_Ioc
  have hlev (j : ℕ) (w : List Bool) : Measurable fun θ => levels (K (N j)) l₀ m (d j) (lam (N j) θ) w := by
    unfold levels
    split_ifs
    · exact measurable_coefficient (h.measurable _) h.measurable_true (haar_isStep w).measurable (d j) _
    · exact measurable_const
  -- the constants are bounded
  let Q : ℝ := boundConstant c M 1 δ S (R+1)+2
  have hc := h.regular.lower_pos
  have hconst : ∀ᶠ j in atTop, boundConstant c M (ζ (N j)) δ S (R+1)+2 ≤ Q := by
    filter_upwards [(h.uniform_rate.comp hd.size).eventually (ge_mem_nhds one_pos)] with j hj
    have hδ : 0 ≤ δ := (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)).trans (hd.risk 0 0)
    have hj' : ζ (N j) ≤ 1 := hj
    change boundConstant c M (ζ (N j)) δ S (R+1)+2 ≤ boundConstant c M 1 δ S (R+1)+2
    unfold boundConstant
    gcongr
  have hQ : 0 ≤ Q := by
    obtain ⟨j,hj,hj'⟩ := (hconst.and (eventually_near h hd)).exists
    linarith [hj'.constant_nonneg]
  have hbias := tendsto_biasRate_mul h hd
  have hK := h.depth.comp hd.size
  refine asymptoticallyEquicontinuous_equicontinuous
      (c := fun j θ => value l₀ m (d j) base (lam (N j) θ))
        (z := fun j θ => levels (K (N j)) l₀ m (d j) (lam (N j) θ)) (K := fun j => K (N j))
          (fun j θ x => process_apply (hd.size_pos j) (h.step _ θ) (h.integrable _ θ)
            h.integrable_true x)
    (fun j => measurable_coefficient (h.measurable _) h.measurable_true hbase (d j) _)
      (fun j k => measurable_levelMax (X := fun w θ => levels (K (N j)) l₀ m (d j) (lam (N j) θ) w)
        (hlev j) k) (exists_eventually_lintegral_localLaw_le h hd) (fun k => ?_) fun η hη => ?_
  · refine ⟨Q*√(k+1 : ℝ)+1*(√2)^k+2*(√2)^k*1,?_⟩
    filter_upwards [eventually_near h hd,hK.eventually_gt_atTop k,hconst,hbias.eventually (ge_mem_nhds one_pos),hd.error.eventually (ge_mem_nhds one_pos)] with j h₁ h₂ h₃ h₄ h₅
    refine (h₁.level_mean_le h₂).trans (ENNReal.ofReal_le_ofReal ?_)
    have h₆ : biasRate (N j) (K (N j)) c C (ε (N j)) ≤ 1 := by
      refine le_trans (le_mul_of_one_le_right h₁.rate_bound_nonneg ?_) h₄
      have : 1 ≤ K (N j) := (Nat.zero_le k).trans_lt h₂
      exact_mod_cast this
    have h₇ := mul_le_mul_of_nonneg_right h₃ (Real.sqrt_nonneg (k+1 : ℝ))
    have h₈ := mul_le_mul_of_nonneg_right h₆ (by positivity : (0 : ℝ) ≤ (√2)^k)
    have h₉ := mul_le_mul_of_nonneg_left h₅ (by positivity : (0 : ℝ) ≤ 2*(√2)^k)
    linarith
  · obtain ⟨J,hJ⟩ := exists_summable_le Q (by positivity : 0 < η/3)
    refine ⟨J,?_⟩
    filter_upwards [eventually_near h hd,hconst,hbias.eventually (ge_mem_nhds (by positivity : 0 < η/3)),hd.error.eventually (ge_mem_nhds (by positivity : 0 < η/3))] with j h₁ h₃ h₄ h₅
    refine (h₁.levels_tail_mean_le J).trans (ENNReal.ofReal_le_ofReal ?_)
    have h₆ : 0 ≤ ∑ k ∈ Finset.Ico J (K (N j)), √(k+1 : ℝ)/(√2)^k := Finset.sum_nonneg fun k _ => by positivity
    have h₇ := (mul_le_mul_of_nonneg_right h₃ h₆).trans (hJ (K (N j)))
    linarith

/-- Equicontinuity under the posterior laws. -/
theorem asymptoticallyEquicontinuous_posterior :
    AsymptoticallyEquicontinuous (fun j => posterior (Pi (N j)) unit (d j) (lam (N j)))
      (fun j θ => process (K (N j)) l₀ m (d j) (lam (N j) θ)) atTop := by
  refine asymptoticallyEquicontinuous_transfer (tendsto_both_mass hd) (fun j E => ?_)
      (asymptoticallyEquicontinuous_localLaw h hd)
  let ν := localLaw (Pi (N j)) (A (N j) ∩ B (N j)) unit (d j) (lam (N j))
  refine (measure_mono (subset_toMeasurable ν E)).trans ((posterior_le ((h.measurable_close _).inter (h.measurable_uniform _)) (measurableSet_toMeasurable ν E)).trans ?_)
  change ν (toMeasurable ν E)+_ ≤ ν E+_
  rw [measure_toMeasurable]

end

theorem integrableOn_Ioc_zero (h : Regular m c C) (hl₀ : Integrable l₀ unit) :
    IntegrableOn (fun x => l₀ x/m x) (Ioc 0 1) := by
  have h₁ : Integrable (fun x => l₀ x*(base x/m x)) unit := by
    have hb : Measurable base := measurable_one.indicator measurableSet_Ioc
    refine integrable_mul (B := 1*c⁻¹) hl₀ (hb.div h.measurable)
        (quotient_le h (fun x hx => indicator_of_notMem hx _) fun x => ?_)
    have := abs_before_le_one 1 x
    exact this
  refine Integrable.congr h₁ ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun x hx => ?_))
  change l₀ x*((Ioc (0 : ℝ) 1).indicator 1 x/m x) = _
  rw [indicator_of_mem (s := Ioc (0 : ℝ) 1) hx,Pi.one_apply]
  ring

theorem continuousOn_clock (h : Regular m c C) (hl₀ : Integrable l₀ unit) :
    ContinuousOn (clock l₀ m) (Icc 0 1) :=
  intervalIntegral.continuousOn_primitive
      ((integrableOn_Icc_iff_integrableOn_Ioc).mpr (integrableOn_Ioc_zero h hl₀))

/-- The variance of a combination. -/
theorem variance_eq_form (h : Regular m c C) (hl₀ : Integrable l₀ unit) {k : ℕ} (p : Fin k → ℕ × ℕ)
    (v : Fin k → ℝ) :
    variance l₀ m (combine p v) = form (fun s t : I => clock l₀ m (min (s : ℝ) t)) (fun i => time (p i)) v := by
  have hi := integrableOn_Ioc_zero h hl₀
  have e₁ (s : I) (x : ℝ) : l₀ x/m x*before s x = (Ioc (0 : ℝ) s).indicator (fun x => l₀ x/m x) x := by
    unfold before
    by_cases hx : x ∈ Ioc (0 : ℝ) s
    · rw [indicator_of_mem (s := Ioc (0 : ℝ) s) hx,indicator_of_mem (s := Ioc (0 : ℝ) s) hx,Pi.one_apply,mul_one]
    · rw [indicator_of_notMem (s := Ioc (0 : ℝ) s) hx,indicator_of_notMem (s := Ioc (0 : ℝ) s) hx,mul_zero]
  have e₂ (s : I) : ∫ x, l₀ x/m x*before s x ∂unit = clock l₀ m s := by
    simp only [e₁]
    rw [unit,setIntegral_indicator measurableSet_Ioc,inter_eq_self_of_subset_right (Ioc_subset_Ioc_right s.2.2),clock]
  have i₂ (s : I) : Integrable (fun x => l₀ x/m x*before s x) unit := by
    simp only [e₁]
    exact Integrable.indicator hi measurableSet_Ioc
  have e₃ (x : ℝ) : l₀ x*(combine p v x^2/m x) = ∑ i, ∑ j, v i*v j*(l₀ x/m x*before (min (time (p i)) (time (p j))) x) := by
    rw [combine_sq,Finset.sum_div,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [HazardMarginal.variance]
  simp only [e₃]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (i₂ _).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (i₂ _).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul,e₂]
  congr 2

section
variable (h : Scheme Pi lam A B K l₀ m c C M S ε ζ) (hd : Typical Pi lam A B K l₀ m δ R N d)
include h hd

/-- The characteristic functions at dyadic times, with rational coefficients. -/
theorem tendsto_pathChar {k : ℕ} (p : Fin k → ℕ × ℕ) (q : Fin k → ℚ) :
    Tendsto (pathChar (fun j => posterior (Pi (N j)) unit (d j) (lam (N j))) (fun j θ => process (K (N j)) l₀ m (d j) (lam (N j) θ)) (fun i => time (p i)) fun i => q i) atTop (𝓝 ((Real.exp (-(form (fun s t : I => clock l₀ m (min (s : ℝ) t)) (fun i => time (p i)) (fun i => q i)/2)) : ℝ) : ℂ)) := by
  let i : Index := ⟨k,p,q⟩
  let ψ : ℝ → ℝ := combine p fun a => q a
  obtain ⟨-,g⟩ := combination_limit h hd i
  change Tendsto (fun j => ∫ θ, Complex.exp ((coefficient unit (d j) l₀ ψ (direction (K (N j)) m ψ) (lam (N j) θ) : ℂ)*Complex.I) ∂localLaw (Pi (N j)) (A (N j)) unit (d j) (lam (N j))) atTop (𝓝 ((Real.exp (-(variance l₀ m ψ/2)) : ℝ) : ℂ)) at g
  rw [show variance l₀ m ψ = _ from variance_eq_form h.regular h.integrable_true p _] at g
  let Y (j : ℕ) (θ : Θ (N j)) : ℝ := coefficient unit (d j) l₀ ψ (direction (K (N j)) m ψ) (lam (N j) θ)
  let r (j : ℕ) : ℝ := scoreAt unit l₀ (d j) (CenteringError.gap (K (N j)) m ψ)
  have hr : Tendsto r atTop (𝓝 0) := hd.gap i
  have mψ : Measurable ψ := (combine_isStep p _).measurable
  have mY (j : ℕ) : Measurable (Y j) := measurable_coefficient (h.measurable _) h.measurable_true mψ (d j) _
  have hf (j : ℕ) (θ : Θ (N j)) : ‖Complex.exp ((Y j θ : ℂ)*Complex.I)‖ ≤ 1 := (Complex.norm_exp_ofReal_mul_I _).le
  have mf (j : ℕ) : Measurable fun θ => Complex.exp ((Y j θ : ℂ)*Complex.I) := by
    have := mY j
    fun_prop
  -- from the restricted laws to the posterior laws
  have g₁ : Tendsto (fun j => ∫ θ, Complex.exp ((Y j θ : ℂ)*Complex.I) ∂posterior (Pi (N j)) unit (d j) (lam (N j))) atTop (𝓝 ((Real.exp (-(form (fun s t : I => clock l₀ m (min (s : ℝ) t)) (fun i => time (p i)) (fun i => q i)/2)) : ℝ) : ℂ)) := by
    have s₁ : Tendsto (fun j => 2*(posterior (Pi (N j)) unit (d j) (lam (N j))).real (A (N j))ᶜ) atTop (𝓝 0) := by
      have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hd.close_mass).const_mul 2
      rw [ENNReal.toReal_zero,mul_zero] at this
      exact this
    have s₂ : Tendsto (fun j => ∫ θ, Complex.exp ((Y j θ : ℂ)*Complex.I) ∂posterior (Pi (N j)) unit (d j) (lam (N j))-∫ θ, Complex.exp ((Y j θ : ℂ)*Complex.I) ∂localLaw (Pi (N j)) (A (N j)) unit (d j) (lam (N j))) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ s₁
      filter_upwards [hd.close_mass.eventually (gt_mem_nhds one_pos)] with j hj
      have hp := isProbabilityMeasure_posterior h hd j
      refine integral_local_close_le (h.measurable_close _) (evidence_ne_zero h j) (hd.finite j)
          (fun h₀ => ?_) (mf j).aestronglyMeasurable (hf j)
      rw [prob_compl_eq_one_sub (h.measurable_close _),h₀,tsub_zero] at hj
      exact lt_irrefl _ hj
    have s₃ := s₂.add g
    rw [zero_add] at s₃
    exact s₃.congr fun j => sub_add_cancel _ _
  -- the projection error of the centering
  have g₂ : Tendsto (fun j => Complex.exp ((-r j : ℝ)*Complex.I)) atTop (𝓝 1) := by
    have hc : Continuous fun x : ℝ => Complex.exp ((-x : ℝ)*Complex.I) := by fun_prop
    have hc' : Tendsto (fun x : ℝ => Complex.exp ((-x : ℝ)*Complex.I)) (𝓝 0) (𝓝 1) := by simpa using hc.tendsto 0
    exact hc'.comp hr
  have g₃ := g₂.mul g₁
  rw [one_mul] at g₃
  refine g₃.congr' ?_
  filter_upwards
      [eventually_value_eq_coefficient h hd i,
        (h.depth.comp hd.size).eventually_ge_atTop (∑ a, (p a).1)] with j h₁ h₂
  rw [pathChar,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  have hs (a : Fin k) : IsStep (K (N j)) (before (time (p a))) := (before_isStep (p a)).mono ((Finset.single_le_sum (f := fun a => (p a).1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans h₂)
  have ib (f : ℝ → ℝ) (o : Option (List Bool)) (hi : Integrable f unit) : Integrable (fun x => f x*basis o x) unit := by
    cases o with
    | none => exact hi.congr (base_ae_eq f).symm
    | some w => exact integrable_mul_haar hi w
  have iq (o : Option (List Bool)) : Integrable (fun x => l₀ x*(basis o x/m x)) unit := by
    cases o with
    | none => exact integrable_mul (B := 1*c⁻¹) h.integrable_true
                ((measurable_one.indicator measurableSet_Ioc).div h.regular.measurable)
                  (quotient_le h.regular (fun x hx => indicator_of_notMem hx _)
                    (abs_before_le_one 1))
    | some w => exact integrable_mul h.integrable_true
                  ((haar_isStep w).measurable.div h.regular.measurable)
                    (quotient_le h.regular (fun x hx => haar_zero w hx) (abs_haar_le_sqrt w))
  have e₁ (a : Fin k) : process (K (N j)) l₀ m (d j) (lam (N j) θ) (time (p a)) = value l₀ m (d j) (before (time (p a))) (lam (N j) θ) := by
    rw [process_apply (hd.size_pos j) (h.step _ θ) (h.integrable _ θ) h.integrable_true,
        ← path_eq_tentPath (hd.size_pos j) (h.step _ θ) (h.integrable _ θ) h.integrable_true]
    exact path_eq_value (hd.size_pos j) (h.step _ θ) (h.integrable _ θ) h.integrable_true (hs a) ib
        iq
  have mb (a : Fin k) : Measurable (before (time (p a))) := (before_isStep (p a)).measurable
  have e₂ : ∑ a, (q a : ℝ)*process (K (N j)) l₀ m (d j) (lam (N j) θ) (time (p a)) = Y j θ-r j := by
    simp only [e₁]
    rw [← value_sum Finset.univ (fun a => (q a : ℝ)) (fun a => before (time (p a)))
        (fun a _ => integrable_mul ((h.integrable _ θ).sub h.integrable_true) (mb a)
          (abs_before_le_one _)) fun a _ => integrable_mul h.integrable_true
            ((mb a).div h.regular.measurable)
              (quotient_le h.regular (fun x hx => before_zero _ hx) (abs_before_le_one _))]
    exact h₁ θ
  change Complex.exp ((-r j : ℝ)*Complex.I)*Complex.exp ((Y j θ : ℂ)*Complex.I) = Complex.exp (((∑ a, (q a : ℝ)*process (K (N j)) l₀ m (d j) (lam (N j) θ) (time (p a)) : ℝ) : ℂ)*Complex.I)
  rw [e₂,← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The weak limit of the posterior law of the scaled and centered cumulative hazard. -/
theorem sequence_limit : ∃ L : Measure (LInf I), HazardLimit.IsLimit (clock l₀ m) 0 1 L ∧ WeakConv (fun j => posterior (Pi (N j)) unit (d j) (lam (N j))) (fun j θ => process (K (N j)) l₀ m (d j) (lam (N j) θ)) atTop L := by
  have hp := isProbabilityMeasure_posterior h hd
  have hbase : Measurable base := measurable_one.indicator measurableSet_Ioc
  have hX (j : ℕ) (θ : Θ (N j)) (x : I) := process_apply (m := m) (e := d j) (hd.size_pos j) (h.step _ θ) (h.integrable _ θ) h.integrable_true x
  have hm (j : ℕ) (x : I) : Measurable fun θ => process (K (N j)) l₀ m (d j) (lam (N j) θ) x := by
    simp only [hX]
    unfold tentPath tentLevel
    refine ((measurable_coefficient (h.measurable _) h.measurable_true hbase (d j) _).mul_const _).add (Finset.measurable_fun_sum _ fun k _ => Finset.measurable_fun_sum _ fun w _ => Measurable.mul_const (Measurable.div_const ?_ _) _)
    unfold levels
    split_ifs
    · exact measurable_coefficient (h.measurable _) h.measurable_true (haar_isStep w).measurable (d j) _
    · exact measurable_const
  have he := asymptoticallyEquicontinuous_posterior h hd
  have hz (j : ℕ) (θ : Θ (N j)) : process (K (N j)) l₀ m (d j) (lam (N j) θ) 0 = 0 := by
    rw [hX,← path_eq_tentPath (hd.size_pos j) (h.step _ θ) (h.integrable _ θ) h.integrable_true,
        path]
    simp
  have hV : Continuous (Function.uncurry fun s t : I => clock l₀ m (min (s : ℝ) t)) := by
    have h₁ : Continuous fun p : I × I => min (p.1 : ℝ) p.2 := by fun_prop
    exact (continuousOn_clock h.regular h.integrable_true).comp_continuous h₁ fun p =>
        ⟨le_min p.1.2.1 p.2.2.1,(min_le_left _ _).trans p.1.2.2⟩
  obtain ⟨L,hL,hK,hg,hw⟩ :=
      exists_isProbabilityMeasure (D := range time) (V := fun s t : I => clock l₀ m (min (s : ℝ) t))
        isCompact_univ.totallyBounded hm denseRange_time hV (fun s t => by rw [min_comm]) he fun k s
          hs v => by
    choose p hp' using hs
    obtain rfl : (fun i => time (p i)) = s := funext hp'
    exact tendsto_char_rational hm he hz (fun q => tendsto_pathChar h hd p q) v
  refine ⟨L,⟨hL,hK,hg,exists_paths hw fun j θ η hη => ?_⟩,hw⟩
  have hu := CompactSpace.uniformContinuous_of_continuous (continuous_tentPath (value l₀ m (d j) base (lam (N j) θ)) (levels (K (N j)) l₀ m (d j) (lam (N j) θ)) (K (N j)))
  obtain ⟨δ',hδ,h₁⟩ := Metric.uniformContinuous_iff.mp hu η hη
  refine ⟨δ',hδ,fun s t hst => ?_⟩
  rw [hX,hX]
  exact (h₁ hst).le
end

end NonparametricBayes.HazardSequence
