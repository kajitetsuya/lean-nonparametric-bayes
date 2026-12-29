/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.SpeciesSampling.WeakTools
import NonparametricBayes.Survival.ProcessLimit
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! # Weak limits of paths from a dense set of times
The marginal characteristic functions of random bounded functions converge to those of a centered Gaussian process at a dense set of times, and the random functions are asymptotically equicontinuous. Then they converge weakly to a tight Gaussian law with the continuous covariance function V. This is used for Theorem 3 of Castillo and van der Pas, arXiv:2005.02889v3, where the marginals at dyadic times come from Laplace transforms.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter
open scoped ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace NonparametricBayes.PathLimit

variable {T : Type*} {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)] {μ : ∀ j, Measure (Ω j)} [∀ j, IsProbabilityMeasure (μ j)] {X : ∀ j, Ω j → LInf T}

/-- The quadratic form of a covariance function. -/
def form (V : T → T → ℝ) {k : ℕ} (s : Fin k → T) (v : Fin k → ℝ) : ℝ := ∑ i, ∑ j, v i*v j*V (s i) (s j)

/-- The characteristic function of a linear combination of values. -/
def pathChar (μ : ∀ j, Measure (Ω j)) (X : ∀ j, Ω j → LInf T) {k : ℕ} (s : Fin k → T) (v : Fin k → ℝ) (j : ℕ) : ℂ := ∫ ω, Complex.exp (((∑ i, v i*X j ω (s i) : ℝ) : ℂ)*Complex.I) ∂μ j

theorem norm_exp_sub_le (x y : ℝ) :
    ‖Complex.exp ((x : ℂ)*Complex.I)-Complex.exp ((y : ℂ)*Complex.I)‖ ≤ |x-y| := by
  have e : Complex.exp ((x : ℂ)*Complex.I)-Complex.exp ((y : ℂ)*Complex.I) = Complex.exp ((y : ℂ)*Complex.I)*(Complex.exp (Complex.I*((x-y : ℝ) : ℂ))-1) := by
    rw [mul_sub,mul_one,← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [e,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- Two random variables that are close with high probability have close characteristic functions. -/
theorem char_close_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) {ε η : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η)
      (h : μ {ω | ε < |f ω-g ω|} ≤ ENNReal.ofReal η) :
    ‖∫ ω, Complex.exp ((f ω : ℂ)*Complex.I) ∂μ-∫ ω, Complex.exp ((g ω : ℂ)*Complex.I) ∂μ‖ ≤ ε+2*η := by
  have m {f : Ω → ℝ} (hf : Measurable f) : Integrable (fun ω => Complex.exp ((f ω : ℂ)*Complex.I)) μ := Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun ω => (Complex.norm_exp_ofReal_mul_I _).le)
  have hs : MeasurableSet {ω | ε < |f ω-g ω|} := measurableSet_lt measurable_const (continuous_abs.measurable.comp (hf.sub hg))
  rw [← integral_sub (m hf) (m hg)]
  have b : ∀ ω, ‖Complex.exp ((f ω : ℂ)*Complex.I)-Complex.exp ((g ω : ℂ)*Complex.I)‖ ≤ ε+{ω | ε < |f ω-g ω|}.indicator (fun _ => (2 : ℝ)) ω := fun ω => by
    by_cases hω : ε < |f ω-g ω|
    · rw [indicator_of_mem (s := {ω | ε < |f ω-g ω|}) hω]
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_exp_ofReal_mul_I,Complex.norm_exp_ofReal_mul_I]
      linarith
    · rw [indicator_of_notMem (s := {ω | ε < |f ω-g ω|}) hω,add_zero]
      exact (norm_exp_sub_le _ _).trans (not_lt.mp hω)
  have i₁ : Integrable (fun ω => {ω | ε < |f ω-g ω|}.indicator (fun _ => (2 : ℝ)) ω) μ := (integrable_const (2 : ℝ)).indicator hs
  refine (norm_integral_le_of_norm_le ((integrable_const ε).add i₁) (ae_of_all _ b)).trans ?_
  have e : ∫ ω, (ε+{ω | ε < |f ω-g ω|}.indicator (fun _ => (2 : ℝ)) ω) ∂μ = ε+μ.real {ω | ε < |f ω-g ω|}*2 := by
    rw [integral_add (integrable_const ε) i₁,integral_indicator hs,setIntegral_const,integral_const,probReal_univ,one_smul,smul_eq_mul]
  have h₁ : μ.real {ω | ε < |f ω-g ω|} ≤ η := ENNReal.toReal_le_of_le_ofReal hη h
  exact e.trans_le (by linarith)

variable [PseudoMetricSpace T] {V : T → T → ℝ} {D : Set T}

theorem continuous_form (hV : Continuous (Function.uncurry V)) {k : ℕ} (v : Fin k → ℝ) : Continuous fun s : Fin k → T => form V s v := by
  unfold form
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => continuous_const.mul ?_
  have hp : Continuous fun s : Fin k → T => (s i,s j) := by fun_prop
  exact hV.comp hp

/-- The convergence of the characteristic functions at a dense set of times extends to all times. -/
theorem tendsto_char_extend (hm : ∀ j t, Measurable fun ω => X j ω t) (hD : Dense D)
    (hV : Continuous (Function.uncurry V)) (he : AsymptoticallyEquicontinuous μ X atTop)
    (hc : ∀ k (s : Fin k → T), (∀ i, s i ∈ D) → ∀ v, Tendsto (pathChar μ X s v) atTop (𝓝 ((Real.exp (-(form V s v/2)) : ℝ) : ℂ))) {k : ℕ} (s : Fin k → T) (v : Fin k → ℝ) :
    Tendsto (pathChar μ X s v) atTop (𝓝 ((Real.exp (-(form V s v/2)) : ℝ) : ℂ)) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  let c : ℝ := ∑ i, |v i|
  have hc₀ : 0 ≤ c := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let e : ℝ := ε/(8*(c+1))
  have he₀ : 0 < e := by positivity
  obtain ⟨δ,hδ,hl⟩ := he e (ε/16) he₀ (by positivity)
  have h₁ : ∀ᶠ j in atTop, μ j {ω | ∃ s t, dist s t < δ ∧ e < |X j ω s-X j ω t|} < ENNReal.ofReal (ε/16) := eventually_lt_of_limsup_lt hl
  -- a tuple of times in the dense set
  have hF : Continuous fun s : Fin k → T => Real.exp (-(form V s v/2)) := Real.continuous_exp.comp ((continuous_form hV v).div_const 2).neg
  have hD' : Dense (univ.pi fun _ : Fin k => D) := dense_pi univ fun _ _ => hD
  have ho : IsOpen {r : Fin k → T | dist r s < δ ∧ dist (Real.exp (-(form V r v/2))) (Real.exp (-(form V s v/2))) < ε/4} := (isOpen_lt (continuous_id.dist continuous_const) continuous_const).inter (isOpen_lt (hF.dist continuous_const) continuous_const)
  obtain ⟨r,⟨hr₁,hr₂⟩,hr⟩ := hD'.inter_open_nonempty _ ho ⟨s,by simpa using hδ,by simpa using (by positivity : 0 < ε/4)⟩
  have h₂ := (Metric.tendsto_atTop'.mp (hc k r (fun i => hr i (mem_univ i)) v)) (ε/4) (by positivity)
  obtain ⟨N₂,h₂⟩ := h₂
  obtain ⟨N₁,h₁⟩ := eventually_atTop.mp h₁
  refine ⟨max N₁ N₂,fun j hj => ?_⟩
  have m (s : Fin k → T) : Measurable fun ω => ∑ i, v i*X j ω (s i) := Finset.measurable_fun_sum _ fun i _ => (hm j (s i)).const_mul (v i)
  have h₃ : μ j {ω | c*e < |∑ i, v i*X j ω (s i)-∑ i, v i*X j ω (r i)|} ≤ ENNReal.ofReal (ε/16) := by
    refine (measure_mono fun ω hω => ?_).trans (h₁ j ((le_max_left _ _).trans hj.le)).le
    by_contra hn
    have h₄ : ∀ i, |X j ω (s i)-X j ω (r i)| ≤ e := fun i => by
      by_contra h₅
      exact hn ⟨s i,r i,((dist_comm _ _).trans_le (dist_le_pi_dist r s i)).trans_lt hr₁,not_le.mp h₅⟩
    have h₆ : |∑ i, v i*X j ω (s i)-∑ i, v i*X j ω (r i)| ≤ c*e := by
      rw [← Finset.sum_sub_distrib,Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [← mul_sub,abs_mul]
      exact mul_le_mul_of_nonneg_left (h₄ i) (abs_nonneg _)
    exact (not_lt.mpr h₆) hω
  have h₇ : ‖pathChar μ X s v j-pathChar μ X r v j‖ ≤ c*e+2*(ε/16) :=
      char_close_le (m s) (m r) (by positivity) (by positivity) h₃
  have h₈ : c*e ≤ ε/8 := by
    change c*(ε/(8*(c+1))) ≤ ε/8
    rw [mul_div_assoc',div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h₉ := h₂ j ((le_max_right _ _).trans_lt hj)
  have h₁₀ : dist ((Real.exp (-(form V r v/2)) : ℝ) : ℂ) ((Real.exp (-(form V s v/2)) : ℝ) : ℂ) < ε/4 := by
    rw [Complex.dist_eq,← Complex.ofReal_sub,Complex.norm_real]
    exact hr₂
  calc dist (pathChar μ X s v j) ((Real.exp (-(form V s v/2)) : ℝ) : ℂ) ≤ dist (pathChar μ X s v j) (pathChar μ X r v j)+dist (pathChar μ X r v j) ((Real.exp (-(form V r v/2)) : ℝ) : ℂ)+dist ((Real.exp (-(form V r v/2)) : ℝ) : ℂ) ((Real.exp (-(form V s v/2)) : ℝ) : ℂ) := dist_triangle4 _ _ _ _
    _ < ε := by
        rw [dist_eq_norm (pathChar μ X s v j)]
        linarith

omit [∀ j, IsProbabilityMeasure (μ j)] in
/-- Paths that are equicontinuous and start at zero are bounded with high probability. -/
theorem exists_path {X : ∀ j, Ω j → LInf unitInterval} (he : AsymptoticallyEquicontinuous μ X atTop)
    (h₀ : ∀ j ω, X j ω 0 = 0) {η : ℝ} (hη : 0 < η) : ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ j in atTop,
      μ j {ω | ∃ t, R < |X j ω t|} ≤ ENNReal.ofReal η := by
  obtain ⟨δ,hδ,hl⟩ := he 1 η one_pos hη
  obtain ⟨M,hM⟩ := exists_nat_gt (1/δ)
  have hM₀ : (0 : ℝ) < M := (one_div_pos.mpr hδ).trans hM
  refine ⟨M,hM₀.le,(eventually_lt_of_limsup_lt hl).mono fun j hj => (measure_mono fun ω hω => ?_).trans hj.le⟩
  obtain ⟨t,ht⟩ := hω
  by_contra hn
  have h₁ : ∀ s t, dist s t < δ → |X j ω s-X j ω t| ≤ 1 := fun s t hst => by
    by_contra h
    exact hn ⟨s,t,hst,not_le.mp h⟩
  -- the times k t/M for k up to M
  let r (k : ℕ) : unitInterval := ⟨(min k M : ℕ)/M*t,unitInterval.mul_mem ⟨by positivity,(div_le_one hM₀).mpr (Nat.cast_le.mpr (min_le_right _ _))⟩ t.2⟩
  have hr (k : ℕ) (hk : k ≤ M) : |X j ω (r k)| ≤ k := by
    induction k with
    | zero =>
        have e : r 0 = 0 := Subtype.ext (by simp [r])
        rw [e,h₀]
        simp
    | succ k ih =>
        have h₂ : dist (r (k+1)) (r k) < δ := by
          rw [Subtype.dist_eq,Real.dist_eq]
          change |((min (k+1) M : ℕ) : ℝ)/M*t-((min k M : ℕ) : ℝ)/M*t| < δ
          rw [min_eq_left hk,min_eq_left ((Nat.le_succ k).trans hk)]
          push_cast
          have e : ((k : ℝ)+1)/M*t-(k : ℝ)/M*t = (t : ℝ)/M := by ring
          rw [e,abs_of_nonneg (div_nonneg t.2.1 hM₀.le)]
          refine (div_le_div_of_nonneg_right t.2.2 hM₀.le).trans_lt ?_
          rwa [div_lt_comm₀ hM₀ hδ]
        have h₃ := h₁ _ _ h₂
        have h₄ := ih ((Nat.le_succ k).trans hk)
        push_cast
        calc |X j ω (r (k+1))| = |(X j ω (r (k+1))-X j ω (r k))+X j ω (r k)| := by rw [sub_add_cancel]
          _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  have h₅ := hr M le_rfl
  have e : r M = t := Subtype.ext (by
    change ((min M M : ℕ) : ℝ)/M*t = t
    rw [min_self,div_self hM₀.ne',one_mul])
  rw [e] at h₅
  exact (not_lt.mpr h₅) ht

omit [PseudoMetricSpace T] in
/-- Rational linear combinations are enough if the coordinates are bounded in probability. -/
theorem tendsto_char_rational_bounded (hm : ∀ j t, Measurable fun ω => X j ω t) {k : ℕ}
    {s : Fin k → T}
      (hR : ∀ η : ℝ, 0 < η → ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ j in atTop, μ j {ω | ∃ i, R < |X j ω (s i)|} ≤
        ENNReal.ofReal η)
    (hc : ∀ q : Fin k → ℚ, Tendsto (pathChar μ X s fun i => q i) atTop (𝓝 ((Real.exp (-(form V s (fun i => q i)/2)) : ℝ) : ℂ))) (v : Fin k → ℝ) :
    Tendsto (pathChar μ X s v) atTop (𝓝 ((Real.exp (-(form V s v/2)) : ℝ) : ℂ)) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨R,hR,hb⟩ := hR (ε/16) (by positivity)
  let e : ℝ := ε/(8*(k+1)*(R+1))
  have he₀ : 0 < e := by positivity
  have hF : Continuous fun v : Fin k → ℝ => Real.exp (-(form V s v/2)) := by
    unfold form
    fun_prop
  have hD : DenseRange fun q : Fin k → ℚ => fun i => (q i : ℝ) := DenseRange.piMap fun _ => Rat.denseRange_cast
  have ho : IsOpen {r : Fin k → ℝ | dist r v < e ∧ dist (Real.exp (-(form V s r/2))) (Real.exp (-(form V s v/2))) < ε/4} := (isOpen_lt (continuous_id.dist continuous_const) continuous_const).inter (isOpen_lt (hF.dist continuous_const) continuous_const)
  obtain ⟨q,hq₁,hq₂⟩ := hD.exists_mem_open ho ⟨v,by simpa using he₀,by simpa using (by positivity : 0 < ε/4)⟩
  obtain ⟨N₂,h₂⟩ := (Metric.tendsto_atTop'.mp (hc q)) (ε/4) (by positivity)
  obtain ⟨N₁,h₁⟩ := eventually_atTop.mp hb
  refine ⟨max N₁ N₂,fun j hj => ?_⟩
  have m (v : Fin k → ℝ) : Measurable fun ω => ∑ i, v i*X j ω (s i) := Finset.measurable_fun_sum _ fun i _ => (hm j (s i)).const_mul (v i)
  have h₃ : μ j {ω | k*(e*R) < |∑ i, v i*X j ω (s i)-∑ i, (q i : ℝ)*X j ω (s i)|} ≤ ENNReal.ofReal (ε/16) := by
    refine (measure_mono fun ω hω => ?_).trans (h₁ j ((le_max_left _ _).trans hj.le))
    by_contra hn
    have h₄ : ∀ i, |X j ω (s i)| ≤ R := fun t => by
      by_contra h₅
      exact hn ⟨t,not_le.mp h₅⟩
    have h₆ : |∑ i, v i*X j ω (s i)-∑ i, (q i : ℝ)*X j ω (s i)| ≤ k*(e*R) := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => e*R) fun i _ => ?_).trans_eq (by simp))
      rw [← sub_mul,abs_mul]
      refine mul_le_mul ?_ (h₄ _) (abs_nonneg _) he₀.le
      exact ((dist_comm _ _).trans_le (dist_le_pi_dist (fun i => (q i : ℝ)) v i)).trans hq₁.le
    exact (not_lt.mpr h₆) hω
  have h₇ : ‖pathChar μ X s v j-pathChar μ X s (fun i => q i) j‖ ≤ k*(e*R)+2*(ε/16) :=
      char_close_le (m v) (m fun i => q i) (by positivity) (by positivity) h₃
  have h₈ : k*(e*R) ≤ ε/8 := by
    have e₁ : k*(e*R) = ε/8*(((k : ℝ)/(k+1))*(R/(R+1))) := by
      change k*(ε/(8*(k+1)*(R+1))*R) = _
      field_simp
    have a₁ : (k : ℝ)/(k+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have a₂ : R/(R+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    rw [e₁]
    exact mul_le_of_le_one_right (by positivity) ((mul_le_mul a₁ a₂ (by positivity) zero_le_one).trans_eq (one_mul 1))
  have h₉ := h₂ j ((le_max_right _ _).trans_lt hj)
  have h₁₀ : dist ((Real.exp (-(form V s (fun i => (q i : ℝ))/2)) : ℝ) : ℂ) ((Real.exp (-(form V s v/2)) : ℝ) : ℂ) < ε/4 := by
    rw [Complex.dist_eq,← Complex.ofReal_sub,Complex.norm_real]
    exact hq₂
  calc dist (pathChar μ X s v j) ((Real.exp (-(form V s v/2)) : ℝ) : ℂ) ≤ dist (pathChar μ X s v j) (pathChar μ X s (fun i => q i) j)+dist (pathChar μ X s (fun i => q i) j) ((Real.exp (-(form V s (fun i => (q i : ℝ))/2)) : ℝ) : ℂ)+dist ((Real.exp (-(form V s (fun i => (q i : ℝ))/2)) : ℝ) : ℂ) ((Real.exp (-(form V s v/2)) : ℝ) : ℂ) := dist_triangle4 _ _ _ _
    _ < ε := by
        rw [dist_eq_norm (pathChar μ X s v j)]
        linarith

/-- Rational linear combinations are enough for equicontinuous paths on the unit interval that start at zero. -/
theorem tendsto_char_rational {X : ∀ j, Ω j → LInf unitInterval}
    {V : unitInterval → unitInterval → ℝ} (hm : ∀ j t, Measurable fun ω => X j ω t)
      (he : AsymptoticallyEquicontinuous μ X atTop) (h₀ : ∀ j ω, X j ω 0 = 0) {k : ℕ}
        {s : Fin k → unitInterval}
    (hc : ∀ q : Fin k → ℚ, Tendsto (pathChar μ X s fun i => q i) atTop (𝓝 ((Real.exp (-(form V s (fun i => q i)/2)) : ℝ) : ℂ))) (v : Fin k → ℝ) :
    Tendsto (pathChar μ X s v) atTop (𝓝 ((Real.exp (-(form V s v/2)) : ℝ) : ℂ)) := by
  refine tendsto_char_rational_bounded hm (fun η hη => ?_) hc v
  obtain ⟨R,hR,hb⟩ := exists_path he h₀ hη
  refine ⟨R,hR,hb.mono fun j hj => (measure_mono fun ω hω => ?_).trans hj⟩
  obtain ⟨i,hi⟩ := hω
  exact ⟨s i,hi⟩

omit [PseudoMetricSpace T] in
/-- The form is nonnegative, since the limits are bounded by one. -/
theorem form_nonneg {k : ℕ} {s : Fin k → T} {v : Fin k → ℝ} (h : Tendsto (pathChar μ X s v) atTop (𝓝 ((Real.exp (-(form V s v/2)) : ℝ) : ℂ))) : 0 ≤ form V s v := by
  have h₁ : ∀ j, ‖pathChar μ X s v j‖ ≤ 1 := fun j => by
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun ω => (Complex.norm_exp_ofReal_mul_I _).le)).trans ?_
    rw [probReal_univ,one_mul]
  have h₂ := le_of_tendsto h.norm (Eventually.of_forall h₁)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff] at h₂
  linarith

omit [PseudoMetricSpace T] in
theorem form_eq (V : T → T → ℝ) {k : ℕ} (s : Fin k → T) (v : Fin k → ℝ) : v ⬝ᵥ (Matrix.of fun i j => V (s i) (s j)).mulVec v = form V s v := by
  simp only [dotProduct,Matrix.mulVec,Matrix.of_apply,form,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The weak limit of the paths. -/
theorem exists_isProbabilityMeasure [Nonempty T] (hT : TotallyBounded (univ : Set T))
    (hm : ∀ j t, Measurable fun ω => X j ω t) (hD : Dense D) (hV : Continuous (Function.uncurry V))
      (hs : ∀ s t, V s t = V t s) (he : AsymptoticallyEquicontinuous μ X atTop)
    (hc : ∀ k (s : Fin k → T), (∀ i, s i ∈ D) → ∀ v, Tendsto (pathChar μ X s v) atTop (𝓝 ((Real.exp (-(form V s v/2)) : ℝ) : ℂ))) :
    ∃ L : Measure (LInf T), IsProbabilityMeasure L ∧ (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1-ε) ≤ L K) ∧
      (∀ k (c : Fin k → T), L.map (coordVec c) = multivariateGaussian 0 (Matrix.of fun i j => V (c i) (c j))) ∧ WeakConv μ X atTop L := by
  have h₁ (k : ℕ) (c : Fin k → T) : WeakConv μ (fun j ω => coordVec c (X j ω)) atTop (multivariateGaussian 0 (Matrix.of fun i j => V (c i) (c j))) := by
    have hS : (Matrix.of fun i j => V (c i) (c j)).PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.ext fun i j => ?_) fun v => ?_
      · simp [hs (c i) (c j)]
      · rw [star_trivial,form_eq]
        exact form_nonneg (tendsto_char_extend hm hD hV he hc c v)
    have hX (j : ℕ) : Measurable fun ω => coordVec c (X j ω) := (MeasurableEquiv.toLp 2 (Fin k → ℝ)).measurable.comp (Measurable.of_eval fun i => hm j (c i))
    have hw := weakConv_iff_tendstoInDistribution (μ := μ) (l := atTop) hX (μ' := multivariateGaussian 0 (Matrix.of fun i j => V (c i) (c j))) measurable_id
    rw [Measure.map_id] at hw
    refine hw.mpr (TendstoInDistribution.of_tendsto_charFun (fun j => (hX j).aemeasurable) aemeasurable_id fun v => ?_)
    have h := tendsto_char_extend hm hD hV he hc c v
    have e : charFun ((multivariateGaussian 0 (Matrix.of fun i j => V (c i) (c j))).map id) v = ((Real.exp (-(form V c v/2)) : ℝ) : ℂ) := by
      rw [Measure.map_id,charFun_multivariateGaussian hS,← form_eq]
      push_cast
      simp
    rw [e]
    refine h.congr fun j => ?_
    rw [charFun_apply,integral_map (hX j).aemeasurable (by fun_prop),pathChar]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    have h₂ : (inner ℝ (coordVec c (X j ω)) v : ℝ) = ∑ i, v i*X j ω (c i) := by
      rw [PiLp.inner_apply]
      rfl
    simp only [h₂]
  have h₂ (t : T) : AsymptoticallyTight μ (fun j ω => X j ω t) atTop := by
    have hc : Continuous fun v : EuclideanSpace ℝ (Fin 1) => v 0 := PiLp.continuous_apply 2 _ 0
    have h₃ := (h₁ 1 fun _ => t).map hc
    have : IsProbabilityMeasure ((multivariateGaussian 0 (Matrix.of fun _ _ : Fin 1 => V t t)).map fun v : EuclideanSpace ℝ (Fin 1) => v 0) := (Measure.isProbabilityMeasure_map_iff hc.measurable.aemeasurable).mpr inferInstance
    exact h₃.asymptoticallyTight_of_polishSpace
  obtain ⟨L,hL,hK,hw,hg⟩ := exists_weakConv_of_asymptoticallyTight (fun k c => multivariateGaussian 0 (Matrix.of fun i j => V (c i) (c j))) (asymptoticallyTight_of_equicontinuous hT h₂ he) h₁
  exact ⟨L,hL,hK,fun k c => map_coordVec_eq (hg k c),hw⟩

end NonparametricBayes.PathLimit
