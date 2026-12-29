/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.SpeciesSampling.WeakTools
import EmpiricalProcess.Weak.BoundedFunctions
import EmpiricalProcess.Weak.ProhorovConversePolish
import EmpiricalProcess.Statistics.ZEstimatorMedian

/-! # Joint weak limits of a parameter and a process
Used for GV (2017), Theorem 13.36, p. 427. A pair (β,ω) has a law ρ_n(dβ) κ_n(β,dω), and X_n(ω) is a process on a compact interval with right-continuous paths. If the averages of bounded functions of β under ρ_n converge whenever the functions converge along the local sequences m_n+h/r_n, and if the process converges weakly under κ_n(m_n+h/r_n) for every fixed h, then the pair of the local parameter r_n(β-m_n) and the process converges weakly. The limit law is the mixture of the conditional limits.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction
noncomputable section
namespace NonparametricBayes.JointLimit

section Oscillation
variable {a b : ℝ}

/-- The pairs of points at a distance less than δ. -/
abbrev Pairs (a b δ : ℝ) := {p : Icc a b × Icc a b // dist p.1 p.2 < δ}

/-- The truncated oscillation at the scale ε over the pairs in a set. -/
def osc (ε δ : ℝ) (S : Set (Icc a b)) (z : Icc a b → ℝ) : ℝ := ⨆ p : {p : Pairs a b δ // p.1.1 ∈ S ∧ p.1.2 ∈ S}, min 1 (|z p.1.1.1-z p.1.1.2|/ε)

variable {ε δ : ℝ} {S : Set (Icc a b)}

theorem bddAbove_range_one_min_abs (z : Icc a b → ℝ) :
    BddAbove (range fun p :
      {p : Pairs a b δ // p.1.1 ∈ S ∧ p.1.2 ∈ S} => min 1 (|z p.1.1.1-z p.1.1.2|/ε)) :=
        ⟨1,by rintro _ ⟨p,rfl⟩; exact min_le_left _ _⟩

theorem osc_nonneg (hε : 0 < ε) (z : Icc a b → ℝ) : 0 ≤ osc ε δ S z := Real.iSup_nonneg fun _ => le_min zero_le_one (div_nonneg (abs_nonneg _) hε.le)

theorem osc_le_one (z : Icc a b → ℝ) : osc ε δ S z ≤ 1 := Real.iSup_le (fun _ => min_le_left _ _) zero_le_one

theorem le_osc (z : Icc a b → ℝ) {s t : Icc a b} (h : dist s t < δ) (hs : s ∈ S) (ht : t ∈ S) : min 1 (|z s-z t|/ε) ≤ osc ε δ S z :=
  le_ciSup (bddAbove_range_one_min_abs (ε := ε) (S := S) z) ⟨⟨(s,t),h⟩,hs,ht⟩

theorem osc_mono (hε : 0 < ε) (z : Icc a b → ℝ) : osc ε δ S z ≤ osc ε δ univ z :=
  Real.iSup_le (fun p => le_osc z p.1.2 (mem_univ _) (mem_univ _)) (osc_nonneg hε z)

theorem osc_lipschitz_le (hε : 0 < ε) (z w : LInf (Icc a b)) : osc ε δ S z ≤
    osc ε δ S w+2/ε*‖z-w‖ := by
  refine Real.iSup_le (fun p => ?_) (add_nonneg (osc_nonneg hε _) (by positivity))
  refine le_trans ?_ (add_le_add_left (le_osc w p.1.2 p.2.1 p.2.2) _)
  have h₁ := abs_apply_sub_le z w p.1.1.1
  have h₂ := abs_apply_sub_le z w p.1.1.2
  have h₃ : |z p.1.1.1-z p.1.1.2| ≤ |w p.1.1.1-w p.1.1.2|+2*‖z-w‖ := by
    have e : z p.1.1.1-z p.1.1.2 = (w p.1.1.1-w p.1.1.2)+((z p.1.1.1-w p.1.1.1)-(z p.1.1.2-w p.1.1.2)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have h₄ := abs_sub (z p.1.1.1-w p.1.1.1) (z p.1.1.2-w p.1.1.2)
    linarith
  have h₅ : |z p.1.1.1-z p.1.1.2|/ε ≤ |w p.1.1.1-w p.1.1.2|/ε+2/ε*‖z-w‖ := by
    rw [div_mul_eq_mul_div,← add_div]
    exact div_le_div_of_nonneg_right h₃ hε.le
  have h₆ : 0 ≤ 2/ε*‖z-w‖ := by positivity
  rw [← min_add_add_right]
  exact min_le_min (by linarith) h₅

/-- The truncated oscillation as a bounded continuous function. -/
def oscFun (hε : 0 < ε) (δ : ℝ) : LInf (Icc a b) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z : LInf (Icc a b) => osc ε δ univ z)
    (LipschitzWith.continuous (K := ⟨2/ε,by positivity⟩) (LipschitzWith.of_dist_le_mul fun z w => by
      rw [Real.dist_eq,dist_eq_norm]
      refine abs_le.mpr ⟨?_,?_⟩
      · have h := osc_lipschitz_le (δ := δ) (S := univ) hε w z
        rw [norm_sub_rev] at h
        change -(2/ε*‖z-w‖) ≤ _
        linarith
      · have h := osc_lipschitz_le (δ := δ) (S := univ) hε z w
        change _ ≤ 2/ε*‖z-w‖
        linarith)) 1 fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (osc_nonneg hε _)]
      exact osc_le_one _

theorem oscFun_apply (hε : 0 < ε) (z : LInf (Icc a b)) : oscFun hε δ z = osc ε δ univ z := rfl

/-- The rational points and the right end point of the interval. -/
def grid (a b : ℝ) : Set (Icc a b) := {t | (t : ℝ) = b ∨ ∃ q : ℚ, (q : ℝ) = t}

theorem countable_grid (a b : ℝ) : (grid a b).Countable := by
  have h : (insert b (range fun q : ℚ => (q : ℝ))).Countable := (countable_range _).insert b
  refine (h.preimage Subtype.val_injective).mono fun t ht => ?_
  rcases ht with ht | ⟨q,hq⟩
  · exact Or.inl ht
  · exact Or.inr ⟨q,hq⟩

/-- Every point is the limit of points of the grid from the right. -/
theorem exists_right (t : Icc a b) : ∃ u : ℕ → Icc a b, (∀ n, u n ∈ grid a b) ∧ (∀ n, t ≤ u n) ∧ Tendsto u atTop (𝓝 t) := by
  rcases t.2.2.lt_or_eq with h | h
  · have h₁ (n : ℕ) : ∃ q : ℚ, (t : ℝ) < q ∧ (q : ℝ) < min b (t+1/((n : ℝ)+1)) := exists_rat_btwn (lt_min h (lt_add_of_pos_right _ (by positivity)))
    choose q hq hq' using h₁
    refine ⟨fun n => ⟨q n,t.2.1.trans (hq n).le,((hq' n).trans_le (min_le_left _ _)).le⟩,fun n => Or.inr ⟨q n,rfl⟩,fun n => (hq n).le,?_⟩
    refine tendsto_subtype_rng.mpr ?_
    have h₂ : Tendsto (fun n : ℕ => (t : ℝ)+1/((n : ℝ)+1)) atTop (𝓝 t) := by simpa only [add_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (t : ℝ)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂ (fun n => (hq n).le) fun n => ((hq' n).trans_le (min_le_right _ _)).le
  · exact ⟨fun _ => t,fun _ => Or.inl h,fun _ => le_rfl,tendsto_const_nhds⟩

/-- For right-continuous functions the oscillation is determined by the values on the grid. -/
theorem osc_grid_eq (hε : 0 < ε) {z : Icc a b → ℝ} (hz : ∀ t, ContinuousWithinAt z (Ici t) t) :
    osc ε δ univ z = osc ε δ (grid a b) z := by
  refine le_antisymm (Real.iSup_le (fun p => ?_) (osc_nonneg hε z)) (osc_mono hε z)
  obtain ⟨u,hu,hu',hu₀⟩ := exists_right p.1.1.1
  obtain ⟨v,hv,hv',hv₀⟩ := exists_right p.1.1.2
  have h₁ : Tendsto (fun n => z (u n)) atTop (𝓝 (z p.1.1.1)) := (hz _).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hu₀,Eventually.of_forall hu'⟩)
  have h₂ : Tendsto (fun n => z (v n)) atTop (𝓝 (z p.1.1.2)) := (hz _).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hv₀,Eventually.of_forall hv'⟩)
  have h₃ : Tendsto (fun n => min 1 (|z (u n)-z (v n)|/ε)) atTop (𝓝 (min 1 (|z p.1.1.1-z p.1.1.2|/ε))) := tendsto_const_nhds.min ((h₁.sub h₂).abs.div_const ε)
  have h₄ : ∀ᶠ n in atTop, dist (u n) (v n) < δ := (hu₀.dist hv₀).eventually (gt_mem_nhds p.1.2)
  exact le_of_tendsto h₃ (h₄.mono fun n hn => le_osc z hn (hu n) (hv n))

theorem measurable_osc {Ω : Type*} [MeasurableSpace Ω] {X : Ω → Icc a b → ℝ} (hX : ∀ t, Measurable fun ω => X ω t) : Measurable fun ω => osc ε δ (grid a b) (X ω) := by
  have : Countable (grid a b) := (countable_grid a b).to_subtype
  have : Countable {p : Pairs a b δ // p.1.1 ∈ grid a b ∧ p.1.2 ∈ grid a b} := by
    let f (p : {p : Pairs a b δ // p.1.1 ∈ grid a b ∧ p.1.2 ∈ grid a b}) : grid a b × grid a b := (⟨p.1.1.1,p.2.1⟩,⟨p.1.1.2,p.2.2⟩)
    refine Function.Injective.countable (f := f) fun p p' h => ?_
    have h₁ := congrArg (fun x : grid a b × grid a b => (x.1 : Icc a b)) h
    have h₂ := congrArg (fun x : grid a b × grid a b => (x.2 : Icc a b)) h
    exact Subtype.ext (Subtype.ext (Prod.ext h₁ h₂))
  refine Measurable.iSup fun p => ?_
  have m₁ : Measurable fun ω => X ω p.1.1.1-X ω p.1.1.2 := (hX _).sub (hX _)
  have m₂ : Measurable fun ω => |X ω p.1.1.1-X ω p.1.1.2| := measurable_norm.comp m₁
  exact measurable_const.min (m₂.div_const ε)

/-- The oscillation of a uniformly continuous function converges to zero. -/
theorem osc_tendsto (hε : 0 < ε) {z : Icc a b → ℝ} (hz : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s-z t| ≤ ε) : Tendsto (fun k : ℕ => osc ε (1/((k : ℝ)+1)) univ z) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.mpr fun η hη => ?_
  obtain ⟨δ,hδ,h⟩ := hz (ε*(η/2)) (by positivity)
  obtain ⟨N,hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N,fun k hk => ?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (osc_nonneg hε z)]
  refine lt_of_le_of_lt (Real.iSup_le (fun p => (min_le_right _ _).trans ?_) (half_pos hη).le) (half_lt_self hη)
  have h₀ : (N : ℝ) ≤ k := by exact_mod_cast hk
  have h₁ : 1/((k : ℝ)+1) ≤ 1/((N : ℝ)+1) := one_div_le_one_div_of_le (by positivity) (by linarith)
  rw [div_le_iff₀ hε,mul_comm]
  exact h _ _ (p.1.2.trans_le (h₁.trans hN.le))

end Oscillation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The averages of bounded functions that converge along the local sequences converge to the averages under G. -/
def Averages (ρ : ℕ → Measure E) (m : ℕ → E) (r : ℕ → ℝ) (G : Measure E) : Prop :=
  ∀ (φ : ℕ → E → ℝ) (φ₀ : E → ℝ), (∀ n, Measurable (φ n)) → (∀ n β, |φ n β| ≤ 1) → (∀ h, Tendsto (fun n => φ n (m n+(r n)⁻¹ • h)) atTop (𝓝 (φ₀ h))) → Tendsto (fun n => ∫ β, φ n β ∂ρ n) atTop (𝓝 (∫ h, φ₀ h ∂G))

variable {ρ : ℕ → Measure E} [∀ n, IsProbabilityMeasure (ρ n)] {m : ℕ → E} {r : ℕ → ℝ} {G : Measure E} [IsProbabilityMeasure G]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {κ : ∀ n, Kernel E (Ω n)} [∀ n, IsMarkovKernel (κ n)] {a b : ℝ} {X : ∀ n, Ω n → LInf (Icc a b)} {L : E → Measure (LInf (Icc a b))} [∀ h, IsProbabilityMeasure (L h)]

/-- The conditions on the process. -/
structure Paths (κ : ∀ n, Kernel E (Ω n)) (X : ∀ n, Ω n → LInf (Icc a b)) (m : ℕ → E) (r : ℕ → ℝ) (L : E → Measure (LInf (Icc a b))) : Prop where
  measurable : ∀ n t, Measurable fun ω => X n ω t
  regular : ∀ n, ∃ A : Set (Ω n), MeasurableSet A ∧ (∀ β, κ n β Aᶜ = 0) ∧ ∀ ω ∈ A, ∀ t, ContinuousWithinAt (X n ω) (Ici t) t
  limit : ∀ h, WeakConv (fun n => κ n (m n+(r n)⁻¹ • h)) X atTop (L h)
  continuous : ∀ h, ∀ᵐ z ∂L h, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s-z t| ≤ ε

omit [MeasurableSpace E] [BorelSpace E] in
theorem outerExp_osc_eq_integral_osc {Λ : Type*} [MeasurableSpace Λ] {μ : Measure Λ}
    [IsProbabilityMeasure μ] {Y : Λ → LInf (Icc a b)} (hY : ∀ t, Measurable fun ω => Y ω t)
      {A : Set Λ} (hA : MeasurableSet A) (hA' : μ Aᶜ = 0)
        (hr : ∀ ω ∈ A, ∀ t, ContinuousWithinAt (Y ω) (Ici t) t) {ε δ : ℝ} (hε : 0 < ε) :
    outerExp μ (fun ω => osc ε δ univ (Y ω)) = ∫ ω, osc ε δ (grid a b) (Y ω) ∂μ := by
  classical
  have m₁ : Measurable fun ω => osc ε δ (grid a b) (Y ω) := measurable_osc hY
  have hb : IsBoundedMap fun ω => osc ε δ univ (Y ω) := ⟨1,fun ω => by rw [abs_of_nonneg (osc_nonneg hε _)]; exact osc_le_one _⟩
  have m₂ : Measurable (A.piecewise (fun ω => osc ε δ (grid a b) (Y ω)) fun _ => 1) := m₁.piecewise hA measurable_const
  have i₂ : Integrable (A.piecewise (fun ω => osc ε δ (grid a b) (Y ω)) fun _ => 1) μ := Integrable.of_bound m₂.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
    by_cases h : ω ∈ A
    · rw [piecewise_eq_of_mem _ _ _ h,Real.norm_eq_abs,abs_of_nonneg (osc_nonneg hε _)]
      exact osc_le_one _
    · rw [piecewise_eq_of_notMem _ _ _ h,norm_one])
  have e₁ : ∫ ω, A.piecewise (fun ω => osc ε δ (grid a b) (Y ω)) (fun _ => 1) ω ∂μ = ∫ ω, osc ε δ (grid a b) (Y ω) ∂μ :=
    integral_congr_ae ((measure_eq_zero_iff_ae_notMem.mp hA').mono fun ω hω => piecewise_eq_of_mem _ _ _ (not_not.mp hω))
  refine le_antisymm ?_ (le_outerExp hb fun U _ hU hTU => integral_mono (Integrable.of_bound m₁.aestronglyMeasurable 1 (ae_of_all _ fun ω => by rw [Real.norm_eq_abs,abs_of_nonneg (osc_nonneg hε _)]; exact osc_le_one _)) hU fun ω => (osc_mono hε _).trans (hTU ω))
  rw [← e₁]
  refine outerExp_le_integral hb m₂ i₂ fun ω => ?_
  by_cases h : ω ∈ A
  · rw [piecewise_eq_of_mem _ _ _ h]
    exact (osc_grid_eq hε (hr ω h)).le
  · rw [piecewise_eq_of_notMem _ _ _ h]
    exact osc_le_one _

/-- The process is asymptotically equicontinuous under the mixture. -/
theorem Paths.asymptoticallyEquicontinuous_compProd (P : Paths κ X m r L) (hρ : Averages ρ m r G) :
    AsymptoticallyEquicontinuous (fun n => ρ n ⊗ₘ κ n) (fun n p => X n p.2) atTop := by
  intro ε η hε hη
  let φ (k n : ℕ) (β : E) : ℝ := ∫ ω, osc ε (1/((k : ℝ)+1)) (grid a b) (X n ω) ∂κ n β
  let φ₀ (k : ℕ) (h : E) : ℝ := ∫ z, osc ε (1/((k : ℝ)+1)) univ z ∂L h
  have m₁ (k n : ℕ) : Measurable fun ω => osc ε (1/((k : ℝ)+1)) (grid a b) (X n ω) := measurable_osc (P.measurable n)
  have m₂ (k n : ℕ) : Measurable (φ k n) := (m₁ k n).stronglyMeasurable.integral_kernel.measurable
  have b₁ {S : Set (Icc a b)} (δ : ℝ) (z : Icc a b → ℝ) : ‖osc ε δ S z‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (osc_nonneg hε _)]
    exact osc_le_one _
  have b₂ (k n : ℕ) (β : E) : |φ k n β| ≤ 1 := by
    have h := norm_integral_le_of_norm_le_const (μ := κ n β) (f := fun ω => osc ε (1/((k : ℝ)+1)) (grid a b) (X n ω)) (ae_of_all _ fun ω => b₁ _ _)
    rw [probReal_univ,mul_one,Real.norm_eq_abs] at h
    exact h
  have h₁ (k : ℕ) (h : E) : Tendsto (fun n => φ k n (m n+(r n)⁻¹ • h)) atTop (𝓝 (φ₀ k h)) := by
    refine (P.limit h (oscFun hε (1/((k : ℝ)+1)))).congr fun n => ?_
    obtain ⟨A,hA,hA',hr⟩ := P.regular n
    exact outerExp_osc_eq_integral_osc (P.measurable n) hA (hA' _) hr hε
  have h₂ (k : ℕ) := hρ (φ k) (φ₀ k) (m₂ k) (b₂ k) (h₁ k)
  have m₃ (k : ℕ) : Measurable (φ₀ k) := by
    refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) h => φ k n (m n+(r n)⁻¹ • h)) (fun n => ?_) (tendsto_pi_nhds.mpr (h₁ k))
    exact (m₂ k n).comp ((continuous_const.add (continuous_id.const_smul _)).measurable)
  have h₃ (h : E) : Tendsto (fun k => φ₀ k h) atTop (𝓝 0) := by
    have h₄ := tendsto_integral_filter_of_dominated_convergence (μ := L h) (F := fun (k : ℕ) (z : LInf (Icc a b)) => osc ε (1/((k : ℝ)+1)) univ z) (f := fun _ => 0) (l := atTop) (fun _ => 1)
      (Eventually.of_forall fun k => (oscFun hε (1/((k : ℝ)+1))).continuous.measurable.aestronglyMeasurable) (Eventually.of_forall fun k => ae_of_all _ fun z => b₁ _ _) (integrable_const 1)
      ((P.continuous h).mono fun z hz => osc_tendsto hε hz)
    simpa only [integral_zero] using h₄
  have h₅ : Tendsto (fun k => ∫ h, φ₀ k h ∂G) atTop (𝓝 0) := by
    have h₄ := tendsto_integral_filter_of_dominated_convergence (μ := G) (F := φ₀) (f := fun _ => 0) (l := atTop) (fun _ => 1)
      (Eventually.of_forall fun k => (m₃ k).aestronglyMeasurable) (Eventually.of_forall fun k => ae_of_all _ fun h => by
        have h := norm_integral_le_of_norm_le_const (μ := L h) (f := fun z : LInf (Icc a b) => osc ε (1/((k : ℝ)+1)) univ z) (ae_of_all _ fun z => b₁ _ _)
        simpa only [probReal_univ,mul_one] using h) (integrable_const 1) (ae_of_all _ h₃)
    simpa only [integral_zero] using h₄
  obtain ⟨k,hk⟩ := (h₅.eventually (gt_mem_nhds (half_pos hη))).exists
  refine ⟨1/((k : ℝ)+1),by positivity,lt_of_le_of_lt ?_ ((ENNReal.ofReal_lt_ofReal_iff hη).mpr (half_lt_self hη))⟩
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [(h₂ k).eventually (gt_mem_nhds hk)] with n hn
  obtain ⟨A,hA,hA',hr⟩ := P.regular n
  have m₄ : Measurable fun p : E × Ω n => osc ε (1/((k : ℝ)+1)) (grid a b) (X n p.2) := (m₁ k n).comp measurable_snd
  have i₄ : Integrable (fun p : E × Ω n => osc ε (1/((k : ℝ)+1)) (grid a b) (X n p.2)) (ρ n ⊗ₘ κ n) := Integrable.of_bound m₄.aestronglyMeasurable 1 (ae_of_all _ fun p => b₁ _ _)
  have h₆ : (ρ n ⊗ₘ κ n) (Prod.snd ⁻¹' Aᶜ) = 0 := by
    rw [Measure.compProd_apply (measurable_snd hA.compl)]
    refine (lintegral_congr fun β => ?_).trans lintegral_zero
    exact hA' β
  have h₇ : ∫ p, osc ε (1/((k : ℝ)+1)) (grid a b) (X n p.2) ∂(ρ n ⊗ₘ κ n) = ∫ β, φ k n β ∂ρ n := Measure.integral_compProd i₄
  have h₈ := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun p : E × Ω n => osc_nonneg (δ := 1/((k : ℝ)+1)) (S := grid a b) hε (X n p.2)) i₄ 1
  rw [one_mul,h₇] at h₈
  have h₉ : (ρ n ⊗ₘ κ n) {p | 1 ≤ osc ε (1/((k : ℝ)+1)) (grid a b) (X n p.2)} ≤ ENNReal.ofReal (η/2) := by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (h₈.trans hn.le)
  refine (measure_mono fun p hp => ?_).trans ((measure_union_le (Prod.snd ⁻¹' Aᶜ) {p | 1 ≤ osc ε (1/((k : ℝ)+1)) (grid a b) (X n p.2)}).trans (by rw [h₆,zero_add]; exact h₉))
  by_cases h : p.2 ∈ A
  · obtain ⟨s,t,hst,hp⟩ := hp
    refine Or.inr ?_
    change 1 ≤ osc ε (1/((k : ℝ)+1)) (grid a b) (X n p.2)
    rw [← osc_grid_eq hε (hr _ h)]
    refine le_trans (le_of_eq ?_) (le_osc (ε := ε) (X n p.2) hst (mem_univ _) (mem_univ _))
    exact (min_eq_left ((one_le_div hε).mpr hp.le)).symm
  · exact Or.inl h

variable {ι : Type*} [Finite ι] (w : ι → E) [FiniteDimensional ℝ E]

/-- The coordinates of a vector. -/
def coordinates (v : E) : LInf ι := ZEstimator.toLInfCLM (fun i => innerSL ℝ (w i)) v

omit [MeasurableSpace E] [BorelSpace E] in
theorem coordinates_apply (v : E) (i : ι) : coordinates w v i = inner ℝ (w i) v := ZEstimator.toLInfCLM_apply _ v i

omit [MeasurableSpace E] [BorelSpace E] in
theorem continuous_coordinates : Continuous (coordinates w) := (ZEstimator.toLInfCLM fun i => innerSL ℝ (w i)).continuous

/-- The pair of the process and the local parameter, as a bounded function on the union of the index sets. -/
def joint (X : ∀ n, Ω n → LInf (Icc a b)) (m : ℕ → E) (r : ℕ → ℝ) (n : ℕ) (p : E × Ω n) : LInf (Icc a b ⊕ ι) := sumLInf (X n p.2,coordinates w (r n • (p.1-m n)))

theorem measurable_marginal (hX : ∀ n t, Measurable fun ω => X n ω t) (n : ℕ) {k : ℕ} (c : Fin k → Icc a b ⊕ ι) : Measurable fun p : E × Ω n => coordVec c (joint w X m r n p) := by
  refine (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun j => ?_)
  cases hc : c j with
  | inl t => exact (hX n t).comp measurable_snd
  | inr i =>
    change Measurable fun p : E × Ω n => coordinates w (r n • (p.1-m n)) i
    simp only [coordinates_apply]
    have h : Continuous fun β : E => (inner ℝ (w i) (r n • (β-m n)) : ℝ) := continuous_const.inner ((continuous_id.sub continuous_const).const_smul _)
    exact h.measurable.comp measurable_fst

omit [IsProbabilityMeasure G] [∀ h, IsProbabilityMeasure (L h)] in
/-- The finite-dimensional marginals converge to the mixtures of the conditional limits. -/
theorem Paths.weakConv_compProd (P : Paths κ X m r L) (hρ : Averages ρ m r G)
    (hr : ∀ᶠ n in atTop, r n ≠ 0) {k : ℕ} (c : Fin k → Icc a b ⊕ ι)
      {Q : Measure (EuclideanSpace ℝ (Fin k))}
    (hQ : ∀ g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ, ∫ v, g v ∂Q = ∫ h, ∫ z, g (coordVec c (sumLInf (z,coordinates w h))) ∂L h ∂G) :
    WeakConv (fun n => ρ n ⊗ₘ κ n) (fun n p => coordVec c (joint w X m r n p)) atTop Q := by
  intro g
  have hN : 0 < ‖g‖+1 := by positivity
  let F (n : ℕ) (p : E × Ω n) : ℝ := g (coordVec c (joint w X m r n p))
  have m₁ (n : ℕ) : Measurable (F n) := g.continuous.measurable.comp (measurable_marginal w P.measurable n c)
  have b₁ (n : ℕ) (p : E × Ω n) : ‖F n p‖ ≤ ‖g‖ := g.norm_coe_le_norm _
  let φ (n : ℕ) (β : E) : ℝ := (∫ ω, F n (β,ω) ∂κ n β)/(‖g‖+1)
  let φ₀ (h : E) : ℝ := (∫ z, g (coordVec c (sumLInf (z,coordinates w h))) ∂L h)/(‖g‖+1)
  have m₂ (n : ℕ) : Measurable (φ n) := ((m₁ n).stronglyMeasurable.integral_kernel_prod_right').measurable.div_const _
  have b₂ (n : ℕ) (β : E) : |φ n β| ≤ 1 := by
    have h := norm_integral_le_of_norm_le_const (μ := κ n β) (f := fun ω => F n (β,ω)) (ae_of_all _ fun ω => b₁ n (β,ω))
    rw [probReal_univ,mul_one,Real.norm_eq_abs] at h
    rw [abs_div,abs_of_pos hN,div_le_one hN]
    linarith
  have h₁ (h : E) : Tendsto (fun n => φ n (m n+(r n)⁻¹ • h)) atTop (𝓝 (φ₀ h)) := by
    have c₁ : Continuous fun z : LInf (Icc a b) => coordVec c (sumLInf (z,coordinates w h)) := (continuous_coordVec c).comp (continuous_sumLInf.comp (continuous_id.prodMk continuous_const))
    refine Tendsto.div_const ((P.limit h (g.compContinuous ⟨_,c₁⟩)).congr' ?_) _
    filter_upwards [hr] with n hn
    have e₁ : r n • (m n+(r n)⁻¹ • h-m n) = h := by rw [add_sub_cancel_left,smul_inv_smul₀ hn]
    have e₂ (ω : Ω n) : (g.compContinuous ⟨_,c₁⟩) (X n ω) = F n (m n+(r n)⁻¹ • h,ω) := by
      change g (coordVec c (sumLInf (X n ω,coordinates w h))) = g (coordVec c (sumLInf (X n ω,coordinates w (r n • (m n+(r n)⁻¹ • h-m n)))))
      rw [e₁]
    simp only [e₂]
    exact outerExp_eq_integral ⟨‖g‖,fun ω => b₁ n _⟩ ((m₁ n).comp measurable_prodMk_left)
  have h₂ := (hρ φ φ₀ m₂ b₂ h₁).mul_const (‖g‖+1)
  have e₃ : (∫ h, φ₀ h ∂G)*(‖g‖+1) = ∫ v, g v ∂Q := by rw [hQ g,integral_div,div_mul_cancel₀ _ hN.ne']
  rw [e₃] at h₂
  refine h₂.congr fun n => ?_
  have h₃ : outerExp (ρ n ⊗ₘ κ n) (F n) = ∫ p, F n p ∂(ρ n ⊗ₘ κ n) := outerExp_eq_integral ⟨‖g‖,b₁ n⟩ (m₁ n)
  have h₄ : ∫ p, F n p ∂(ρ n ⊗ₘ κ n) = ∫ β, ∫ ω, F n (β,ω) ∂κ n β ∂ρ n := Measure.integral_compProd (Integrable.of_bound (m₁ n).aestronglyMeasurable ‖g‖ (ae_of_all _ (b₁ n)))
  change (∫ β, (∫ ω, F n (β,ω) ∂κ n β)/(‖g‖+1) ∂ρ n)*(‖g‖+1) = outerExp (ρ n ⊗ₘ κ n) (F n)
  rw [h₃,h₄,integral_div,div_mul_cancel₀ _ hN.ne']

omit [IsProbabilityMeasure G] [FiniteDimensional ℝ E] in
/-- The weak limit of the local parameter. -/
theorem weakConv_sub (hρ : Averages ρ m r G) (hr : ∀ᶠ n in atTop, r n ≠ 0) :
    WeakConv ρ (fun n β => r n • (β-m n)) atTop G := by
  intro g
  have hN : 0 < ‖g‖+1 := by positivity
  have m₁ (n : ℕ) : Measurable fun β => g (r n • (β-m n)) := (g.continuous.comp ((continuous_id.sub continuous_const).const_smul (r n))).measurable
  have h₁ := (hρ (fun n β => g (r n • (β-m n))/(‖g‖+1)) (fun h => g h/(‖g‖+1)) (fun n => (m₁ n).div_const _) (fun n β => by
    have h := g.norm_coe_le_norm (r n • (β-m n))
    rw [Real.norm_eq_abs] at h
    rw [abs_div,abs_of_pos hN,div_le_one hN]
    linarith) fun h => tendsto_const_nhds.congr' (hr.mono fun n hn => by
      change g h/(‖g‖+1) = g (r n • (m n+(r n)⁻¹ • h-m n))/(‖g‖+1)
      rw [add_sub_cancel_left,smul_inv_smul₀ hn])).mul_const (‖g‖+1)
  simp only [integral_div,div_mul_cancel₀ _ hN.ne'] at h₁
  exact h₁.congr fun n => (outerExp_eq_integral ⟨‖g‖,fun β => g.norm_coe_le_norm _⟩ (m₁ n)).symm

theorem coordinate_tight {T : Type*} {Λ : ℕ → Type*} [∀ n, MeasurableSpace (Λ n)] {μ : ∀ n, Measure (Λ n)} [∀ n, IsProbabilityMeasure (μ n)] {Y : ∀ n, Λ n → LInf T} {t : T} {Q : Measure (EuclideanSpace ℝ (Fin 1))} [IsProbabilityMeasure Q]
    (h : WeakConv μ (fun n p => coordVec (fun _ : Fin 1 => t) (Y n p)) atTop Q) : AsymptoticallyTight μ (fun n p => Y n p t) atTop := by
  have c₁ : Continuous fun v : EuclideanSpace ℝ (Fin 1) => v 0 := by fun_prop
  have h₁ : AsymptoticallyTight μ (fun n p => coordVec (fun _ : Fin 1 => t) (Y n p)) atTop := WeakConv.asymptoticallyTight_of_polishSpace h
  have h₂ := AsymptoticallyTight.comp_continuous h₁ c₁
  have e (z : LInf T) : (coordVec (fun _ : Fin 1 => t) z) 0 = z t := by rw [coordVec]
  simp only [e] at h₂
  exact h₂

/-- The process is asymptotically tight under the mixture. -/
theorem Paths.process_tight (P : Paths κ X m r L) (hρ : Averages ρ m r G) (h₁ : ∀ t, ∃ Q : Measure (EuclideanSpace ℝ (Fin 1)), IsProbabilityMeasure Q ∧ WeakConv (fun n => ρ n ⊗ₘ κ n) (fun n p => coordVec (fun _ : Fin 1 => Sum.inl t) (joint w X m r n p)) atTop Q) :
    AsymptoticallyTight (fun n => ρ n ⊗ₘ κ n) (fun n p => X n p.2) atTop := by
  refine asymptoticallyTight_of_equicontinuous isCompact_univ.totallyBounded (fun t => ?_)
      (P.asymptoticallyEquicontinuous_compProd hρ)
  obtain ⟨Q,hQ,h₂⟩ := h₁ t
  exact coordinate_tight h₂

theorem parameter_tight (hρ : Averages ρ m r G) (hr : ∀ᶠ n in atTop, r n ≠ 0) : AsymptoticallyTight (fun n => ρ n ⊗ₘ κ n) (fun n p => coordinates w (r n • (p.1-m n))) atTop := by
  have := FiniteDimensional.proper_real E
  have h₅ : WeakConv (fun n => ρ n ⊗ₘ κ n) (fun n (p : E × Ω n) => r n • (p.1-m n)) atTop G := by
    intro g
    refine (weakConv_sub hρ hr g).congr fun n => ?_
    have m₁ : Measurable fun β => g (r n • (β-m n)) := (g.continuous.comp ((continuous_id.sub continuous_const).const_smul (r n))).measurable
    have m₂ : Measurable fun p : E × Ω n => g (r n • (p.1-m n)) := m₁.comp measurable_fst
    rw [outerExp_eq_integral ⟨‖g‖,fun β => g.norm_coe_le_norm _⟩ m₁,outerExp_eq_integral ⟨‖g‖,fun p => g.norm_coe_le_norm _⟩ m₂]
    have h₆ : ∫ p : E × Ω n, g (r n • (p.1-m n)) ∂(ρ n ⊗ₘ κ n) = ∫ β, ∫ _ : Ω n, g (r n • (β-m n)) ∂κ n β ∂ρ n := Measure.integral_compProd (Integrable.of_bound m₂.aestronglyMeasurable ‖g‖ (ae_of_all _ fun p => g.norm_coe_le_norm _))
    refine Eq.trans ?_ h₆.symm
    simp only [integral_const,probReal_univ,one_smul]
  exact h₅.asymptoticallyTight_of_polishSpace.comp_continuous (continuous_coordinates w)

/-- The joint weak limit of the process and the local parameter. -/
theorem Paths.exists_joint [Nonempty (Icc a b)] (P : Paths κ X m r L) (hρ : Averages ρ m r G)
    (hr : ∀ᶠ n in atTop, r n ≠ 0)
      (Q : ∀ k, (Fin k → Icc a b ⊕ ι) → Measure (EuclideanSpace ℝ (Fin k)))
        [∀ k c, IsProbabilityMeasure (Q k c)]
    (hQ : ∀ k c (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ), ∫ v, g v ∂Q k c = ∫ h, ∫ z, g (coordVec c (sumLInf (z,coordinates w h))) ∂L h ∂G) :
    ∃ ν : Measure (LInf (Icc a b ⊕ ι)), IsProbabilityMeasure ν ∧ (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Icc a b ⊕ ι)), IsCompact K ∧ ENNReal.ofReal (1-ε) ≤ ν K) ∧
      WeakConv (fun n => ρ n ⊗ₘ κ n) (joint w X m r) atTop ν ∧ ∀ k (c : Fin k → Icc a b ⊕ ι), ν.map (coordVec c) = Q k c := by
  have h₁ (k : ℕ) (c : Fin k → Icc a b ⊕ ι) := P.weakConv_compProd w hρ hr c (hQ k c)
  have h₂ := P.process_tight w hρ fun t => ⟨_,inferInstance,h₁ 1 fun _ => Sum.inl t⟩
  have h₄ := parameter_tight (κ := κ) w hρ hr
  obtain ⟨ν,hν,ht,hw,hm⟩ := exists_weakConv_sumLInf h₂ h₄ Q h₁
  exact ⟨ν,hν,ht,hw,hm⟩

end NonparametricBayes.JointLimit
end
