/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.CoxEfficient

/-! # The index set of the joint limit in the Cox model
The joint limit in Theorem 2 of Ning and Castillo, arXiv:2205.12489v3, pp. 13 and 14 of the PDF, is for the regression vector and the cumulative baseline hazard. The index set has a point for each of k linear functions of the regression vector and a point for each time in the unit interval. The points of the first kind are isolated. The covariance of the efficient limit is continuous on the index set.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter unitInterval
open scoped Topology
namespace NonparametricBayes.CoxPoint
open DyadicMean HazardExpansion HazardPath HazardFunctional DyadicTime CoxExpansion CoxPairing CoxDirection CoxMarginal CoxFamily CoxEfficient

/-- The indices: k linear functions of the regression vector, and the times. -/
def Point (k : ℕ) : Type := Fin k ⊕ I

variable {k : ℕ}

/-- The index of a linear function. -/
def linear (i : Fin k) : Point k := Sum.inl i

/-- The index of a time. -/
def instant (s : I) : Point k := Sum.inr s

/-- The place of an index on the real line. -/
def place : Point k → ℝ
  | Sum.inl i => (i : ℕ)+3
  | Sum.inr s => s

instance : PseudoMetricSpace (Point k) := PseudoMetricSpace.induced place inferInstance

instance : Nonempty (Point k) := ⟨instant 0⟩

theorem dist_eq (x y : Point k) : dist x y = |place x-place y| := rfl

theorem dist_instant_eq_abs_sub (s t : I) : dist (instant s : Point k) (instant t) = |(s : ℝ)-t| :=
    rfl

/-- Indices at a distance less than one are equal, or they are times. -/
theorem near_cases {x y : Point k} (h : dist x y < 1) : x = y ∨ ∃ s t, x = instant s ∧ y = instant t := by
  rw [dist_eq] at h
  have h₁ := abs_lt.mp h
  rcases x with i | s <;> rcases y with j | t
  · left
    have h₂ : ((i : ℕ) : ℝ) < (j : ℕ)+1 := by
      have := h₁.2
      change ((i : ℕ) : ℝ)+3-((j : ℕ)+3) < 1 at this
      linarith
    have h₃ : ((j : ℕ) : ℝ) < (i : ℕ)+1 := by
      have := h₁.1
      change -1 < ((i : ℕ) : ℝ)+3-((j : ℕ)+3) at this
      linarith
    have h₄ : (i : ℕ) < j+1 := by exact_mod_cast h₂
    have h₅ : (j : ℕ) < i+1 := by exact_mod_cast h₃
    exact congrArg Sum.inl (Fin.ext (by omega))
  · exfalso
    have := h₁.2
    change ((i : ℕ) : ℝ)+3-t < 1 at this
    linarith [t.2.2,(Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ (i : ℕ))]
  · exfalso
    have := h₁.1
    change -1 < (s : ℝ)-(((j : ℕ) : ℝ)+3) at this
    linarith [s.2.2,(Nat.cast_nonneg (j : ℕ) : (0 : ℝ) ≤ (j : ℕ))]
  · exact Or.inr ⟨s,t,rfl,rfl⟩

theorem totallyBounded_point : TotallyBounded (univ : Set (Point k)) := by
  have h : IsUniformInducing (place : Point k → ℝ) := ⟨rfl⟩
  have h₁ : (univ : Set (Point k)) = place ⁻¹' Icc (0 : ℝ) (k+3) := by
    refine (eq_univ_of_forall fun x => ?_).symm
    rcases x with i | s
    · have h₂ : ((i : ℕ) : ℝ) ≤ k := by exact_mod_cast i.2.le
      exact ⟨add_nonneg (Nat.cast_nonneg _) (by norm_num),add_le_add h₂ le_rfl⟩
    · exact ⟨s.2.1,s.2.2.trans (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])⟩
  rw [h₁]
  exact totallyBounded_preimage h isCompact_Icc.totallyBounded

/-- The linear functions and the dyadic times. -/
def dyadic (k : ℕ) : Set (Point k) := range linear ∪ range fun p => instant (time p)

theorem dense_dyadic : Dense (dyadic k) := by
  refine Metric.dense_iff.mpr fun x r hr => ?_
  rcases x with i | s
  · exact ⟨linear i,Metric.mem_ball_self hr,Or.inl ⟨i,rfl⟩⟩
  · obtain ⟨p,hp⟩ := denseRange_time.exists_dist_lt s hr
    refine ⟨instant (time p),?_,Or.inr ⟨p,rfl⟩⟩
    change dist (instant (time p) : Point k) (instant s) < r
    rw [dist_comm]
    exact hp

/-- The set of the linear functions and the dyadic times is countable. -/
theorem countable_dyadic : (dyadic k).Countable := (countable_range _).union (countable_range _)

/-- A symmetric function of two arguments with a uniform local Lipschitz bound is continuous. -/
theorem continuous_of_bound {T : Type*} [PseudoMetricSpace T] {v : T → T → ℝ} {q : ℝ} (hq : 0 ≤ q) (hs : ∀ s t, v s t = v t s) (h : ∀ s s' t, dist s s' < 1 → |v s t-v s' t| ≤ q*dist s s') : Continuous (Function.uncurry v) := by
  refine Metric.continuous_iff.mpr fun b η hη => ?_
  have hp : 0 < 2*q+1 := by linarith
  refine ⟨min 1 (η/(2*q+1)),lt_min one_pos (by positivity),fun a ha => ?_⟩
  have h₁ : dist a.1 b.1 < min 1 (η/(2*q+1)) := (le_max_left _ _).trans_lt ha
  have h₂ : dist a.2 b.2 < min 1 (η/(2*q+1)) := (le_max_right _ _).trans_lt ha
  have k₁ := h a.1 b.1 a.2 (h₁.trans_le (min_le_left _ _))
  have k₂ := h a.2 b.2 b.1 (h₂.trans_le (min_le_left _ _))
  rw [hs a.2,hs b.2] at k₂
  have l₁ := mul_le_mul_of_nonneg_left (h₁.le.trans (min_le_right _ _)) hq
  have l₂ := mul_le_mul_of_nonneg_left (h₂.le.trans (min_le_right _ _)) hq
  have e : (2*q+1)*(η/(2*q+1)) = η := mul_div_cancel₀ η hp.ne'
  have p : 0 < η/(2*q+1) := by positivity
  change |v a.1 a.2-v b.1 b.2| < η
  have t := abs_add_le (v a.1 a.2-v b.1 a.2) (v b.1 a.2-v b.1 b.2)
  rw [sub_add_sub_cancel] at t
  linarith

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The functional of an index: a linear function of the regression vector, or the cumulative baseline hazard at a time. -/
def functionalAt (l₀ : ℝ → ℝ) (M : Moments V) (e : Fin k → V) : Point k → Index V
  | Sum.inl i => element l₀ M (e i) fun _ => 0
  | Sum.inr s => element l₀ M 0 (before s)

variable {M : Moments V} {C m L κ F : ℝ} {l₀ : ℝ → ℝ} {e : Fin k → V}

theorem functionalAt_measurable (t : Point k) : Measurable (functionalAt l₀ M e t).2.1 := by
  rcases t with i | s
  · exact measurable_const
  · exact measurable_one.indicator measurableSet_Ioc

theorem functionalAt_le (t : Point k) (x : ℝ) : |(functionalAt l₀ M e t).2.1 x| ≤ 1 := by
  rcases t with i | s
  · change |(0 : ℝ)| ≤ 1
    rw [abs_zero]
    exact zero_le_one
  · exact abs_before_le_one s x

variable [FiniteDimensional ℝ V]

section
variable (h : Smooth M C m L) (hl₀ : Integrable l₀ unit) (hκ : 0 < κ) (hI : ∀ a, κ*‖a‖^2 ≤ efficient l₀ M a a)
include h hl₀ hκ hI

theorem efficient_eq_inner (t : Point k) (u : V) : efficient l₀ M u (functionalAt l₀ M e t).2.2 =
    inner ℝ (functionalAt l₀ M e t).1 u-mixed l₀ M (functionalAt l₀ M e t).2.1 u := by
  have hm := functionalAt_measurable (l₀ := l₀) (M := M) (e := e) t
  have hB := functionalAt_le (l₀ := l₀) (M := M) (e := e) t
  rcases t with i | s
  · exact CoxEfficient.efficient_eq_inner h hl₀ hκ hI hm hB (e i) u
  · exact CoxEfficient.efficient_eq_inner h hl₀ hκ hI hm hB 0 u

/-- The functionals of the linear functions and the dyadic times are admissible. -/
theorem functionalAt_admissible {K : ℕ → ℕ} {ε : ℕ → ℝ} (hK : Tendsto K atTop atTop) (hc : Tendsto (fun n : ℕ => √(n : ℝ)*ε n*((2 : ℝ)^(K n))⁻¹) atTop (𝓝 0)) {t : Point k} (ht : t ∈ dyadic k) :
    Admissible K l₀ M ε (functionalAt l₀ M e t).1 (functionalAt l₀ M e t).2.1 (functionalAt l₀ M e t).2.2 := by
  have hB := functionalAt_le (l₀ := l₀) (M := M) (e := e) t
  have he := efficient_eq_inner (e := e) h hl₀ hκ hI t
  rcases ht with ⟨i,rfl⟩ | ⟨p,rfl⟩
  · have hs : IsStep 0 (fun _ : ℝ => (0 : ℝ)) := fun _ _ _ => rfl
    exact admissible_step h hK hc hs hB he
  · exact admissible_step h hK hc (before_isStep p) hB he

/-- The covariance is continuous. -/
theorem continuous_covariance (hp₀ : ∀ x, 0 ≤ l₀ x) (hF : ∀ x ∈ Ioc (0 : ℝ) 1, l₀ x ≤ F) : Continuous (Function.uncurry fun s t : Point k => covariance l₀ M (functionalAt l₀ M e s) (functionalAt l₀ M e t)) := by
  have hF₀ : 0 ≤ F := (hp₀ 1).trans (hF 1 ⟨one_pos,le_rfl⟩)
  have hC := h.bound_nonneg
  have hm := h.lower_pos
  let q : ℝ := F*C*m⁻¹/κ
  have hq : 0 ≤ q := by positivity
  let Y : ℝ := q+∑ i, ‖leastVector l₀ M (e i) fun _ => 0‖
  have hs : 0 ≤ ∑ i, ‖leastVector l₀ M (e i) fun _ => 0‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hY : 0 ≤ Y := add_nonneg hq hs
  have hv (t : Point k) : ‖(functionalAt l₀ M e t).2.2‖ ≤ Y := by
    rcases t with i | s
    · exact (Finset.single_le_sum (f := fun i => ‖leastVector l₀ M (e i) fun _ => 0‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left hq)
    · exact (norm_leastVector_le_inv_div h hl₀ hκ hI hp₀ hF
        (functionalAt_measurable (l₀ := l₀) (M := M) (e := e) (instant s)) (abs_before_le_one s)
          (before_mass_le s)).trans (le_add_of_nonneg_right hs)
  refine continuous_of_bound (q := F*(C+C*C*m⁻¹)*(q*Y)+F*(1*m⁻¹)) (by positivity) (fun s t => covariance_comm h _ _) fun s s' t hst => ?_
  rcases near_cases hst with rfl | ⟨a,b,rfl,rfl⟩
  · rw [sub_self,abs_zero,dist_self,mul_zero]
  · have ma := functionalAt_measurable (l₀ := l₀) (M := M) (e := e) (instant a)
    have mb := functionalAt_measurable (l₀ := l₀) (M := M) (e := e) (instant b)
    have d₁ := before_distance_le a b
    have k₁ :=
        vector_close_le (a := (functionalAt l₀ M e (instant a)).2.2)
          (a' := (functionalAt l₀ M e (instant b)).2.2) h hl₀ hp₀ hF hκ hI ma (abs_before_le_one a)
            mb (abs_before_le_one b) (efficient_eq_inner (e := e) h hl₀ hκ hI (instant a))
              (efficient_eq_inner (e := e) h hl₀ hκ hI (instant b))
    have k₂ : ‖(functionalAt l₀ M e (instant a)).2.2-(functionalAt l₀ M e (instant b)).2.2‖ ≤ q*|(a : ℝ)-b| := k₁.trans (mul_le_mul_of_nonneg_left d₁ hq)
    refine (abs_covariance_le h hl₀ hp₀ hF ma (abs_before_le_one a) mb (abs_before_le_one b)
        (functionalAt_measurable t) (functionalAt_le t)).trans ?_
    rw [dist_instant_eq_abs_sub]
    have k₃ := mul_le_mul k₂ (hv t) (norm_nonneg _) (mul_nonneg hq (abs_nonneg _))
    have k₄ := mul_le_mul_of_nonneg_left k₃ (by positivity : 0 ≤ F*(C+C*C*m⁻¹))
    have k₅ := mul_le_mul_of_nonneg_left d₁ (by positivity : 0 ≤ F*(1*m⁻¹))
    refine (add_le_add k₄ k₅).trans (le_of_eq ?_)
    ring
end

omit [FiniteDimensional ℝ V] in
/-- The covariance of two times. The first term is from the estimation of the regression vector, and the second one is the variance clock of the Brownian motion. -/
theorem covariance_instant_eq (s t : I) :
    covariance l₀ M (functionalAt l₀ M e (instant s)) (functionalAt l₀ M e (instant t)) =
      efficient l₀ M (leastVector l₀ M 0 (before s)) (leastVector l₀ M 0 (before t))+∫ x in Ioc
        (0 : ℝ) (min (s : ℝ) t), l₀ x/M.zero x := by
  have e₁ (x : ℝ) : l₀ x*(before s x*(before t x/M.zero x)) = (Ioc (0 : ℝ) (min (s : ℝ) t)).indicator (fun x => l₀ x/M.zero x) x := by
    unfold before
    by_cases h₁ : x ∈ Ioc (0 : ℝ) s
    · by_cases h₂ : x ∈ Ioc (0 : ℝ) t
      · rw [indicator_of_mem (s := Ioc (0 : ℝ) s) h₁,indicator_of_mem (s := Ioc (0 : ℝ) t) h₂,indicator_of_mem (s := Ioc (0 : ℝ) (min (s : ℝ) t)) ⟨h₁.1,le_min h₁.2 h₂.2⟩,Pi.one_apply]
        ring
      · rw [indicator_of_notMem (s := Ioc (0 : ℝ) t) h₂,indicator_of_notMem (s := Ioc (0 : ℝ) (min (s : ℝ) t)) fun h => h₂ ⟨h.1,h.2.trans (min_le_right _ _)⟩]
        ring
    · rw [indicator_of_notMem (s := Ioc (0 : ℝ) s) h₁,indicator_of_notMem (s := Ioc (0 : ℝ) (min (s : ℝ) t)) fun h => h₁ ⟨h.1,h.2.trans (min_le_left _ _)⟩]
      ring
  change efficient l₀ M (leastVector l₀ M 0 (before s)) (leastVector l₀ M 0 (before t))+∫ x, l₀ x*(before s x*(before t x/M.zero x)) ∂unit = _
  congr 1
  simp only [e₁]
  rw [unit,setIntegral_indicator measurableSet_Ioc,inter_eq_self_of_subset_right (Ioc_subset_Ioc_right ((min_le_left _ _).trans s.2.2))]

omit [FiniteDimensional ℝ V] in
/-- The covariance of a linear function and any index has only the term with the efficient information. -/
theorem covariance_linear_eq (i : Fin k) (t : Point k) :
    covariance l₀ M (functionalAt l₀ M e (linear i)) (functionalAt l₀ M e t) =
      efficient l₀ M (leastVector l₀ M (e i) fun _ => 0) (functionalAt l₀ M e t).2.2 := by
  change _+∫ x, l₀ x*(0*((functionalAt l₀ M e t).2.1 x/M.zero x)) ∂unit = _
  simp only [zero_mul,mul_zero,integral_zero,add_zero]
  rfl

end NonparametricBayes.CoxPoint
end
