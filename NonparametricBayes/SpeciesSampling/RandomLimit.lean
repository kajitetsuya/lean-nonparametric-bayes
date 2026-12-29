/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.SpeciesSampling.DataPaths
import NonparametricBayes.SpeciesSampling.WeakTools
import NonparametricBayes.SpeciesSampling.PosteriorBridge
import EmpiricalProcess.Weak.Prohorov
import EmpiricalProcess.Weak.BoundedFunctionsMeasurable
import EmpiricalProcess.Weak.ConditionalCriteriaEuclidean
import EmpiricalProcess.Weak.NoAlmostUniformRepresentation

/-! # Weak limits of random laws of processes
Used for Franssen and van der Vaart (2022), Theorem 1. The laws of a sequence of processes depend on random data. If the finite-dimensional laws converge in probability and the oscillation is small in probability, then the processes have a tight limit in probability. The bounded Lipschitz distance is used with outer expectations, and no measurability of the processes as maps into the space of bounded functions is assumed.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonparametricBayes.RandomLimit
open EmpiricalProcess.CubeRoot

variable {T : Type*}

/-- Finite approximations of an index set. The relation `near m` becomes stronger as `m` grows, and every index is near to one of finitely many points. -/
structure Nets (T : Type*) where
  size : ℕ → ℕ
  point : ∀ m, Fin (size m) → T
  place : ∀ m, T → Fin (size m)
  near : ℕ → T → T → Prop
  anti : ∀ {m m'}, m ≤ m' → ∀ {t u}, near m' t u → near m t u
  close : ∀ m t, near m t (point m (place m t))

/-- The functions with a large difference for near indices. -/
def Nets.osc (N : Nets T) (m : ℕ) (ε : ℝ) : Set (LInf T) := {z | ∃ t u, N.near m t u ∧ ε < abs (z t-z u)}

theorem Nets.osc_anti (N : Nets T) {m m' : ℕ} (h : m ≤ m') (ε : ℝ) : N.osc m' ε ⊆ N.osc m ε := by
  rintro z ⟨t,u,h₁,h₂⟩
  exact ⟨t,u,N.anti h h₁,h₂⟩

theorem continuous_value (t : T) : Continuous fun z : LInf T => z t :=
  (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp (continuous_coordVec fun _ : Fin 1 => t)

theorem Nets.osc_open (N : Nets T) (m : ℕ) (ε : ℝ) : IsOpen (N.osc m ε) := by
  have h : N.osc m ε = ⋃ t, ⋃ u, ⋃ _ : N.near m t u, {z | ε < abs (z t-z u)} := by
    ext z
    simp [Nets.osc]
  rw [h]
  exact isOpen_iUnion fun t => isOpen_iUnion fun u => isOpen_iUnion fun _ => isOpen_lt continuous_const ((continuous_value t).sub (continuous_value u)).abs

/-- The function with finitely many values. -/
def spread {k : ℕ} (e : T → Fin k) (v : EuclideanSpace ℝ (Fin k)) : LInf T := toLInf fun t => v (e t)

theorem spread_apply {k : ℕ} (e : T → Fin k) (v : EuclideanSpace ℝ (Fin k)) (t : T) : spread e v t = v (e t) :=
  toLInf_apply (((finite_range fun j => ‖v j‖).subset (by rintro _ ⟨t,rfl⟩; exact ⟨e t,rfl⟩)).bddAbove) t

theorem dist_le_of {x y : LInf T} {C : ℝ} (hC : 0 ≤ C) (h : ∀ t, abs (x t-y t) ≤ C) : dist x y ≤ C := by
  rw [dist_eq_norm]
  refine lp.norm_le_of_forall_le hC fun t => ?_
  rw [FunLike.coe_sub,Pi.sub_apply]
  exact h t

theorem lipschitzWith_spread {k : ℕ} (e : T → Fin k) : LipschitzWith 1 (spread e) := by
  refine LipschitzWith.of_dist_le_mul fun v w => ?_
  rw [NNReal.coe_one,one_mul]
  refine dist_le_of dist_nonneg fun t => ?_
  rw [spread_apply,spread_apply,dist_eq_norm]
  exact PiLp.norm_apply_le (v-w) (e t)

theorem mem_BL1_euclideanSpace {k : ℕ} (e : T → Fin k) {g : LInf T → ℝ} (hg : g ∈ BL1 (LInf T)) :
    (fun v => g (spread e v)) ∈ BL1 (EuclideanSpace ℝ (Fin k)) :=
  ⟨fun v => hg.1 _,
      LipschitzWith.of_dist_le_mul fun v w => (hg.2.dist_le_mul _ _).trans
        (mul_le_mul_of_nonneg_left (by simpa using (lipschitzWith_spread e).dist_le_mul v w)
          (NNReal.coe_nonneg _))⟩

/-- Two maps that are close with large probability have close outer expectations. -/
theorem outerExp_sub_outerExp_le {Θ D : Type*} [MeasurableSpace Θ] [PseudoMetricSpace D]
    {μ : Measure Θ} [IsProbabilityMeasure μ] {x y : Θ → D} {g : D → ℝ} (hg : g ∈ BL1 D) {ε η : ℝ}
      (hε : 0 ≤ ε) (hη : 0 ≤ η) (h : μ {θ | ε < dist (x θ) (y θ)} ≤ ENNReal.ofReal η) :
    outerExp μ (fun θ => g (x θ))-outerExp μ (fun θ => g (y θ)) ≤ ε+2*η := by
  let A := {θ | ε < dist (x θ) (y θ)}
  have h₁ (z : Θ → D) : IsBoundedMap fun θ => g (z θ) := ⟨1,fun θ => hg.1 _⟩
  have h₂ : IsBoundedMap (A.indicator fun _ => (1 : ℝ)) := ⟨1,fun θ => by by_cases hθ : θ ∈ A <;> simp [hθ]⟩
  have h₃ : IsBoundedMap fun θ => 2*A.indicator (fun _ => (1 : ℝ)) θ := ⟨2,fun θ => by by_cases hθ : θ ∈ A <;> simp [hθ]⟩
  have h₄ : IsBoundedMap fun θ => g (y θ)+ε := (h₁ y).add_const ε
  have h₅ : (fun θ => g (x θ)) ≤ fun θ => (g (y θ)+ε)+2*A.indicator (fun _ => (1 : ℝ)) θ := by
    intro θ
    by_cases hθ : θ ∈ A
    · have a₁ := abs_le.mp (hg.1 (x θ))
      have a₂ := abs_le.mp (hg.1 (y θ))
      simp only [indicator_of_mem hθ]
      linarith [a₁.2,a₂.1]
    · have a₁ := (le_abs_self _).trans (BL1.abs_sub_le hg (x θ) (y θ))
      have a₂ : dist (x θ) (y θ) ≤ ε := not_lt.mp hθ
      simp only [indicator_of_notMem hθ]
      linarith
  have h₆ := (outerExp_mono (μ := μ) (h₁ x) (h₄.add h₃) h₅).trans (outerExp_add_le h₄ h₃)
  rw [outerExp_add_const (h₁ y),outerExp_const_mul h₂ two_pos,outerExp_indicator] at h₆
  have h₇ : (μ A).toReal ≤ η := ENNReal.toReal_le_of_le_ofReal hη h
  linarith

section Bound
variable {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ} [IsProbabilityMeasure μ] {k : ℕ} {c : Fin k → T} {e : T → Fin k}

theorem measurable_spread_bl {g : LInf T → ℝ} (hg : g ∈ BL1 (LInf T)) : Measurable fun v :
    EuclideanSpace ℝ (Fin k) => g (spread e v) :=
      (mem_BL1_euclideanSpace e hg).2.continuous.measurable

/-- The outer expectation of a process is close to an integral over finitely many values. -/
theorem abs_outerExp_le {x : Θ → LInf T} (hx : AEMeasurable (fun θ => coordVec c (x θ)) μ) {ε η : ℝ}
    (hε : 0 ≤ ε) (hη : 0 ≤ η) (h : μ {θ | ∃ t, ε < abs (x θ t-x θ (c (e t)))} ≤ ENNReal.ofReal η)
      {g : LInf T → ℝ} (hg : g ∈ BL1 (LInf T)) :
    abs (outerExp μ (fun θ => g (x θ))-∫ v, g (spread e v) ∂μ.map fun θ => coordVec c (x θ)) ≤ ε+2*η := by
  have hb (z : Θ → LInf T) : IsBoundedMap fun θ => g (z θ) := ⟨1,fun θ => hg.1 _⟩
  have h₁ : outerExp μ (fun θ => g (spread e (coordVec c (x θ)))) = ∫ v, g (spread e v) ∂μ.map fun θ => coordVec c (x θ) := by
    have hm := (measurable_spread_bl (e := e) hg).comp hx.measurable_mk
    have h₂ : outerExp μ (fun θ => g (spread e (coordVec c (x θ)))) = outerExp μ (fun θ => g (spread e (hx.mk _ θ))) :=
      outerExp_congr_of_eq_off_null (hb _) (hb _) (N := {θ | coordVec c (x θ) = hx.mk _ θ}ᶜ) hx.ae_eq_mk fun θ hθ => by
        have h₃ : coordVec c (x θ) = hx.mk _ θ := not_not.mp hθ
        rw [h₃]
    rw [h₂,outerExp_eq_integral (hb _) hm,integral_map hx (measurable_spread_bl hg).aestronglyMeasurable]
    exact integral_congr_ae (hx.ae_eq_mk.mono fun θ hθ => congrArg (fun v => g (spread e v)) hθ.symm)
  have h₂ : μ {θ | ε < dist (x θ) (spread e (coordVec c (x θ)))} ≤ ENNReal.ofReal η := by
    refine (measure_mono fun θ hθ => ?_).trans h
    by_contra hc
    have h₃ : ∀ t, abs (x θ t-x θ (c (e t))) ≤ ε := fun t => not_lt.mp fun h₄ => hc ⟨t,h₄⟩
    refine (not_lt.mpr (dist_le_of hε fun t => ?_)) hθ
    rw [spread_apply]
    exact h₃ t
  have h₃ := outerExp_sub_outerExp_le hg hε hη h₂
  have h₄ :=
      outerExp_sub_outerExp_le (x := fun θ => spread e (coordVec c (x θ))) (y := x) hg hε hη
        (by simpa only [dist_comm] using h₂)
  rw [h₁] at h₃ h₄
  rw [abs_le]
  constructor <;> linarith

end Bound

variable {Θ : Type*} [MeasurableSpace Θ] {N : Nets T}

/-- The distance of the laws of finitely many values. -/
def valueGap (N : Nets T) (m : ℕ) (μ : Measure Θ) (x : Θ → LInf T) (W : Measure (LInf T)) : ℝ :=
  dBL (μ.map fun θ => coordVec (N.point m) (x θ)) (W.map (coordVec (N.point m)))

/-- The bounded Lipschitz distance to the limit for one law. -/
theorem distance_le {μ : ℕ → Measure Θ} [∀ n, IsProbabilityMeasure (μ n)] {x : ℕ → Θ → LInf T} {W : Measure (LInf T)} [IsProbabilityMeasure W] {n m : ℕ} (hx : ∀ t, AEMeasurable (fun θ => x n θ t) (μ n)) {ε η : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (h₁ : μ n (x n ⁻¹' N.osc m ε) ≤ ENNReal.ofReal η) (h₂ : W (N.osc m ε) ≤ ENNReal.ofReal η) : supBL1 μ x W n ≤ valueGap N m (μ n) (x n) W+2*(ε+2*η) := by
  have hc : Measurable (coordVec (N.point m)) := (continuous_coordVec _).measurable
  have hy : AEMeasurable (fun θ => coordVec (N.point m) (x n θ)) (μ n) := (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (AEMeasurable.of_eval fun j => hx _)
  have : IsProbabilityMeasure ((μ n).map fun θ => coordVec (N.point m) (x n θ)) := (Measure.isProbabilityMeasure_map_iff hy).mpr inferInstance
  have : IsProbabilityMeasure (W.map (coordVec (N.point m))) := (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).mpr inferInstance
  have hd : 0 ≤ valueGap N m (μ n) (x n) W := dBL_nonneg _ _
  refine Real.iSup_le (fun g => ?_) (by positivity)
  have h₃ :=
      abs_outerExp_le (e := N.place m) hy hε hη
        ((measure_mono fun θ hθ => by obtain ⟨t,ht⟩ := hθ; exact ⟨t,_,N.close m t,ht⟩).trans h₁) g.2
  have h₄ :=
      abs_outerExp_le (μ := W) (x := id) (c := N.point m) (e := N.place m) hc.aemeasurable hε hη
        ((measure_mono fun z hz => by obtain ⟨t,ht⟩ := hz; exact ⟨t,_,N.close m t,ht⟩).trans h₂) g.2
  have h₅ : outerExp W (fun z => (g : LInf T → ℝ) (id z)) = ∫ z, (g : LInf T → ℝ) z ∂W := outerExp_eq_integral ⟨1,fun z => g.2.1 z⟩ g.2.2.continuous.measurable
  have h₆ :=
      abs_integral_sub_le_dBL (μ := (μ n).map fun θ => coordVec (N.point m) (x n θ))
        (ν := W.map (coordVec (N.point m))) (mem_BL1_euclideanSpace (N.place m) g.2)
  rw [h₅] at h₄
  change abs _ ≤ valueGap N m (μ n) (x n) W at h₆
  change abs (_-∫ v, (g : LInf T → ℝ) (spread (N.place m) v) ∂W.map (coordVec (N.point m))) ≤ _ at h₄
  rw [abs_le] at h₃ h₄ h₆ ⊢
  constructor <;> linarith [h₃.1,h₃.2,h₄.1,h₄.2,h₆.1,h₆.2]

/-- The properties of the limit. -/
structure IsLimit (N : Nets T) (Γ : ∀ m, Measure (EuclideanSpace ℝ (Fin (N.size m)))) (W : Measure (LInf T)) : Prop where
  prob : IsProbabilityMeasure W
  tight : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1-ε) ≤ W K
  values : ∀ m, W.map (coordVec (N.point m)) = Γ m
  small : ∀ ε κ : ℝ, 0 < ε → 0 < κ → ∃ m, W (N.osc m ε) ≤ ENNReal.ofReal κ

variable {Γ : ∀ m, Measure (EuclideanSpace ℝ (Fin (N.size m)))} {W : Measure (LInf T)}

/-- The limit along one sequence of laws. -/
theorem IsLimit.weakConv_path (hW : IsLimit N Γ W) {μ : ℕ → Measure Θ}
    [∀ n, IsProbabilityMeasure (μ n)] {x : ℕ → Θ → LInf T}
      (hx : ∀ᶠ n in atTop, ∀ t, AEMeasurable (fun θ => x n θ t) (μ n))
    (h₁ : ∀ m, Tendsto (fun n => dBL ((μ n).map fun θ => coordVec (N.point m) (x n θ)) (Γ m)) atTop (𝓝 0)) (h₂ : ∀ ε κ : ℝ, 0 < ε → 0 < κ → ∃ m, ∀ᶠ n in atTop, μ n (x n ⁻¹' N.osc m ε) ≤ ENNReal.ofReal κ) :
    WeakConv μ x atTop W := by
  have := hW.prob
  refine weakConv_of_tendsto_supBL1 (Metric.tendsto_nhds.mpr fun ε hε => ?_)
  obtain ⟨m,hm⟩ := h₂ (ε/16) (ε/16) (by positivity) (by positivity)
  obtain ⟨m',hm'⟩ := hW.small (ε/16) (ε/16) (by positivity) (by positivity)
  filter_upwards [hm,(h₁ (max m m')).eventually (gt_mem_nhds (half_pos hε)),hx] with n h₃ h₄ h₅
  have h₆ := distance_le (N := N) (W := W) (m := max m m') h₅ (by positivity) (by positivity) ((measure_mono (preimage_mono (N.osc_anti (le_max_left _ _) _))).trans h₃) ((measure_mono (N.osc_anti (le_max_right _ _) _)).trans hm')
  unfold valueGap at h₆
  rw [hW.values] at h₆
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (supBL1_nonneg n)]
  linarith

/-- The limit in probability for random laws. -/
theorem IsLimit.tendsto_measure_setOf_lt_supBL1 (hW : IsLimit N Γ W) {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} {p : ℕ → Ω → Measure Θ} [∀ n ω, IsProbabilityMeasure (p n ω)]
      {x : ℕ → Ω → Θ → LInf T}
        (hx : ∀ᶠ n in atTop, ∀ ω t, AEMeasurable (fun θ => x n ω θ t) (p n ω))
    (h₁ : ∀ m, ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Q {ω | ε < dBL ((p n ω).map fun θ => coordVec (N.point m) (x n ω θ)) (Γ m)}) atTop (𝓝 0))
    (h₂ : ∀ ε κ : ℝ, 0 < ε → 0 < κ → ∃ m, ∀ᶠ n in atTop, Q {ω | ENNReal.ofReal κ < p n ω (x n ω ⁻¹' N.osc m ε)} ≤ ENNReal.ofReal κ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => Q {ω | ε < supBL1 (fun n => p n ω) (fun n => x n ω) W n}) atTop (𝓝 0) := by
  have := hW.prob
  refine ENNReal.tendsto_nhds_zero.mpr fun η hη => ?_
  obtain ⟨r,hr,hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (ENNReal.half_pos hη.ne')
  let κ := min (ε/16) (r : ℝ)
  have hκ : 0 < κ := lt_min (by positivity) (by exact_mod_cast hr)
  have hκ' : ENNReal.ofReal κ ≤ η/2 := (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans (by rw [ENNReal.ofReal_coe_nnreal]; exact hr'.le)
  obtain ⟨m,hm⟩ := h₂ (ε/16) κ (by positivity) hκ
  obtain ⟨m',hm'⟩ := hW.small (ε/16) κ (by positivity) hκ
  filter_upwards [hm,(h₁ (max m m') (ε/2) (half_pos hε)).eventually (ge_mem_nhds (ENNReal.half_pos hη.ne')),hx] with n h₃ h₄ h₅
  refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans ((add_le_add (h₃.trans hκ') h₄).trans_eq (ENNReal.add_halves η)))
  by_contra hc
  rw [mem_union,not_or] at hc
  have h₇ : p n ω (x n ω ⁻¹' N.osc m (ε/16)) ≤ ENNReal.ofReal κ := not_lt.mp hc.1
  have h₈ : dBL ((p n ω).map fun θ => coordVec (N.point (max m m')) (x n ω θ)) (Γ (max m m')) ≤ ε/2 := not_lt.mp hc.2
  have h₆ := distance_le (N := N) (μ := fun n => p n ω) (x := fun n => x n ω) (W := W) (m := max m m') (h₅ ω) (by positivity) hκ.le ((measure_mono (preimage_mono (N.osc_anti (le_max_left _ _) _))).trans h₇) ((measure_mono (N.osc_anti (le_max_right _ _) _)).trans hm')
  unfold valueGap at h₆
  rw [hW.values] at h₆
  have h₉ : ε < supBL1 (fun n => p n ω) (fun n => x n ω) W n := hω
  have : κ ≤ ε/16 := min_le_left _ _
  linarith

/-- A tight limit along one sequence of laws and one ultrafilter. -/
theorem exists_limit_path {μ : ℕ → Measure Θ} [∀ n, IsProbabilityMeasure (μ n)] {x : ℕ → Θ → LInf T} (hx : ∀ n t, AEMeasurable (fun θ => x n θ t) (μ n)) (hΓ : ∀ m, IsProbabilityMeasure (Γ m))
    (h₁ : ∀ m, Tendsto (fun n => dBL ((μ n).map fun θ => coordVec (N.point m) (x n θ)) (Γ m)) atTop (𝓝 0)) (h₂ : ∀ ε κ : ℝ, 0 < ε → 0 < κ → ∃ m, ∀ᶠ n in atTop, μ n (x n ⁻¹' N.osc m ε) ≤ ENNReal.ofReal κ) :
    ∃ W : Measure (LInf T), IsLimit N Γ W := by
  have hy (n m : ℕ) : AEMeasurable (fun θ => coordVec (N.point m) (x n θ)) (μ n) := (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (AEMeasurable.of_eval fun j => hx n _)
  have hp (n m : ℕ) : IsProbabilityMeasure ((μ n).map fun θ => coordVec (N.point m) (x n θ)) := (Measure.isProbabilityMeasure_map_iff (hy n m)).mpr inferInstance
  have hb (n : ℕ) (g : LInf T → ℝ) (C : ℝ) (hg : ∀ z, abs (g z) ≤ C) : IsBoundedMap fun θ => g (x n θ) := ⟨C,fun θ => hg _⟩
  have h₃ (m : ℕ) : Tendsto (β := ProbabilityMeasure (EuclideanSpace ℝ (Fin (N.size m)))) (fun n => ⟨_,hp n m⟩) atTop (𝓝 ⟨Γ m,hΓ m⟩) :=
    (tendsto_iff_tendsto_dBL_of_isSeparable (S := univ) (TopologicalSpace.IsSeparable.of_separableSpace _) (by simp)).mpr (h₁ m)
  have h₄ (m : ℕ) : WeakConv μ (fun n θ => coordVec (N.point m) (x n θ)) atTop (Γ m) := by
    intro g
    have h₅ := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (h₃ m) g
    refine h₅.congr fun n => ?_
    change ∫ v, g v ∂((μ n).map fun θ => coordVec (N.point m) (x n θ)) = _
    have h₆ : outerExp (μ n) (fun θ => g (coordVec (N.point m) (x n θ))) = outerExp (μ n) (fun θ => g ((hy n m).mk _ θ)) :=
      outerExp_congr_of_eq_off_null (isBoundedMap_comp g _) (isBoundedMap_comp g _) (N := {θ | coordVec (N.point m) (x n θ) = (hy n m).mk _ θ}ᶜ) (hy n m).ae_eq_mk fun θ hθ => congrArg g (not_not.mp hθ)
    rw [h₆,outerExp_eq_integral (isBoundedMap_comp g _) (g.continuous.measurable.comp (hy n m).measurable_mk),integral_map (hy n m) g.continuous.aestronglyMeasurable]
    exact integral_congr_ae ((hy n m).ae_eq_mk.mono fun θ hθ => congrArg g hθ)
  have h₅ (t : T) : AsymptoticallyTight μ (fun n θ => x n θ t) atTop := by
    intro ε hε
    obtain ⟨m,hm⟩ := h₂ 1 (ε/2) one_pos (half_pos hε)
    let j := N.place m t
    have hc : Continuous fun v : EuclideanSpace ℝ (Fin (N.size m)) => v j := PiLp.continuous_apply 2 _ j
    have h₆ : Tendsto (fun R : ℕ => Γ m {v | (R : ℝ) ≤ abs (v j)}) atTop (𝓝 0) := by
      have h₇ : (⋂ R : ℕ, {v : EuclideanSpace ℝ (Fin (N.size m)) | (R : ℝ) ≤ abs (v j)}) = ∅ := by
        refine eq_empty_of_forall_notMem fun v hv => ?_
        obtain ⟨R,hR⟩ := exists_nat_gt (abs (v j))
        exact (hR.trans_le (mem_iInter.mp hv R)).false
      have h₈ := tendsto_measure_iInter_atTop (μ := Γ m) (s := fun R : ℕ => {v : EuclideanSpace ℝ (Fin (N.size m)) | (R : ℝ) ≤ abs (v j)}) (fun R => (isClosed_le continuous_const hc.abs).measurableSet.nullMeasurableSet)
        (fun R R' h v (hv : (R' : ℝ) ≤ abs (v j)) => show (R : ℝ) ≤ abs (v j) from (Nat.cast_le.mpr h).trans hv) ⟨0,measure_ne_top _ _⟩
      rwa [h₇,measure_empty] at h₈
    obtain ⟨R,hR⟩ := (h₆.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hε)))).exists
    refine ⟨Metric.closedBall 0 (R+1),isCompact_closedBall _ _,fun δ hδ => ?_⟩
    have h₉ := eventually_lt_of_limsup_lt (((h₄ m).limsup_measure_le_of_isClosed (isClosed_le continuous_const hc.abs)).trans_lt hR)
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hm,h₉] with n k₁ k₂
    refine (measure_mono fun θ hθ => ?_).trans ((measure_union_le _ _).trans ((add_le_add k₁ k₂.le).trans_eq (by rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_halves])))
    by_contra hc'
    rw [mem_union,not_or] at hc'
    have k₃ : abs (x n θ t-x n θ (N.point m j)) ≤ 1 := not_lt.mp fun h => hc'.1 ⟨t,_,N.close m t,h⟩
    have k₄ : abs (x n θ (N.point m j)) < R := not_le.mp hc'.2
    refine hθ (Metric.self_subset_thickening hδ _ ?_)
    rw [mem_closedBall_zero_iff,Real.norm_eq_abs]
    have k₅ := abs_add_le (x n θ t-x n θ (N.point m j)) (x n θ (N.point m j))
    rw [sub_add_cancel] at k₅
    linarith
  have h₆ : AsymptoticallyTight μ x atTop := by
    refine asymptoticallyTight_of_partition h₅ fun ε η hε hη => ?_
    obtain ⟨m,hm⟩ := h₂ (ε/2) (η/2) (half_pos hε) (half_pos hη)
    refine ⟨N.size m,fun j => {t | N.place m t = j},fun t => ⟨_,rfl⟩,lt_of_le_of_lt (limsup_le_of_le (by isBoundedDefault) (hm.mono fun n hn => (measure_mono ?_).trans hn)) ((ENNReal.ofReal_lt_ofReal_iff hη).mpr (half_lt_self hη))⟩
    rintro θ ⟨j,t,ht,u,hu,h⟩
    have ht' : N.place m t = j := ht
    have hu' : N.place m u = j := hu
    by_contra hc
    have k₁ (t : T) : abs (x n θ t-x n θ (N.point m (N.place m t))) ≤ ε/2 := not_lt.mp fun h => hc ⟨t,_,N.close m t,h⟩
    have k₂ := k₁ t
    have k₃ := k₁ u
    rw [ht'] at k₂
    rw [hu',abs_sub_comm] at k₃
    have k₄ := abs_sub_le (x n θ t) (x n θ (N.point m j)) (x n θ u)
    linarith
  have h₇ : AsymptoticallyMeasurable μ x atTop := by
    refine asymptoticallyMeasurable_of_coord h₆ fun t g => ?_
    refine tendsto_const_nhds.congr fun n => ?_
    have h₈ (g : BoundedContinuousFunction ℝ ℝ) : outerExp (μ n) (fun θ => g (x n θ t)) = ∫ θ, g (x n θ t) ∂μ n := by
      have h₉ : outerExp (μ n) (fun θ => g (x n θ t)) = outerExp (μ n) (fun θ => g ((hx n t).mk _ θ)) :=
        outerExp_congr_of_eq_off_null (isBoundedMap_comp g _) (isBoundedMap_comp g _) (N := {θ | x n θ t = (hx n t).mk _ θ}ᶜ) (hx n t).ae_eq_mk fun θ hθ => congrArg g (not_not.mp hθ)
      rw [h₉,outerExp_eq_integral (isBoundedMap_comp g _) (g.continuous.measurable.comp (hx n t).measurable_mk)]
      exact integral_congr_ae ((hx n t).ae_eq_mk.mono fun θ hθ => congrArg g hθ.symm)
    have h₉ := h₈ (-g)
    simp only [FunLike.coe_neg,Pi.neg_apply,integral_neg] at h₉
    unfold innerExp
    rw [h₉,h₈ g,neg_neg,sub_self]
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨W,hW,hK,hc⟩ := exists_weakConv_of_ultrafilter h₆ h₇ U hU
  refine ⟨W,hW,hK,fun m => ?_,fun ε κ hε hκ => ?_⟩
  · have hm : Measurable (coordVec (N.point m)) := (continuous_coordVec _).measurable
    have : IsProbabilityMeasure (W.map (coordVec (N.point m))) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
    have := hΓ m
    exact (hc.map (continuous_coordVec _)).unique fun g => (h₄ m g).mono_left hU
  · obtain ⟨m,hm⟩ := h₂ ε κ hε hκ
    refine ⟨m,(hc.le_liminf_one_sub_measure_of_isOpen (N.osc_open m ε)).trans ?_⟩
    refine liminf_le_of_frequently_le (Eventually.frequently ((hm.filter_mono hU).mono fun n hn => ?_)) (by isBoundedDefault)
    refine le_trans ?_ hn
    rw [tsub_le_iff_right]
    have h₈ := measure_union_le (μ := μ n) (x n ⁻¹' N.osc m ε) {θ | x n θ ∉ N.osc m ε}
    have h₉ : x n ⁻¹' N.osc m ε ∪ {θ | x n θ ∉ N.osc m ε} = univ := union_compl_self _
    rwa [h₉,measure_univ] at h₈

/-- A tight limit exists for random laws. The conditions hold in probability. -/
theorem exists_limit {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {p : ℕ → Ω → Measure Θ} [∀ n ω, IsProbabilityMeasure (p n ω)] {x : ℕ → Ω → Θ → LInf T} (hx : ∀ n ω t, AEMeasurable (fun θ => x n ω θ t) (p n ω)) (hΓ : ∀ m, IsProbabilityMeasure (Γ m))
    (h₁ : ∀ m, ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Q {ω | ε < dBL ((p n ω).map fun θ => coordVec (N.point m) (x n ω θ)) (Γ m)}) atTop (𝓝 0))
    (h₂ : ∀ ε κ : ℝ, 0 < ε → 0 < κ → ∃ m, ∀ᶠ n in atTop, Q {ω | ENNReal.ofReal κ < p n ω (x n ω ⁻¹' N.osc m ε)} ≤ ENNReal.ofReal κ) :
    ∃ W : Measure (LInf T), IsLimit N Γ W := by
  obtain ⟨η,hη,hs⟩ := ENNReal.exists_pos_sum_of_countable one_ne_zero (ℕ ⊕ ℕ × ℕ)
  let κ (i : ℕ) : ℝ := min (1/((i : ℝ)+1)) (η (Sum.inl i))
  have hκ (i : ℕ) : 0 < κ i := lt_min (by positivity) (by exact_mod_cast hη _)
  choose m hm using fun i : ℕ => h₂ (1/((i : ℝ)+1)) (κ i) (by positivity) (hκ i)
  let bad : ℕ ⊕ ℕ × ℕ → ℕ → Set Ω := Sum.elim (fun i n => {ω | ENNReal.ofReal (κ i) < p n ω (x n ω ⁻¹' N.osc (m i) (1/((i : ℝ)+1)))}) fun q n => {ω | 1/((q.2 : ℝ)+1) < dBL ((p n ω).map fun θ => coordVec (N.point q.1) (x n ω θ)) (Γ q.1)}
  obtain ⟨ω,hω⟩ :=
      DataPaths.exists_forall_eventually_notMem (Q := Q) (bad := bad) (η := fun j => (η j : ℝ≥0∞))
        hs fun j => by
    rcases j with i | q
    · refine (hm i).mono fun n hn => hn.trans ?_
      refine (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_eq ENNReal.ofReal_coe_nnreal
    · exact (h₁ q.1 (1/((q.2 : ℝ)+1)) (by positivity)).eventually (ge_mem_nhds (by exact_mod_cast hη _))
  refine exists_limit_path (μ := fun n => p n (ω n)) (x := fun n => x n (ω n)) (fun n t => hx n _ t) hΓ (fun m => ?_) fun ε κ' hε hκ' => ?_
  · refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨l,hl⟩ := exists_nat_one_div_lt hε
    refine (hω (Sum.inr (m,l))).mono fun n hn => ?_
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (dBL_nonneg _ _)]
    exact (not_lt.mp hn).trans_lt hl
  · obtain ⟨i,hi⟩ := exists_nat_one_div_lt (lt_min hε hκ')
    refine ⟨m i,(hω (Sum.inl i)).mono fun n hn => ?_⟩
    have h₃ : p n (ω n) (x n (ω n) ⁻¹' N.osc (m i) (1/((i : ℝ)+1))) ≤ ENNReal.ofReal (κ i) := not_lt.mp hn
    refine (measure_mono fun θ hθ => ?_).trans (h₃.trans (ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (hi.le.trans (min_le_right _ _)))))
    obtain ⟨t,u,k₁,k₂⟩ := hθ
    exact ⟨t,u,k₁,(hi.trans_le (min_le_left _ _)).trans k₂⟩

end NonparametricBayes.RandomLimit
end
