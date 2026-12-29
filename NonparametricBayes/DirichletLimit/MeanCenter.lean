/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.DirichletLimit.PosteriorCenter
import EmpiricalProcess.Statistics.BayesianBootstrap

/-! # Changing the centering of a conditional process limit
GV (2017), Theorem 12.2, pp. 364–365. For bounded classes the result
uses the actual posterior mean of each coordinate. The second process
is constructed by translating the given measurable first process.
-/
open EmpiricalProcess MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
namespace NonparametricBayes.DirichletDonsker
variable {X : Type*} [MeasurableSpace X] {F : Set (X → ℝ)}
    {α : Measure X} [IsFiniteMeasure α]
    {D : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D]

/-- Translating a measurable process by a fixed vector moves its
bounded Lipschitz law by at most the norm of that vector. -/
theorem dBL_map_sub_le_norm {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {T : Ω → E} (hT : Measurable T) (w : E) :
    dBL (P.map (fun z => T z - w)) (P.map T) ≤ ‖w‖ := by
  have he : (fun z => dist (T z - w) (T z)) = fun _ => ‖w‖ := by
    funext z
    rw [dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg]
  have hm : Measurable (fun z => T z - w) :=
    (show Continuous (fun z : E => z - w) from continuous_id.sub continuous_const).measurable.comp hT
  refine (dBL_map_le_integral_dist P (F := fun z => T z - w) hm hT ?_).trans_eq ?_
  · rw [he]
    exact integrable_const _
  · rw [he]
    simp

/-- A posterior-mean-centered process for one fixed sample, with a
deterministic finite-sample bound between the two conditional laws. -/
theorem posterior_center_exists {n : ℕ} (h : IsDirichletProcess α D)
    (x : Fin n → X) (i : Fin n)
    {Q : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure Q]
    (hq : IsDirichletProcess (α + ∑ j, Measure.dirac (x j)) Q)
    {B : ℝ} (hb : 0 ≤ B) (hB : ∀ f ∈ F, ∀ t, |f t| ≤ B) (hf : ∀ f ∈ F, Measurable f)
    {T : ProbabilityMeasure X → LInf F} (hm : Measurable T)
    (ht : ∀ p (f : F), (Real.sqrt n)⁻¹ * T p f =
      (∫ t, (f : X → ℝ) t ∂(p : Measure X)) - (n : ℝ)⁻¹ * ∑ j, (f : X → ℝ) (x j)) :
    ∃ S : ProbabilityMeasure X → LInf F, Measurable S ∧
      (∀ p (f : F), (Real.sqrt n)⁻¹ * S p f = (∫ t, (f : X → ℝ) t ∂(p : Measure X)) -
        ∫ q : ProbabilityMeasure X, ∫ t, (f : X → ℝ) t ∂(q : Measure X) ∂Q) ∧
      dBL (Q.map S) (Q.map T) ≤ Real.sqrt n * (2*B) * (α.real univ / (α.real univ + n)) := by
  let d := fun f : F => (∫ q : ProbabilityMeasure X, ∫ t, (f : X → ℝ) t ∂(q : Measure X) ∂Q) -
    (n : ℝ)⁻¹ * ∑ j, (f : X → ℝ) (x j)
  have hd (f : F) : |d f| ≤ 2*B * (α.real univ / (α.real univ + n)) := by
    simpa only [Fintype.card_fin, d] using h.center_le x i hq (hf _ f.2) (hB _ f.2)
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hr : 0 < Real.sqrt n := by positivity
  let C := Real.sqrt n * (2*B) * (α.real univ / (α.real univ + n))
  have hw (f : F) : ‖Real.sqrt n * d f‖ ≤ C := by
    unfold C
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hr, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hd f) hr.le
  let w : LInf F := ⟨fun f => Real.sqrt n * d f, memℓp_infty_iff.mpr
    ⟨C, by rintro _ ⟨f,rfl⟩; exact hw f⟩⟩
  have hsm : Measurable (fun p => T p - w) :=
    (show Continuous (fun z : LInf F => z - w) from continuous_id.sub continuous_const).measurable.comp hm
  refine ⟨_,hsm,?_, (dBL_map_sub_le_norm Q hm w).trans ?_⟩
  · intro p f
    change (Real.sqrt n)⁻¹ * (T p f - Real.sqrt n * d f) = _
    rw [mul_sub, ht, inv_mul_cancel_left₀ hr.ne']
    unfold d
    ring
  · have hc : 0 ≤ C := by
      have ha : 0 ≤ α.real univ := measureReal_nonneg
      unfold C
      positivity
    exact lp.norm_le_of_forall_le hc hw

/-- For any almost-sure conditional limit at the empirical centering,
construct measurable statistics at the posterior-mean centering with
the same conditional limit. The data law and arrays are arbitrary. -/
theorem exists_posterior_mean_of_empirical
    (h : IsDirichletProcess α D)
    (R : ∀ n, Kernel (Fin n → X) (ProbabilityMeasure X)) [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n (x : Fin n → X), IsDirichletProcess (α + ∑ j, Measure.dirac (x j)) (R n x))
    {B : ℝ} (hb : 0 ≤ B) (hB : ∀ f ∈ F, ∀ z, |f z| ≤ B) (hf : ∀ f ∈ F, Measurable f)
    (T : ∀ n, (Fin n → X) → ProbabilityMeasure X → LInf F)
    (hT : ∀ n x, Measurable (T n x))
    (ht : ∀ n : ℕ, 0 < n → ∀ x p (f : F), (Real.sqrt n)⁻¹ * T n x p f =
      (∫ t, (f : X → ℝ) t ∂(p : Measure X)) - (n : ℝ)⁻¹ * ∑ j, (f : X → ℝ) (x j))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (Z : ∀ n, Ω → Fin n → X)
    {ν : Measure (LInf F)} [IsProbabilityMeasure ν]
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ =>
      dBL ((R n (Z n ω)).map (T n (Z n ω))) ν) atTop (𝓝 0)) :
    ∃ S : ∀ n, (Fin n → X) → ProbabilityMeasure X → LInf F,
      (∀ n x, Measurable (S n x)) ∧
      (∀ n : ℕ, 0 < n → ∀ x p (f : F), (Real.sqrt n)⁻¹ * S n x p f =
        (∫ t, (f : X → ℝ) t ∂(p : Measure X)) -
        ∫ q : ProbabilityMeasure X, ∫ t, (f : X → ℝ) t ∂(q : Measure X) ∂R n x) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ =>
        dBL ((R n (Z n ω)).map (S n (Z n ω))) ν) atTop (𝓝 0) := by
  have hs (n : ℕ) (x : Fin n → X) : ∃ S : ProbabilityMeasure X → LInf F, Measurable S ∧
      (0 < n → (∀ p (f : F), (Real.sqrt n)⁻¹ * S p f =
        (∫ t, (f : X → ℝ) t ∂(p : Measure X)) -
        ∫ q : ProbabilityMeasure X, ∫ t, (f : X → ℝ) t ∂(q : Measure X) ∂R n x) ∧
      dBL ((R n x).map S) ((R n x).map (T n x)) ≤
        Real.sqrt n * (2*B) * (α.real univ / (α.real univ + n))) := by
    by_cases hn : 0 < n
    · obtain ⟨u,hu,hh⟩ := posterior_center_exists h x ⟨0,hn⟩ (hR n x)
        hb hB hf (hT n x) (ht n hn x)
      exact ⟨u,hu,fun _ => hh⟩
    exact ⟨T n x, hT n x, fun he => (hn he).elim⟩
  choose S hm hu using hs
  refine ⟨S,hm,fun n hn x => (hu n x hn).1, ?_⟩
  filter_upwards [hlim] with ω hω
  have he := (tendsto_beta_perturbation_const (a := α.real univ) measureReal_nonneg hb).add hω
  rw [add_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (.of_forall fun _ => dBL_nonneg _ _) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  let x := Z n ω
  have hp : IsProbabilityMeasure ((R n x).map (T n x)) :=
    ⟨by rw [Measure.map_apply (hT n x) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hq : IsProbabilityMeasure ((R n x).map (S n x)) :=
    ⟨by rw [Measure.map_apply (hm n x) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  exact (dBL_triangle ((R n x).map (S n x)) ((R n x).map (T n x)) ν).trans
    (add_le_add_left (hu n x hn).2 _)

end NonparametricBayes.DirichletDonsker
