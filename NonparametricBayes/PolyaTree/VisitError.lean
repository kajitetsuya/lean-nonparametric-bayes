/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.LogLaw
public import NonparametricBayes.PolyaTree.RatioEnvelope

/-! # Simultaneous control of empirical conditional frequencies
GV (2017), Theorem 7.16, pp. 175–176. An arbitrary pair of
nested measurable events is allowed. Empty cells have zero noise.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]

theorem ae_tendsto_sample_average {f : X → ℝ} (hm : Measurable f) (hi : Integrable f P) :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => P),
      Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, f (x i))/n) atTop (𝓝 (∫ z, f z ∂P)) := by
  let μ := Measure.infinitePi (fun _ : ℕ => P)
  let F := fun i : ℕ => fun x : ℕ → X => f (x i)
  have h (i : ℕ) : MeasurePreserving (Function.eval i) μ P :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => P) i
  have hind : iIndepFun F μ :=
    iIndepFun_infinitePi (P := fun _ : ℕ => P) (X := fun _ => f) (fun _ => hm)
  have hf (i) : IdentDistrib (F i) f μ P := by
    refine ⟨(hm.comp (h i).measurable).aemeasurable,hm.aemeasurable,?_⟩
    change μ.map (f ∘ Function.eval i) = _
    rw [← Measure.map_map hm (h i).measurable,(h i).map_eq]
  have h0 := (h 0).integrable_comp_of_integrable hi
  rw [← (hf 0).integral_eq]
  exact strong_law_ae_real F h0 (fun _ _ hne => hind.indepFun hne)
    (fun i => (hf i).trans (hf 0).symm)

def visitError (A B : Set X) (t : ℝ) :=
  fun z => B.indicator (1 : X → ℝ) z - t * A.indicator (1 : X → ℝ) z

omit [MeasurableSpace X] in
theorem visitError_le {A B : Set X} (h : B ⊆ A) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (z : X) :
    |visitError A B t z| ≤ A.indicator (1 : X → ℝ) z := by
  by_cases hz : z ∈ B
  · simp only [visitError,indicator_of_mem hz,indicator_of_mem (h hz),Pi.one_apply,mul_one]
    exact abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩
  by_cases hu : z ∈ A
  · simp [visitError,hz,hu,abs_of_nonneg ht.1,ht.2]
  simp [visitError,hz,hu]

theorem integral_visitError_eq_zero {A B : Set X} (ha : MeasurableSet A) (hb : MeasurableSet B)
    {t : ℝ} (he : P.real B = P.real A*t) :
    (∫ z, visitError A B t z ∂P) = 0 := by
  unfold visitError
  have h (s : Set X) (hs : MeasurableSet s) : Integrable (s.indicator (1 : X → ℝ)) P :=
    (integrable_const _).indicator hs
  rw [integral_sub (h B hb) ((h A ha).const_mul _),integral_const_mul,
    integral_indicator_one ha,integral_indicator_one hb,he,mul_comm,sub_self]

theorem visitError_maximal_le {A B : Set X} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (h : B ⊆ A) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (he : P.real B = P.real A*t)
    {a : ℝ} (hp : 0 < a) :
    (∫⁻ x, ENNReal.ofReal (ratioEnvelope (visitError A B t) (A.indicator 1) a x)
        ∂Measure.infinitePi (fun _ : ℕ => P)) ≤ ENNReal.ofReal (2/a) := by
  have hm : Measurable (visitError A B t) :=
    (measurable_const.indicator hb).sub (measurable_const.mul (measurable_const.indicator ha))
  exact ratioEnvelope_mean_le (visitError_le h ht) (fun z => by
    by_cases hz : z ∈ A <;> simp [hz]) hm (measurable_const.indicator ha)
      (integral_visitError_eq_zero ha hb he) hp

theorem visitError_tendsto {A B : Set X} (ha : MeasurableSet A) (hb : MeasurableSet B)
    {t : ℝ} (he : P.real B = P.real A*t) (hp : 0 < P.real A) (a : ℝ) :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => P),
      Tendsto (fun n : ℕ => regularizedAverage (visitError A B t) (A.indicator 1) a n x)
        atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => 1/(2*a+∑ i ∈ Finset.range n, A.indicator 1 (x i))) atTop (𝓝 0) := by
  have hm : Measurable (visitError A B t) :=
    (measurable_const.indicator hb).sub (measurable_const.mul (measurable_const.indicator ha))
  have h (s : Set X) (hs : MeasurableSet s) : Integrable (s.indicator (1 : X → ℝ)) P :=
    (integrable_const _).indicator hs
  have ht1 := ae_tendsto_sample_average hm ((h B hb).sub ((h A ha).const_mul t))
  have ht2 :=
      ae_tendsto_sample_average
        (show Measurable (A.indicator (1 : X → ℝ)) from measurable_const.indicator ha) (h A ha)
  rw [integral_visitError_eq_zero ha hb he] at ht1
  rw [integral_indicator_one ha] at ht2
  filter_upwards [ht1,ht2] with x hx hy
  have hd := ((tendsto_const_nhds (x := 2*a)).div_atTop tendsto_natCast_atTop_atTop).add hy
  simp only [zero_add,← add_div] at hd
  have hu := hx.div hd hp.ne'
  have hv := ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop).div hd hp.ne'
  rw [zero_div] at hu hv
  have hn : ∀ᶠ n : ℕ in atTop, (n:ℝ) ≠ 0 :=
    (eventually_gt_atTop 0).mono fun _ h' => by positivity
  constructor
  · refine hu.congr' ?_
    filter_upwards [hn] with n hn' using div_div_div_cancel_right₀ hn' _ _
  refine hv.congr' ?_
  filter_upwards [hn] with n hn' using div_div_div_cancel_right₀ hn' _ _

end NonparametricBayes
