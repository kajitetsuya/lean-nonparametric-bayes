/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.Stick
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Independent breaks
GV (2017), Lemma 3.4, p. 31. The full-allocation criterion separates
a break of mean one from the ordinary real log series. This distinction
is necessary since Real.log 0 is defined to be zero in Lean.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace NonparametricBayes

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {V : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure P] in
/-- Independent, possibly non-identically distributed, residual factors. -/
theorem integral_stickRemainder_eq_prod_range (hm : ∀ i, Measurable (V i)) (hi : iIndepFun V P)
    (n : ℕ) :
    (∫ ω, stickRemainder (fun i => V i ω) n ∂P) =
      ∏ i ∈ Finset.range n, ∫ ω, 1 - V i ω ∂P := by
  let U := fun i ω => 1 - V i ω
  have hU : iIndepFun U P := hi.comp (fun _ x => 1 - x) (fun _ => by fun_prop)
  let g := fun i : ↥(Finset.range n) => i.val
  have hh := (hU.precomp (show Function.Injective g from Subtype.val_injective)).integral_fun_prod_eq_prod_integral
    (fun i => (measurable_const.sub (hm (g i))).aestronglyMeasurable)
  refine Eq.trans (integral_congr_ae (.of_forall ?_)) (hh.trans ?_)
  · intro ω
    exact (Finset.prod_attach (Finset.range n) (fun i => 1 - V i ω)).symm
  · exact Finset.prod_attach (Finset.range n) (fun i => ∫ ω, 1 - V i ω ∂P)

/-- For nonnegative factors, distinguish a zero factor from divergence of
the finite real log sums. -/
theorem prod_tendsto_zero_iff_logs {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) :
    Tendsto (fun n => ∏ i ∈ Finset.range n, a i) atTop (𝓝 0) ↔
    (∃ i, a i = 0) ∨ Tendsto (fun n => ∑ i ∈ Finset.range n, Real.log (a i)) atTop atBot := by
  by_cases h : ∃ i, a i = 0
  · refine iff_of_true ?_ (.inl h)
    obtain ⟨i,hi⟩ := h
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with n hn
    exact (Finset.prod_eq_zero (Finset.mem_range.mpr hn) hi).symm
  rw [or_iff_right h]
  push Not at h
  have hp (n) : 0 < ∏ i ∈ Finset.range n, a i :=
    Finset.prod_pos (fun i _ => lt_of_le_of_ne (ha i) (h i).symm)
  have he (n : ℕ) : Real.log (∏ i ∈ Finset.range n, a i) =
      ∑ i ∈ Finset.range n, Real.log (a i) := Real.log_prod fun i _ => h i
  constructor
  · intro ht
    have hh := Real.tendsto_log_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨ht, .of_forall hp⟩)
    simpa only [Function.comp_def, he] using hh
  intro ht
  apply (Real.tendsto_exp_atBot.comp ht).congr
  intro n
  simp only [Function.comp_apply, ← he, Real.exp_log (hp n)]

theorem independent_stick_exhaustion_iff (hm : ∀ i, Measurable (V i)) (hi : iIndepFun V P)
    (hv : ∀ i, ∀ᵐ ω ∂P, V i ω ∈ Icc 0 1) :
    (∀ᵐ ω ∂P, HasSum (stickWeight (fun i => V i ω)) 1) ↔
    (∃ i, (∫ ω, 1 - V i ω ∂P) = 0) ∨
      Tendsto (fun n => ∑ i ∈ Finset.range n, Real.log (∫ ω, 1 - V i ω ∂P)) atTop atBot := by
  rw [stick_exhaustion_iff hm hv]
  simp only [integral_stickRemainder_eq_prod_range hm hi]
  exact prod_tendsto_zero_iff_logs fun i =>
    integral_nonneg_of_ae ((hv i).mono fun _ hw => sub_nonneg.mpr hw.2)

/-- Identical laws are unnecessary. A strict common upper bound on
the mean remaining fraction suffices. -/
theorem ae_hasSum_stickWeight_of_mean_bound (hm : ∀ i, Measurable (V i)) (hi : iIndepFun V P)
    (hv : ∀ i, ∀ᵐ ω ∂P, V i ω ∈ Icc 0 1) {r : ℝ} (hr : r < 1)
    (hb : ∀ i, (∫ ω, 1 - V i ω ∂P) ≤ r) :
    ∀ᵐ ω ∂P, HasSum (stickWeight (fun i => V i ω)) 1 := by
  have hn (i) : 0 ≤ (∫ ω, 1 - V i ω ∂P) :=
    integral_nonneg_of_ae ((hv i).mono fun _ hw => sub_nonneg.mpr hw.2)
  rw [stick_exhaustion_iff hm hv]
  simp only [integral_stickRemainder_eq_prod_range hm hi]
  apply squeeze_zero (fun n => Finset.prod_nonneg fun i _ => hn i) _
    (tendsto_pow_atTop_nhds_zero_of_lt_one ((hn 0).trans (hb 0)) hr)
  intro n
  simpa using Finset.prod_le_prod₀ (s := Finset.range n) (fun i _ => hn i) (fun i _ => hb i)

/-- IID breaks need only have a positive probability of a nonzero break. -/
theorem ae_hasSum_iid_stick_exhaustion (hm : ∀ i, Measurable (V i)) (hi : iIndepFun V P)
    (hv : ∀ i, ∀ᵐ ω ∂P, V i ω ∈ Icc 0 1) (he : ∀ i, P.map (V i) = P.map (V 0))
    (hp : 0 < P {ω | 0 < V 0 ω}) :
    ∀ᵐ ω ∂P, HasSum (stickWeight (fun i => V i ω)) 1 := by
  have h0 : Integrable (V 0) P := by
    apply Integrable.mono' (integrable_const (1 : ℝ)) (hm 0).aestronglyMeasurable
    filter_upwards [hv 0] with ω hw
    rw [Real.norm_of_nonneg hw.1]
    exact hw.2
  have hpos : 0 < ∫ ω, V 0 ω ∂P := by
    have hn : 0 ≤ᵐ[P] V 0 := (hv 0).mono fun _ hw => hw.1
    refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
    intro hz
    have hh := (integral_eq_zero_iff_of_nonneg_ae hn h0).mp hz.symm
    apply hp.ne'
    refine measure_mono_null ?_ (ae_iff.mp hh)
    intro ω hw
    exact ne_of_gt (show 0 < V 0 ω from hw)
  have hr : (∫ ω, 1 - V 0 ω ∂P) < 1 := by
    rw [integral_sub (integrable_const _) h0]
    simpa using hpos
  apply ae_hasSum_stickWeight_of_mean_bound hm hi hv hr
  intro i
  have hf : Measurable (fun x : ℝ => 1 - x) := measurable_const.sub measurable_id
  rw [← integral_map (hm i).aemeasurable hf.aestronglyMeasurable, he,
    integral_map (hm 0).aemeasurable hf.aestronglyMeasurable]

end NonparametricBayes
