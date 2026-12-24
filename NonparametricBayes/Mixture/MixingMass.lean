/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.LocationBounds
public import NonparametricBayes.Dirichlet.ProcessCovariance

/-! # A necessary mixing tail and a prior small-ball upper bound
GV (2017), Proposition 9.14, pp. 246–248. The upper bound uses
only the prior mean on a half-line. The variance may depend
on the mixing distribution.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes
open Hellinger

def mixtureThreshold (r : ℝ) := exp (-(r^2)/2048)

theorem mixtureThreshold_zero : Tendsto mixtureThreshold atTop (𝓝 0) := by
  apply tendsto_exp_atBot.comp
  exact (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))).atBot_div_const
    (by norm_num : (0:ℝ) < 2048)

def BroadTarget (P : Measure ℝ) : Prop :=
  1/4 ≤ P.real (Icc (-2) 2) ∧
    ∀ᶠ r in atTop, 4*mixtureThreshold r ≤ P.real (Ici (3*r))

theorem BroadTarget.necessary {P : Measure ℝ} [IsProbabilityMeasure P] (hp : BroadTarget P) :
    ∀ᶠ r in atTop, ∀ (F : Measure ℝ), IsProbabilityMeasure F → ∀ v : ℝ≥0, 0 < v →
      √(hellingerSq P (normalLocationLaw F v)).toReal ≤ mixtureThreshold r →
      mixtureThreshold r ≤ F.real (Ici r) := by
  filter_upwards [hp.2,mixtureThreshold_zero.eventually (gt_mem_nhds (by norm_num :
    (0:ℝ) < 1/16)),eventually_ge_atTop (0:ℝ)] with r ht he hr
  intro F hF v hv hh
  have hq : IsProbabilityMeasure (normalLocationLaw F v) := sumLaw_probability _
  have hb : 1/8 ≤ (normalLocationLaw F v).real (Icc (-2) 2) := by
    linarith [hp.1,mass_le_hellinger P (normalLocationLaw F v)
      (measurableSet_Icc (a := -2) (b := 2))]
  have hn := normalLocation_tail (F := F) (normalLocation_variance hv hb) hr
  have hs : exp (-(r^2)/1024) ≤ mixtureThreshold r :=
    exp_le_exp.mpr (by linarith [sq_nonneg r])
  linarith [mass_le_hellinger P (normalLocationLaw F v) (measurableSet_Ici (a := 3*r))]

theorem prior_mass_evaluation {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {f : Ω → ℝ} (hi : Integrable f ρ) (hn : 0 ≤ᵐ[ρ] f) {t : ℝ} (ht : 0 < t)
    {S : Set Ω} (hS : S ⊆ {x | t ≤ f x}) [IsProbabilityMeasure ρ] :
    ρ.real S ≤ (∫ x, f x ∂ρ)/t := by
  refine (measureReal_mono hS).trans ?_
  have h := mul_meas_ge_le_integral_of_nonneg hn hi t
  rw [le_div_iff₀ ht,mul_comm]
  exact h

theorem BroadTarget.prior_mass {P : Measure ℝ} [IsProbabilityMeasure P] (hp : BroadTarget P)
    {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    (F : Ω → ProbabilityMeasure ℝ) (v : Ω → ℝ≥0) (hv : ∀ a, 0 < v a)
    (hi : ∀ r, Integrable (fun a => (F a : Measure ℝ).real (Ici r)) ρ) :
    ∀ᶠ r in atTop,
      ρ.real {a | √(hellingerSq P (normalLocationLaw (F a) (v a))).toReal ≤ mixtureThreshold r}
        ≤ (∫ a, (F a : Measure ℝ).real (Ici r) ∂ρ)/mixtureThreshold r := by
  filter_upwards [hp.necessary] with r hr
  exact prior_mass_evaluation (hi r) (ae_of_all _ fun _ => measureReal_nonneg)
    (exp_pos _) fun a ha => hr (F a) inferInstance (v a) (hv a) ha

theorem BroadTarget.dp_mass {P : Measure ℝ} [IsProbabilityMeasure P] (hp : BroadTarget P)
    {α : Measure ℝ} [IsFiniteMeasure α] {D : Measure (ProbabilityMeasure ℝ)} [IsProbabilityMeasure D]
    (hd : IsDirichletProcess α D)
    {Ω : Type*} [MeasurableSpace Ω] (G : Measure Ω) [IsProbabilityMeasure G]
    (v : ProbabilityMeasure ℝ × Ω → ℝ≥0) (hv : ∀ a, 0 < v a) :
    ∀ᶠ r in atTop,
      (D.prod G).real {a | √(hellingerSq P (normalLocationLaw a.1 (v a))).toReal ≤ mixtureThreshold r}
        ≤ α.real (Ici r)/α.real univ/mixtureThreshold r := by
  have hi (r : ℝ) := ((memLp_eval_real D (measurableSet_Ici (a := r)) 1).integrable le_rfl).comp_fst G
  filter_upwards [hp.prior_mass (ρ := D.prod G) Prod.fst v hv hi] with r hr
  refine hr.trans_eq ?_
  rw [integral_fun_fst (fun F : ProbabilityMeasure ℝ => (F : Measure ℝ).real (Ici r)),
    probReal_univ,one_smul,hd.mean_real measurableSet_Ici]

end NonparametricBayes
