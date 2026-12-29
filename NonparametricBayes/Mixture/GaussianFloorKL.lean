/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.LocationDensity
public import NonparametricBayes.Mixture.KLNeighborhood

/-! # A uniform forward KL witness for Gaussian location mixtures
GV (2017), Theorem 9.9, p. 241, using the lower-density idea
of (9.13), p. 247. The target needs a bounded density and finite
second moment. No lower bound on the target density is needed.
-/
@[expose] public section
open MeasureTheory Set Real
open scoped ENNReal NNReal
namespace NonparametricBayes
open Hellinger

def BoundedSecond (P : Measure ℝ) : Prop :=
  Integrable (fun x => x^2) P ∧ ∃ (p : ℝ → ℝ≥0∞) (L : ℝ),
    Measurable p ∧ P = volume.withDensity p ∧ ∀ x, (p x).toReal ≤ L

theorem floor_excess_control {p q : ℝ≥0∞} {L a x r : ℝ}
    (ha : 0 < a) (hp : p.toReal ≤ L) (hq : q < ∞)
    (he : ENNReal.ofReal (a*exp (-(x^2+r^2))) ≤ q) :
    0 < q ∧ extraLogLoss p q ≤ |L|+|log a|+r^2+x^2 := by
  have ht := (ENNReal.toReal_ofReal (by positivity : 0 ≤ a*exp (-(x^2+r^2)))).symm.trans_le
    (ENNReal.toReal_mono hq.ne he)
  have hh := Real.log_le_log (by positivity) ht
  rw [log_mul ha.ne' (exp_pos _).ne',log_exp] at hh
  have hl : log p.toReal ≤ |L| := by
    rcases ENNReal.toReal_nonneg (a := p) |>.eq_or_lt with hp'|hp'
    · rw [← hp',log_zero];exact abs_nonneg _
    linarith [log_le_sub_one_of_pos hp',le_abs_self L]
  exact ⟨lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) he,
    max_le (by linarith [neg_abs_le (log a)]) (by positivity)⟩

theorem BoundedSecond.exists_uniform_kl {P : Measure ℝ} [IsProbabilityMeasure P]
    (hp : BoundedSecond P)
    {r c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧ ∀ (F : Measure ℝ), IsProbabilityMeasure F →
      c ≤ F.real (Icc (-r) r) → ∀ (v : ℝ≥0), (v:ℝ) ∈ Icc (1:ℝ) 2 →
      FiniteKL P (normalLocationLaw F v) ∧ (kl P (normalLocationLaw F v)).toReal ≤ B := by
  obtain ⟨hi,p,L,hm,he,hp⟩ := hp
  let a := c*(√(4*π))⁻¹
  have ha : 0 < a := by unfold a; positivity
  let g := fun x : ℝ => |L|+|log a|+r^2+x^2
  have hg : Integrable g P := (integrable_const _).add hi
  have hn : 0 ≤ ∫ x, g x ∂P := integral_nonneg fun x => by unfold g;positivity
  refine ⟨1+∫ x, g x ∂P,by positivity,?_⟩
  intro F hF hM v hv
  have hv' : 0 < v := by exact_mod_cast (zero_lt_one.trans_le hv.1)
  have hQ : IsProbabilityMeasure (normalLocationLaw F v) := isProbabilityMeasure_sumLaw _
  have hA : P ≪ volume := by rw [he];exact withDensity_absolutelyContinuous _ _
  have hq := measurable_normalMixturePDF F v
  have hd := normalLocationLaw_eq_withDensity_volume F hv'
  have hb : ∀ᵐ x ∂P, 0 < normalMixturePDF F v x ∧
      extraLogLoss (p x) (normalMixturePDF F v x) ≤ g x := by
    filter_upwards [ae_density_under_lt hq hd hA] with x hx
    exact floor_excess_control ha (hp x) hx (ofReal_le_normalMixturePDF hv hM x)
  have hu : Integrable (fun x => extraLogLoss (p x) (normalMixturePDF F v x)) P := by
    apply hg.mono' (by
      apply Measurable.aestronglyMeasurable
      unfold extraLogLoss
      fun_prop)
    filter_upwards [hb] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact hx.2
  have hz : kl P P = 0 := InformationTheory.klDiv_self _
  have hk : FiniteKL P P := by rw [FiniteKL,hz];exact ENNReal.zero_lt_top
  obtain ⟨hf,hb'⟩ := exists_toReal_kl_le hk hm hq he hd (hb.mono fun _ hx => hx.1) hu
  rw [hz,ENNReal.toReal_zero,zero_add] at hb'
  exact ⟨hf,hb'.trans ((integral_mono_ae hu hg (hb.mono fun _ hx => hx.2)).trans
    (le_add_of_nonneg_left zero_le_one))⟩

end NonparametricBayes
