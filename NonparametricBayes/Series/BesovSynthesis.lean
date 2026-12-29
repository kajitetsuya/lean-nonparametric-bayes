/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.BesovRows
public import NonparametricBayes.Series.WaveSynthesis

/-! # A normed-space synthesis bound for each resolution
Agapiou, Castillo, and Egels, arXiv:2505.15543v2, Equation (12), PDF p. 9, Theorem 3, p. 11. The abstract
loss space can be an Lᵖ space. Only the upper side of the
basis comparison is used. Include the separate scaling coefficient.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.BesovSeries

open HeavyTailedSeries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def level (ψ : Option Wave → E) (f : Coeff) (l : ℕ) :=
  ∑ i : Fin (2^l), block f l i • ψ (some ⟨l,i⟩)

def synth (ψ : Option Wave → E) (f : Coeff) := f none • ψ none + ∑' l, level ψ f l

/-- The norm of each synthesized level is bounded by the `P`-norm of its coefficients, with the
usual power of the resolution. -/
def Synthesis (ψ : Option Wave → E) (P C : ℝ) :=
  0 ≤ C ∧ ‖ψ none‖ ≤ C ∧ ∀ f l, ‖level ψ f l‖ ≤ C*dyad l^(1/2-1/P)*blockSize P f l

variable {ψ : Option Wave → E} {s p P C M K U : ℝ} {f g : Coeff}

theorem level_sub (ψ : Option Wave → E) (f g : Coeff) (l : ℕ) :
    level ψ (f-g) l = level ψ f l - level ψ g l := by
  simp [level,block,sub_smul,Finset.sum_sub_distrib]

theorem Synthesis.norm_level_le_dyad (h : Synthesis ψ P C) (hp : 0 < P) {l : ℕ}
    (hm : 0 ≤ M) (hf : BlockBound P (block f l) M) :
    ‖level ψ f l‖ ≤ C*dyad l^(1/2-1/P)*M := by
  have hc := h.1
  have hl := zero_lt_one.trans_le (dyad_ge l)
  refine (h.2.2 f l).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (rpow_le_rpow (by positivity) hf (by positivity : 0 ≤ 1/P)).trans_eq ?_
  rw [← rpow_mul hm,mul_one_div_cancel hp.ne',rpow_one]

theorem Synthesis.norm_level_le_sqrt_dyad (h : Synthesis ψ P C) (hp : 0 < P) (l : ℕ)
    (hm : 0 ≤ M) (hf : ∀ i, |block f l i| ≤ M) :
    ‖level ψ f l‖ ≤ C*M*√(dyad l) := by
  have hl := zero_lt_one.trans_le (dyad_ge l)
  have he := blockBound_card_rpow_mul hp hm hf
  rw [show (Fintype.card (Fin (2^l)):ℝ) = dyad l by simp [dyad]] at he
  refine (h.norm_level_le_dyad hp (by positivity) he).trans_eq ?_
  rw [← mul_assoc, mul_assoc C,← rpow_add hl,sub_add_cancel,sqrt_eq_rpow];ring

theorem Synthesis.norm_level_le_dyad_rpow (h : Synthesis ψ P C) (hp : 0 < p) (hu : p ≤ P) {l : ℕ}
    (hm : 0 ≤ M) (hf : BlockBound p (block f l) (M*dyad l^(-decay s p))) :
    ‖level ψ f l‖ ≤ C*M*dyad l^(-residual s p P) := by
  have hl := zero_lt_one.trans_le (dyad_ge l)
  refine (h.norm_level_le_dyad (hp.trans_le hu) (by positivity)
    (hf.stronger (by positivity) hp hu)).trans_eq ?_
  rw [mul_mul_mul_comm,← rpow_add hl,
    show 1/2-1/P + -decay s p = -residual s p P by unfold decay residual;ring]

theorem Synthesis.middle_le (h : Synthesis ψ P C) (hp : 0 < p) (hu : p ≤ P) {l : ℕ}
    (hm : 0 ≤ M) (hf : BlockBound p (block f l) (M*dyad l^(-decay s p)))
    (hv : 0 ≤ U) (ha : ∀ i, |block f l i| ≤ U) :
    ‖level ψ f l‖ ≤ C*M^(p/P)*U^(1-p/P)*dyad l^(-(eta s p P)/P) := by
  have hl := zero_lt_one.trans_le (dyad_ge l)
  have hP := hp.trans_le hu
  refine (h.norm_level_le_dyad hP (by positivity)
      (hf.interpolate (by positivity) hp hu hv ha)).trans_eq ?_
  have he : 1/2-1/P + -decay s p*(p/P) = -(eta s p P)/P := by
    unfold decay eta
    field_simp
    ring
  rw [mul_rpow hm (by positivity),← rpow_mul hl.le,← he,rpow_add hl]
  ring

theorem blockBound_block (hg : Envelope s p M g) (hp : 1 ≤ p) (hk : 0 ≤ K) {l : ℕ}
    (he : ∀ i, |block (f-g) l i| ≤ K*|block g l i| + (dyad l)^(-(s+1))) :
    BlockBound p (block (f-g) l) ((K*M+1)*dyad l^(-decay s p)) := by
  have hl := zero_lt_one.trans_le (dyad_ge l)
  have hm := hg.1
  rw [add_mul,one_mul,mul_assoc]
  refine (hg.2.2 l).perturb (by positivity) hp hk (by positivity) ?_ he
  rw [show (Fintype.card (Fin (2^l)):ℝ) = dyad l by simp [dyad],← rpow_add hl]
  exact rpow_le_rpow_of_exponent_le (dyad_ge l) (by unfold decay; linarith)

theorem Synthesis.summable_level [CompleteSpace E] (h : Synthesis ψ P C) (hp : 0 < p)
    (hu : p ≤ P) (hg : Envelope s p M g) (he : 0 < residual s p P) :
    Summable (level ψ g) :=
  ((dyad_summable he).mul_left (C*M)).of_norm_bounded fun l =>
    h.norm_level_le_dyad_rpow hp hu hg.1 (hg.2.2 l)

end NonparametricBayes.BesovSeries
