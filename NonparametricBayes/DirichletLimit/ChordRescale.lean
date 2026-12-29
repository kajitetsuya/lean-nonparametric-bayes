/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.ChordBound

/-! # Projection onto an arbitrary initial segment
Ray and van der Vaart, EJS 15 (2021), Theorems 2–3, pp. 2228–2229. The prefix may contain any fraction from one half to the full block.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

variable {L E p t g : ℝ}

theorem Chord.nominal_le (h : Chord L E p t g) (hL : 0 < L) :
    |L*(p-t)-g| ≤ 8*E := by simpa [potential] using h.2.2 L hL.le

theorem Chord.gaussian_le (h : Chord L E p t g) (hL : 0 < L) :
    |g| ≤ L + 8*E := by
  have he : potential L 0 = L := by unfold potential;field_simp;ring
  simpa [he] using h.2.2 0 le_rfl

theorem Chord.quadratic_le (h : Chord L E p t g) (hL : 0 < L) :
    L*(p-t)^2 ≤ 64*E := by
  let A := L+L*|p-t|/2
  have ha : L ≤ A := le_add_of_nonneg_right (by positivity)
  have hp : potential L A = L*(p-t)^2/4 := by
    unfold potential A
    rw [add_sub_cancel_left,div_pow,mul_pow,sq_abs]
    field_simp
    ring
  have he := (abs_sub_le (A*(p-t)-g) 0 (L*(p-t)-g))
  rw [sub_zero,zero_sub,abs_neg,sub_sub_sub_cancel_right,← sub_mul,abs_mul,
    abs_of_nonneg (sub_nonneg.mpr ha)] at he
  have hb := he.trans (add_le_add (h.2.2 A (hL.le.trans ha)) (h.nominal_le hL))
  rw [hp] at hb
  have hf : (A-L)*|p-t| = L*(p-t)^2/2 := by
    unfold A
    rw [add_sub_cancel_left,div_mul_eq_mul_div,mul_assoc,← sq,sq_abs]
  linarith

theorem Chord.rescale_le {q s w : ℝ} (h : Chord L E p t g) (h' : Chord L E q s w)
    (hL : 0 < L) (hs : 1/2 ≤ s) (ht : t ≤ s) (hq : 0 < q) (hp : p ≤ q) :
    |(L*s)*(p/q) - L*t - (g-(t/s)*w)| ≤ 3088*E := by
  have hs₀ : 0 < s := by linarith
  have hu := div_nonneg h.2.1.1 hs₀.le
  have hv := (div_le_one hs₀).mpr ht
  have he := h'.quadratic_le hL
  have he₀ : 0 ≤ E := by nlinarith [mul_nonneg hL.le (sq_nonneg (q-s))]
  rcases le_total (1/4:ℝ) q with h₁|h₁
  · let A := L*s/q
    have hA : 0 ≤ A := by unfold A; positivity
    have ha : potential L A ≤ 1024*E := by
      have hh : potential L A = L*(q-s)^2/q^2 := by unfold potential A;field_simp;ring
      rw [hh,div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left (show 1/16 ≤ q^2 by nlinarith) he₀]
    have ht' := (h.2.2 A hA)
    have hw := (h'.2.2 A hA)
    rw [show L*s*(p/q)-L*t-(g-t/s*w) = (A*(p-t)-g)-t/s*(A*(q-s)-w) by
      unfold A;field_simp;ring]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg hu]
    linarith [mul_le_of_le_one_left (abs_nonneg (A*(q-s)-w)) hv]

  have hL' : L ≤ 1024*E := by
    nlinarith [mul_le_mul_of_nonneg_left (show 1/16 ≤ (q-s)^2 by nlinarith [sq_nonneg (q-s+1/4)]) hL.le]
  have he₁ : |L*s*(p/q)-L*t| ≤ L := by
    have hh := mul_le_of_le_one_right (mul_nonneg hL.le h'.2.1.1) ((div_le_one hq).mpr hp)
    have hl := mul_le_of_le_one_right hL.le h'.2.1.2
    have h₀ := mul_nonneg (mul_nonneg hL.le h'.2.1.1) (div_nonneg h.1.1 hq.le)
    exact abs_le.mpr ⟨by linarith [mul_le_of_le_one_right hL.le h.2.1.2],
      by linarith [mul_nonneg hL.le h.2.1.1]⟩
  have he₂ := abs_sub g (t/s*w)
  rw [abs_mul,abs_of_nonneg hu] at he₂
  apply (abs_sub _ _).trans
  linarith [h.gaussian_le hL,h'.gaussian_le hL,mul_le_of_le_one_left (abs_nonneg w) hv]

end NonparametricBayes.KieferCoupling
