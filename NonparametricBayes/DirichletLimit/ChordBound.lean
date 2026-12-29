/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.SplitPotential

/-! # A split comparison that needs no stopping level
Ray and van der Vaart, EJS 15 (2021), Theorems 2–3, pp. 2228–2229. At a large incoming mismatch compare directly with the same block started at its nominal length.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

/-- A chord from the origin to the endpoint. The scalar A is an
arbitrary incoming mass. The Gaussian contrast g vanishes at endpoints. -/
def Chord (L E p t g : ℝ) : Prop :=
  p ∈ Icc (0:ℝ) 1 ∧ t ∈ Icc (0:ℝ) 1 ∧
    ∀ A : ℝ, 0 ≤ A → |A*(p-t)-g| ≤ potential L A + 8*E

variable {L E p t g : ℝ}

theorem Chord.of_bounded (hL : 0 < L) (hp : p ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (h : ∀ A : ℝ, 0 ≤ A → A ≤ 2*L → |A*(p-t)-g| ≤ potential L A + 8*E) :
    Chord L E p t g := by
  refine ⟨hp,ht,fun A h₀ => ?_⟩
  rcases le_total A (2*L) with ha|ha
  · exact h A h₀ ha
  have hb := h L hL.le (by linarith)
  simp [potential] at hb
  have hd : |p-t| ≤ 1 := abs_le.mpr ⟨by linarith [hp.1,ht.2],by linarith [hp.2,ht.1]⟩
  rw [show A*(p-t)-g = (A-L)*(p-t)+(L*(p-t)-g) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ hb)
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hd).trans (abs_sub_le_potential hL ha)

theorem Chord.reverse (h : Chord L E p t g) : Chord L E (1-p) (1-t) (-g) := by
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,h⟩ := h
  refine ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,fun A ha => ?_⟩
  rw [show A*((1-p)-(1-t))- -g = -(A*(p-t)-g) by ring,abs_neg]
  exact h A ha

theorem Chord.mono {E' : ℝ} (h : Chord L E p t g) (he : E ≤ E') :
    Chord L E' p t g :=
  ⟨h.1,h.2.1,fun A ha => (h.2.2 A ha).trans (by linarith)⟩

theorem Chord.left {v r U : ℝ} (hL : 0 < L) (hv : v ∈ Icc (0:ℝ) 1)
    (hu : L*(2*v-1)^2 ≤ U) (hr : (√L-r)^2 ≤ 2*U) (h : Chord (L/2) E p t g) :
    Chord L (U+E) (v*p) (t/2) (g+t*(√L*((2*v-1)*r)/2)) := by
  refine Chord.of_bounded hL ⟨mul_nonneg hv.1 h.1.1,
    (mul_le_of_le_one_right hv.1 h.1.2).trans hv.2⟩
    ⟨by linarith [h.2.1.1],by linarith [h.2.1.2]⟩ ?_
  intro A ha hb
  have he := h.2.2 (A*v) (mul_nonneg ha hv.1)
  rw [show A*(v*p-t/2)-(g+t*(√L*((2*v-1)*r)/2)) =
    (A*v*(p-t)-g)+t*((A*(2*v-1)-√L*((2*v-1)*r))/2) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg h.2.1.1,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hh := mul_le_of_le_one_left
    (by positivity : 0 ≤ |A*(2*v-1)-√L*((2*v-1)*r)|/2) h.2.1.2
  linarith [potential_le_potential_add hL ha hb hu hr]

theorem Chord.right {v r U : ℝ} (hL : 0 < L) (hv : v ∈ Icc (0:ℝ) 1)
    (hu : L*(2*v-1)^2 ≤ U) (hr : (√L-r)^2 ≤ 2*U) (h : Chord (L/2) E p t g) :
    Chord L (U+E) (v+(1-v)*p) ((1+t)/2) (g+(1-t)*(√L*((2*v-1)*r)/2)) := by
  have hv' : 1-v ∈ Icc (0:ℝ) 1 := ⟨by linarith [hv.2],by linarith [hv.1]⟩
  have hu' : L*(2*(1-v)-1)^2 ≤ U := by
    rw [show 2*(1-v)-1 = -(2*v-1) by ring,neg_sq];exact hu
  convert (h.reverse.left hL hv' hu' hr).reverse using 1 <;> ring

end NonparametricBayes.KieferCoupling
