/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.MixturePower
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Integral.Pi

/-! # Tensorization with a shared mixing index
GV (2017), Lemma D.6, p. 539. Neither the class nor the product
index type must be nonempty. The mixing weights need not sum to one.
-/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal
namespace NonparametricBayes

variable {J : Type*} [Fintype J]

theorem powerIntegral_fin_le {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    {p : ∀ i, X i → ℝ} {q : J → ∀ i, X i → ℝ}
    {a b : ℝ} {U : Fin n → ℝ≥0∞}
    (hp : ∀ i, Measurable (p i)) (hq : ∀ j i, Measurable (q j i))
    (hp' : ∀ i x, 0 ≤ p i x) (hq' : ∀ j i x, 0 ≤ q j i x)
    (h : ∀ i, ∀ v : J → ℝ, (∀ j, 0 ≤ v j) →
      powerIntegral (μ i) (p i) (fun x => ∑ j, v j * q j i x) a b ≤
        ENNReal.ofReal ((∑ j, v j)^b) * U i)
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) :
    powerIntegral (Measure.pi μ) (fun x => ∏ i, p i (x i))
      (fun x => ∑ j, w j * ∏ i, q j i (x i)) a b ≤
      ENNReal.ofReal ((∑ j, w j)^b) * ∏ i, U i := by
  induction n generalizing w with
  | zero =>
    simp [powerIntegral]
  | succ n ih =>
    let r := fun y : ∀ i : Fin n, X i.succ => ∏ i, p i.succ (y i)
    let s := fun (j : J) (y : ∀ i : Fin n, X i.succ) => ∏ i, q j i.succ (y i)
    have hr : Measurable r := by unfold r; fun_prop
    have hs (j : J) : Measurable (s j) := by unfold s; fun_prop
    have hr' (y) : 0 ≤ r y := Finset.prod_nonneg fun _ _ => hp' _ _
    have ht : ∀ v : J → ℝ, (∀ j, 0 ≤ v j) →
        powerIntegral (Measure.pi (fun i : Fin n => μ i.succ)) r
          (fun y => ∑ j, v j * s j y) a b ≤
          ENNReal.ofReal ((∑ j, v j)^b) * ∏ i : Fin n, U i.succ :=
      ih (fun i => μ i.succ) (fun i => hp i.succ) (fun j i => hq j i.succ)
        (fun i => hp' i.succ) (fun j i => hq' j i.succ) (fun i => h i.succ)
    have he := (measurePreserving_piFinSuccAbove μ 0).symm
    rw [powerIntegral,← he.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.prod_univ_succ, Fin.insertNth_zero]
    simp only [Fin.zero_succAbove]
    have : ∀ j : Fin n, SigmaFinite (μ j.succ) := fun j => inferInstanceAs (SigmaFinite (μ (Fin.succ j)))
    rw [← mul_assoc]
    exact powerIntegral_binary_le (ν := Measure.pi (fun j : Fin n => μ j.succ)) (hp 0) hr
        (fun j => hq j 0) hs
      (hp' 0) hr' (fun j => hq' j 0) hw (h 0 w hw) ht

theorem powerIntegral_product_le {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    {p : ∀ i, X i → ℝ} {q : J → ∀ i, X i → ℝ}
    {a b : ℝ} {U : ι → ℝ≥0∞}
    (hp : ∀ i, Measurable (p i)) (hq : ∀ j i, Measurable (q j i))
    (hp' : ∀ i x, 0 ≤ p i x) (hq' : ∀ j i x, 0 ≤ q j i x)
    (h : ∀ i, ∀ v : J → ℝ, (∀ j, 0 ≤ v j) →
      powerIntegral (μ i) (p i) (fun x => ∑ j, v j * q j i x) a b ≤
        ENNReal.ofReal ((∑ j, v j)^b) * U i)
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) :
    powerIntegral (Measure.pi μ) (fun x => ∏ i, p i (x i))
      (fun x => ∑ j, w j * ∏ i, q j i (x i)) a b ≤
      ENNReal.ofReal ((∑ j, w j)^b) * ∏ i, U i := by
  let e := (Fintype.equivFin ι).symm
  rw [powerIntegral,← (measurePreserving_piCongrLeft μ e).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _)]
  simp_rw [← e.prod_comp,MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_apply]
  exact powerIntegral_fin_le (fun i => μ (e i)) (fun i => hp (e i))
    (fun j i => hq j (e i)) (fun i => hp' (e i)) (fun j i => hq' j (e i))
    (fun i => h (e i)) w hw

end NonparametricBayes
