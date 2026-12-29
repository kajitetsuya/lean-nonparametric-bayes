/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.SymmetricShift
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Squaring an Anderson comparison by Gaussian rotation
GV (2017), Lemma K.12 and Proposition 11.19, p. 319.
Pair two identical shifts and rotate by π/4. The second
coordinate is then unshifted. Every section along the first
coordinate remains symmetric and convex.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
namespace NonparametricBayes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def reflectedPair (S : Set E) (w : E) :=
  {p : E × E | (√2/2) • (p.1-p.2) - w ∈ S ∧ (√2/2) • (p.1+p.2) - w ∈ S}

def halfSection (S : Set E) (v : E) :=
  {x : E | (√2/2) • (x-v) ∈ S ∧ (√2/2) • (x+v) ∈ S}

def shiftPreimage (S : Set E) (w : E) := {x | x-w ∈ S}

def NegStable (S : Set E) := ∀ x ∈ S, -x ∈ S

theorem reflectedPair_closed {S : Set E} (hs : IsClosed S) (w : E) :
    IsClosed (reflectedPair S w) :=
  (hs.preimage (show Continuous (fun p : E × E => (√2/2) • (p.1-p.2)-w) by fun_prop)).inter
    (hs.preimage (show Continuous (fun p : E × E => (√2/2) • (p.1+p.2)-w) by fun_prop))

theorem preimage_reflectedPair_eq_shiftPreimage (S : Set E) (w v : E) :
    (fun x => (x,v)) ⁻¹' reflectedPair S w = shiftPreimage (halfSection S v) (√2 • w) := by
  have hh : (√2/2)*√2 = 1 := by rw [div_mul_eq_mul_div,← sq,sq_sqrt zero_le_two];norm_num
  ext x
  have h₁ : x-√2 • w-v = x-v-√2 • w := by abel
  have h₂ : x-√2 • w+v = x+v-√2 • w := by abel
  simp only [mem_preimage,reflectedPair,shiftPreimage,halfSection,mem_ofPred_eq]
  rw [h₁,h₂,smul_sub _ (x-v),smul_sub _ (x+v),smul_smul,hh,one_smul]

theorem halfSection_closed {S : Set E} (hs : IsClosed S) (v : E) :
    IsClosed (halfSection S v) :=
  (hs.preimage (show Continuous (fun x => (√2/2) • (x-v)) by fun_prop)).inter
    (hs.preimage (show Continuous (fun x => (√2/2) • (x+v)) by fun_prop))

theorem negStable_halfSection {S : Set E} (hs : NegStable S) (v : E) :
    NegStable (halfSection S v) := by
  rintro x ⟨hx,hy⟩
  change (√2/2) • (-x-v) ∈ S ∧ (√2/2) • (-x+v) ∈ S
  rw [show -x-v = -(x+v) by abel,show -x+v = -(x-v) by abel,smul_neg,smul_neg]
  exact ⟨hs _ hy,hs _ hx⟩

theorem halfSection_convex {S : Set E} (hs : Convex ℝ S) (v : E) :
    Convex ℝ (halfSection S v) := by
  rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ a b ha hb hab
  have h₀ : a • v+b • v = v := by rw [← add_smul,hab,one_smul]
  have h₁ : a • x+b • y-v = a • (x-v)+b • (y-v) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,h₀]
  have h₂ : a • x+b • y+v = a • (x+v)+b • (y+v) := by
    rw [smul_add,smul_add,add_add_add_comm,h₀]
  constructor
  · rw [h₁,smul_add,smul_comm _ a,smul_comm _ b]
    exact hs hx hy ha hb hab
  rw [h₂,smul_add,smul_comm _ a,smul_comm _ b]
  exact hs hx' hy' ha hb hab

theorem preimage_rotation_pi_eq_shiftPreimage (S : Set E) (w : E) :
    ContinuousLinearMap.rotation (Real.pi/4) ⁻¹' reflectedPair S w =
      shiftPreimage S w ×ˢ shiftPreimage S w := by
  have hh (x : E) : (√2/2) • ((√2/2) • x + (√2/2) • x) = x := by
    rw [← add_smul,smul_smul,add_halves,div_mul_eq_mul_div,← sq,sq_sqrt zero_le_two]
    norm_num
  ext ⟨x,y⟩
  let a := √2/2
  have h₁ : (a • x+a • y)-(-a • x+a • y) = a • x+a • x := by rw [neg_smul];abel
  have h₂ : (a • x+a • y)+(-a • x+a • y) = a • y+a • y := by rw [neg_smul];abel
  simp only [mem_preimage,reflectedPair,ContinuousLinearMap.rotation_apply,cos_pi_div_four,
    sin_pi_div_four,mem_ofPred_eq,mem_prod,shiftPreimage]
  change (a • (a • x+a • y-(-a • x+a • y))-w ∈ S ∧
    a • (a • x+a • y+(-a • x+a • y))-w ∈ S) ↔ _
  rw [h₁,h₂,show a • (a • x+a • x) = x from hh x,
    show a • (a • y+a • y) = y from hh y]

end NonparametricBayes
