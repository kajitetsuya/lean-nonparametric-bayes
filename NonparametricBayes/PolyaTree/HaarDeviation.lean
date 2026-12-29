/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.HaarScale

/-! # A joint multiscale tail bound for posterior Haar coefficients
Castillo (2017), Theorem 3, pp. 2080–2081. At every sample size
the scaling is relative to the posterior mean law. All levels
are controlled by the same event.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped NNReal ENNReal
namespace NonparametricBayes

theorem haar_le_of_mass_error {q r : List Bool → ℝ} {n : ℕ} {K : ℝ}
    (h : ∀ l, √(n:ℝ)*|2^l.length*q l-2^l.length*r l| ≤
      K*√(l.length+1:ℝ)*(√2)^l.length) (l : List Bool) :
    √(n:ℝ)*|haarMass q l-haarMass r l| ≤ K*√2*√(l.length+2:ℝ) := by
  let k := l.length
  let t := (√2)^k
  have ht : 0 < t := by unfold t;positivity
  have ht' : (2:ℝ)^k = t^2 := by
    unfold t
    rw [← pow_mul,mul_comm k 2,pow_mul,sq_sqrt zero_le_two]
  have he (b : Bool) : √(n:ℝ)*|q (b::l)-r (b::l)| *(2*t^2) ≤
      K*√(k+2:ℝ)*t*√2 := by
    have hh := h (b::l)
    rw [List.length_cons,← mul_sub,abs_mul,abs_of_nonneg (by positivity :
      0 ≤ (2:ℝ)^(l.length+1)),pow_succ',pow_succ,Nat.cast_add_one] at hh
    change √(n:ℝ)*(2*2^k*|q (b::l)-r (b::l)|) ≤ K*√((k:ℝ)+1+1)*(t*√2) at hh
    rw [ht',show (k:ℝ)+1+1 = k+2 by ring] at hh
    linarith
  unfold haarMass
  rw [← mul_sub,abs_mul,abs_of_nonneg ht.le,sub_sub_sub_comm]
  apply le_of_mul_le_mul_right _ (show 0 < 2*t by positivity)
  have hi := abs_sub (q (false::l)-r (false::l)) (q (true::l)-r (true::l))
  have hm := mul_le_mul_of_nonneg_left hi (show 0 ≤ √(n:ℝ)*(2*t^2) by positivity)
  change √(n:ℝ)*(t*_)*(2*t) ≤ K*√2*√(k+2:ℝ)*(2*t)
  linarith [he false,he true]

variable {P : Measure (ℕ → Bool)} [IsProbabilityMeasure P] {a : ℕ → ℝ≥0}
    {b d c C H : ℝ} {n : ℕ}

def posteriorHaar (a : ℕ → ℝ≥0) (y : TreeData n) (u : SplitArray) (l : List Bool) :=
  √(n:ℝ)*(haarMass (binaryMass (dirichletTree Bool u)) l -
    haarMass (binaryMass (meanPosteriorLaw a y)) l)

theorem ProcessRegular.measure_compProd_sampleLaw_le (hP : ProcessRegular P a b d c C)
    (hb : b ∈ Ioo (0:ℝ) 1) (hd : d ∈ Ioo (0:ℝ) 1) (hc : 0 < c) (hC : 0 ≤ C)
    (hn : 0 < n) (ha : ∀ j, 0 < a j) (hs : Summable (fun j => (a j:ℝ)⁻¹))
    (hp : P ≪ uniformPaths Bool)
    (hh : 0 < H) (ht : 2*exp (-(H^2/256)) ≤ 1/2) :
    (sampleLaw P n ⊗ₘ updatedTree (symmetricShapes a) n)
      {w | ∃ l : List Bool, scaleFactor b d c C H*√2*√(l.length+2:ℝ) < |posteriorHaar a w.1 w.2 l|} ≤
        ENNReal.ofReal (32*exp (-(H^2/256))) := by
  let μ := sampleLaw P n ⊗ₘ updatedTree (symmetricShapes a) n
  let B := {y : TreeData n | ¬ CenteredSplits P a n H (posteriorSplit a y)}
  let A := {u : SplitArray | ¬ CenteredSplits P a n H (fun l => u l false)}
  have h₁ : μ (Prod.fst ⁻¹' B) ≤ ENNReal.ofReal (16*exp (-(H^2/256))) := by
    refine (Measure.le_map_apply measurable_fst.aemeasurable B).trans ?_
    rw [← Measure.fst,show μ = sampleLaw P n ⊗ₘ updatedTree (symmetricShapes a) n from rfl,Measure.fst_compProd]
    exact sample_centered_splits_le P n ha hh ht
  have h₂ : μ (Prod.snd ⁻¹' A) ≤ ENNReal.ofReal (16*exp (-(H^2/256))) := by
    refine (Measure.le_map_apply measurable_snd.aemeasurable A).trans ?_
    rw [← Measure.snd,show μ = sampleLaw P n ⊗ₘ updatedTree (symmetricShapes a) n from rfl,Measure.snd_compProd]
    exact measure_averagedTree_le P ha hs hp n hh ht
  have hf : ∀ᵐ w ∂μ, BinaryFlow (binaryMass (dirichletTree Bool w.2)) (fun l => w.2 l false) := by
    have he : ∀ᵐ u ∂μ.map Prod.snd,
        BinaryFlow (binaryMass (dirichletTree Bool u)) (fun l => u l false) := by
      rw [← Measure.snd,show μ = sampleLaw P n ⊗ₘ updatedTree (symmetricShapes a) n from rfl,Measure.snd_compProd]
      exact (absolutelyContinuous_averagedTree ha hs hp n).ae_le (ae_binaryFlow_tree ha)
    exact ae_of_ae_map measurable_snd.aemeasurable he
  refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans
    ((add_le_add h₁ h₂).trans_eq ?_))
  · filter_upwards [hf] with w hw
    rintro ⟨l,hl⟩
    by_contra he
    have hq : CenteredSplits P a n H (fun j => w.2 j false) :=
      Classical.byContradiction fun h => he (Or.inr h)
    have hr : CenteredSplits P a n H (posteriorSplit a w.1) :=
      Classical.byContradiction fun h => he (Or.inl h)
    rw [posteriorHaar,abs_mul,abs_of_nonneg (sqrt_nonneg _)] at hl
    exact hl.not_ge (haar_le_of_mass_error
      (hq.sqrt_le_scaleFactor hr hw (binaryFlow_meanPosteriorLaw ha _) hP hb hd hc hC hh hn ha) l)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end NonparametricBayes
