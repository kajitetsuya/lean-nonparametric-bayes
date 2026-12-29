/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.MeanVariation
public import NonparametricBayes.GaussianProcess.NormalAffinity

/-! # Separation of concentrated normals and mismatched variances
GV (2017), Theorems 12.8–9, pp. 371–376. Two distinct obstructions can be read from mass overlap.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LocalAsymptoticNormality

open scoped Topology

variable {v w : ℝ≥0}

theorem normalOverlap_le (m l : ℝ) (hv : v ≠ 0) (hw : w ≠ 0) :
    normalOverlap m l v w ≤ (4*((v:ℝ)+w))/(4*((v:ℝ)+w)+(m-l)^2) := by
  have h₀ : 0 < (v:ℝ)+w := by positivity
  have he : √(2*√(v:ℝ)*√(w:ℝ)/((v:ℝ)+w)) ≤ 1 := by
    rw [sqrt_le_one,div_le_iff₀ h₀]
    nlinarith [sq_sqrt v.coe_nonneg,sq_sqrt w.coe_nonneg,sq_nonneg (√(v:ℝ)-√(w:ℝ))]
  unfold normalOverlap
  refine (mul_le_of_le_one_left (exp_pos _).le he).trans ?_
  rw [neg_div,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _),div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  have ht := mul_le_mul_of_nonneg_left (add_one_le_exp ((m-l)^2/(4*((v:ℝ)+w))))
    (by positivity : 0 ≤ 4*((v:ℝ)+w))
  rw [mul_add,mul_div_cancel₀ _ (by positivity : 4*((v:ℝ)+w) ≠ 0)] at ht
  linarith

theorem tendsto_tvDist_gaussianReal {J : Type*} {l : Filter J} {m u : J → ℝ} {v w : J → ℝ≥0}
    {a b : ℝ} (hm : Tendsto m l (𝓝 a)) (hu : Tendsto u l (𝓝 b)) (hab : a ≠ b)
    (hv : Tendsto (fun j => (v j:ℝ)) l (𝓝 0)) (hw : Tendsto (fun j => (w j:ℝ)) l (𝓝 0))
    (hp : ∀ᶠ j in l, v j ≠ 0 ∧ w j ≠ 0) :
    Tendsto (fun j => tvDist (gaussianReal (m j) (v j)) (gaussianReal (u j) (w j))) l
      (𝓝 2) := by
  let B := fun j => 4*((v j:ℝ)+w j)/(4*((v j:ℝ)+w j)+(m j-u j)^2)
  have h₀ : Tendsto B l (𝓝 0) := by
    have hh := (hv.add hw).const_mul 4
    simpa [B] using! hh.div (hh.add ((hm.sub hu).pow 2)) (by simp [sub_ne_zero.mpr hab])
  have hl : Tendsto (fun j => 2-2*B j) l (𝓝 2) := by
    simpa using (tendsto_const_nhds (x := (2:ℝ))).sub (h₀.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [hp] with j hj
    have ht := (variation_affinity (gaussianReal (m j) (v j)) (gaussianReal (u j) (w j))).2
    rw [affinity_eq_normalOverlap _ _ hj.1 hj.2] at ht
    have hb : normalOverlap (m j) (u j) (v j) (w j) ≤ B j :=
      normalOverlap_le _ _ hj.1 hj.2
    linarith
  exact .of_forall fun j => tvDist_le_add.trans_eq (by rw [probReal_univ,probReal_univ];norm_num)

theorem one_div_le_tvDist_gaussianReal (m l : ℝ) (hv : v ≠ 0) (hw : w ≠ 0)
    (h : 2*(v:ℝ) ≤ w) :
    1/25 ≤ tvDist (gaussianReal m v) (gaussianReal l w) := by
  have he : √(2*√(v:ℝ)*√(w:ℝ)/((v:ℝ)+w)) ≤ 49/50 := by
    rw [sqrt_le_left (by norm_num),div_le_iff₀ (by positivity)]
    nlinarith [sq_sqrt v.coe_nonneg,sq_sqrt w.coe_nonneg,
      sq_nonneg (3*√(v:ℝ)-2*√(w:ℝ)),v.coe_nonneg]
  have hf : exp (-((m-l)^2)/(4*((v:ℝ)+w))) ≤ 1 :=
    exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have ht := (variation_affinity (gaussianReal m v) (gaussianReal l w)).2
  rw [affinity_eq_normalOverlap _ _ hv hw,normalOverlap] at ht
  linarith [mul_le_mul he hf (exp_pos _).le (by norm_num)]

end NonparametricBayes.LocalAsymptoticNormality
