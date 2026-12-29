/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.TrigInversion
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Trigonometric polynomials with given values near finitely many points
Used for Ascolani (2026), arXiv:2606.29109v1, Theorem 2 and Corollary 1, PDF p. 6–8. One trigonometric polynomial is zero at the given points and at least a multiple of the squared distance to the nearest point elsewhere. Others agree with an affine function near one point up to a multiple of the squared distance, and are at most a multiple of the squared distance near the other points. The frequencies can be as small as one likes.
-/
@[expose] public section
noncomputable section
open Set Filter Complex
open scoped Topology RealInnerProductSpace
namespace NonparametricBayes.TrigFeatures
open TrigInversion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The remainder of a first-order expansion on a compact set. -/
theorem exists_abs_sub_fderiv_le [FiniteDimensional ℝ E] {g : E → ℝ} (hg : ContDiff ℝ 2 g)
    {K : Set E} (hK : IsCompact K) (a : E) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ K, abs (g x-g a-fderiv ℝ g a (x-a)) ≤ C*‖x-a‖^2 := by
  have h₁ : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall a
  have hB : IsCompact (Metric.closedBall a R) := isCompact_closedBall a R
  obtain ⟨C,hC⟩ := hB.exists_bound_of_continuousOn (h₁.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max C 0,le_max_right _ _,fun x hx => ?_⟩
  have hxR : ‖x-a‖ ≤ R := by simpa [dist_eq_norm] using hR hx
  have hsub : Metric.closedBall a ‖x-a‖ ⊆ Metric.closedBall a R := Metric.closedBall_subset_closedBall hxR
  have hd (y : E) (hy : y ∈ Metric.closedBall a ‖x-a‖) : ‖fderiv ℝ g y-fderiv ℝ g a‖ ≤ max C 0*‖x-a‖ := by
    have h₂ := (convex_closedBall a ‖x-a‖).norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ g) (C := max C 0) (fun z _ => h₁.differentiable one_ne_zero z)
      (fun z hz => (hC z (hsub hz)).trans (le_max_left _ _)) (Metric.mem_closedBall_self (norm_nonneg _)) hy
    exact h₂.trans (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hy) (le_max_right _ _))
  have h₃ := (convex_closedBall a ‖x-a‖).norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := g) (f' := fderiv ℝ g) (φ := fderiv ℝ g a) (fun z _ => (hg.differentiable two_ne_zero z).hasFDerivAt.hasFDerivWithinAt) hd
    (Metric.mem_closedBall_self (norm_nonneg _)) (by simp [dist_eq_norm] : x ∈ Metric.closedBall a ‖x-a‖)
  rwa [Real.norm_eq_abs,mul_assoc,← pow_two] at h₃

/-- A nonnegative function that is zero at a point is at most a multiple of the squared distance. -/
theorem exists_quadratic [FiniteDimensional ℝ E] {g : E → ℝ} (hg : ContDiff ℝ 2 g) (h₀ : ∀ x, 0 ≤ g x) {K : Set E} (hK : IsCompact K) {a : E} (ha : g a = 0) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ K, g x ≤ C*‖x-a‖^2 := by
  obtain ⟨C,hC,h⟩ := exists_abs_sub_fderiv_le hg hK a
  have h₁ : fderiv ℝ g a = 0 := IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun x => by rw [ha]; exact h₀ x)
  refine ⟨C,hC,fun x hx => ?_⟩
  have h₂ := h x hx
  rw [ha,h₁,sub_zero,zero_apply,sub_zero] at h₂
  exact (le_abs_self _).trans h₂

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (b : OrthonormalBasis ι ℝ E) (t : ℝ) (a : κ → E)

/-- A trigonometric version of the squared distance to a point. -/
def bowl (c θ : E) : ℝ := ∑ d, (1-Real.cos (⟪θ,t • b d⟫-⟪c,t • b d⟫))

theorem bowl_self (c : E) : bowl b t c c = 0 := by simp [bowl]

theorem bowl_nonneg (c θ : E) : 0 ≤ bowl b t c θ := Finset.sum_nonneg fun _ _ => sub_nonneg.mpr (Real.cos_le_one _)

theorem contDiff_bowl_smooth (c : E) : ContDiff ℝ 2 (bowl b t c) := by
  unfold bowl
  exact ContDiff.sum fun d _ => contDiff_const.sub (Real.contDiff_cos.comp ((contDiff_id.inner ℝ contDiff_const).sub contDiff_const))

theorem bowl_mem {r : ℝ} (ht : 0 ≤ t) (hr : t ≤ r) (c : E) : (fun θ => (bowl b t c θ : ℂ)) ∈ trig E r := by
  have h : (fun θ => (bowl b t c θ : ℂ)) = ∑ d, ((fun _ => 1)-fun θ => ((Real.cos (⟪θ,t • b d⟫-⟪c,t • b d⟫) : ℝ) : ℂ)) := funext fun θ => by
    simp only [bowl,Finset.sum_apply,Pi.sub_apply]
    push_cast
    rfl
  rw [h]
  exact Submodule.sum_mem _ fun d _ => Submodule.sub_mem _ (const_mem (ht.trans hr) 1) (cos_mem (by rwa [norm_smul,b.norm_eq_one,mul_one,Real.norm_eq_abs,abs_of_nonneg ht]) _)

theorem two_le_bowl (ht : 0 < t) {c θ : E} (h : t*‖θ-c‖ ≤ Real.pi) : 2/Real.pi^2*t^2*‖θ-c‖^2 ≤
    bowl b t c θ := by
  have h₁ (d : ι) : ⟪θ,t • b d⟫-⟪c,t • b d⟫ = t*⟪b d,θ-c⟫ := by rw [← inner_sub_left,inner_smul_right,real_inner_comm]
  have h₂ (d : ι) : 2/Real.pi^2*t^2*⟪b d,θ-c⟫^2 ≤ 1-Real.cos (⟪θ,t • b d⟫-⟪c,t • b d⟫) := by
    have h₃ : abs (t*⟪b d,θ-c⟫) ≤ Real.pi := by
      rw [abs_mul,abs_of_pos ht]
      refine (mul_le_mul_of_nonneg_left ?_ ht.le).trans h
      simpa using abs_real_inner_le_norm (b d) (θ-c)
    have h₄ := Real.cos_le_one_sub_mul_cos_sq h₃
    rw [h₁]
    linarith [h₄,show 2/Real.pi^2*(t*⟪b d,θ-c⟫)^2 = 2/Real.pi^2*t^2*⟪b d,θ-c⟫^2 by ring]
  calc _ = ∑ d, 2/Real.pi^2*t^2*⟪b d,θ-c⟫^2 := by rw [← Finset.mul_sum,b.sum_sq_inner_right]
    _ ≤ _ := Finset.sum_le_sum fun d _ => h₂ d

/-- The product of the bowls over a finite set of points. -/
def basin (s : Finset κ) (θ : E) : ℝ := ∏ j ∈ s, bowl b t (a j) θ

omit [Fintype κ] [DecidableEq κ] in
theorem basin_nonneg (s : Finset κ) (θ : E) : 0 ≤ basin b t a s θ := Finset.prod_nonneg fun _ _ => bowl_nonneg b t _ _

omit [Fintype κ] [DecidableEq κ] in
theorem basin_zero {s : Finset κ} {j : κ} (hj : j ∈ s) : basin b t a s (a j) = 0 := Finset.prod_eq_zero hj (bowl_self b t _)

omit [Fintype κ] [DecidableEq κ] in
theorem contDiff_basin_smooth (s : Finset κ) : ContDiff ℝ 2 (basin b t a s) := by
  unfold basin
  exact contDiff_prod fun j _ => contDiff_bowl_smooth b t (a j)

omit [Fintype κ] in
theorem basin_mem (ht : 0 ≤ t) (s : Finset κ) : (fun θ => (basin b t a s θ : ℂ)) ∈ trig E (s.card*t) := by
  induction s using Finset.induction_on with
  | empty => simpa [basin] using const_mem (E := E) (le_refl (0 : ℝ)) 1
  | insert j s hj h =>
    have h₁ : (fun θ => (basin b t a (insert j s) θ : ℂ)) = (fun θ => (bowl b t (a j) θ : ℂ))*fun θ => (basin b t a s θ : ℂ) := funext fun θ => by
      simp only [basin,Pi.mul_apply]
      rw [Finset.prod_insert hj]
      push_cast
      rfl
    rw [h₁,Finset.card_insert_of_notMem hj,show ((s.card+1 : ℕ) : ℝ)*t = t+s.card*t by push_cast; ring]
    exact mem_trig (bowl_mem b t ht le_rfl _) h

/-- A function that is zero at the other points, and equal to a linear function to first order at one point. -/
def ramp (k : κ) (d : ι) (θ : E) : ℝ := (t*basin b t a (Finset.univ.erase k) (a k))⁻¹*(basin b t a (Finset.univ.erase k) θ*Real.sin (⟪θ,t • b d⟫-⟪a k,t • b d⟫))

/-- A function that is close to the affine function `α+⟪u,θ-a k⟫` near one point and close to zero near the others. -/
def affine (k : κ) (α : ℝ) (u θ : E) : ℝ :=
  α*(basin b t a (Finset.univ.erase k) (a k))⁻¹*basin b t a (Finset.univ.erase k) θ
    +∑ d, (⟪u,b d⟫-α*(basin b t a (Finset.univ.erase k) (a k))⁻¹*fderiv ℝ (basin b t a (Finset.univ.erase k)) (a k) (b d))*ramp b t a k d θ

theorem contDiff_ramp_smooth (k : κ) (d : ι) : ContDiff ℝ 2 (ramp b t a k d) := by
  unfold ramp
  exact contDiff_const.mul
      ((contDiff_basin_smooth b t a _).mul
        (Real.contDiff_sin.comp ((contDiff_id.inner ℝ contDiff_const).sub contDiff_const)))

theorem contDiff_affine_smooth (k : κ) (α : ℝ) (u : E) : ContDiff ℝ 2 (affine b t a k α u) := by
  unfold affine
  exact (contDiff_const.mul (contDiff_basin_smooth b t a _)).add
      (ContDiff.sum fun d _ => contDiff_const.mul (contDiff_ramp_smooth b t a k d))

theorem affine_mem (ht : 0 ≤ t) (k : κ) (α : ℝ) (u : E) : (fun θ => (affine b t a k α u θ : ℂ)) ∈ trig E (Fintype.card κ*t+t) := by
  have h₀ : ((Finset.univ.erase k).card : ℝ)*t ≤ Fintype.card κ*t := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) ht
  have h₁ := basin_mem b t a ht (Finset.univ.erase k)
  have h₂ (d : ι) : (fun θ => (ramp b t a k d θ : ℂ)) ∈ trig E (Fintype.card κ*t+t) := by
    have h₃ : (fun θ => (ramp b t a k d θ : ℂ)) = (((t*basin b t a (Finset.univ.erase k) (a k))⁻¹ : ℝ) : ℂ) • ((fun θ => (basin b t a (Finset.univ.erase k) θ : ℂ))*fun θ => ((Real.sin (⟪θ,t • b d⟫-⟪a k,t • b d⟫) : ℝ) : ℂ)) := funext fun θ => by
      simp only [ramp,Pi.smul_apply,Pi.mul_apply,smul_eq_mul]
      push_cast
      rfl
    rw [h₃]
    exact Submodule.smul_mem _ _
        (trig_mono (add_le_add_left h₀ t)
          (mem_trig h₁
            (sin_mem (by rw [norm_smul,b.norm_eq_one,mul_one,Real.norm_eq_abs,abs_of_nonneg ht])
              _)))
  have h₃ : (fun θ => (affine b t a k α u θ : ℂ)) = ((α*(basin b t a (Finset.univ.erase k) (a k))⁻¹ : ℝ) : ℂ) • (fun θ => (basin b t a (Finset.univ.erase k) θ : ℂ))
      +∑ d, ((⟪u,b d⟫-α*(basin b t a (Finset.univ.erase k) (a k))⁻¹*fderiv ℝ (basin b t a (Finset.univ.erase k)) (a k) (b d) : ℝ) : ℂ) • fun θ => (ramp b t a k d θ : ℂ) := funext fun θ => by
    simp only [affine,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    push_cast
    rfl
  rw [h₃]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (trig_mono (h₀.trans (le_add_of_nonneg_right ht)) h₁)) (Submodule.sum_mem _ fun d _ => Submodule.smul_mem _ _ (h₂ d))

theorem ramp_self (k : κ) (d : ι) : ramp b t a k d (a k) = 0 := by simp [ramp]

theorem ramp_fderiv_eq {k : κ} (d : ι) (ht : t ≠ 0)
    (hk : basin b t a (Finset.univ.erase k) (a k) ≠ 0) (v : E) : fderiv ℝ (ramp b t a k d) (a k) v =
      ⟪v,b d⟫ := by
  set q := basin b t a (Finset.univ.erase k) with hq
  have h₁ : HasFDerivAt q (fderiv ℝ q (a k)) (a k) :=
      ((contDiff_basin_smooth b t a _).differentiable two_ne_zero (a k)).hasFDerivAt
  have h₂ : HasFDerivAt (fun θ : E => ⟪θ,t • b d⟫-⟪a k,t • b d⟫) (innerSL ℝ (t • b d)) (a k) := by
    have h₃ := ((innerSL ℝ (t • b d)).hasFDerivAt (x := a k)).sub_const ⟪a k,t • b d⟫
    refine h₃.congr_of_eventuallyEq (Eventually.of_forall fun θ => ?_)
    simp only [innerSL_apply_apply,real_inner_comm]
  have h₃ := (h₁.mul h₂.sin).const_mul (t*q (a k))⁻¹
  have h₄ : HasFDerivAt (ramp b t a k d) _ (a k) := h₃
  rw [h₄.fderiv]
  simp only [sub_self,Real.sin_zero,Real.cos_zero,zero_smul,add_zero,one_smul,smul_apply,smul_eq_mul,innerSL_apply_apply,inner_smul_left,real_inner_comm]
  simp only [conj_trivial]
  field_simp

theorem affine_self {k : κ} (α : ℝ) (u : E) (hk : basin b t a (Finset.univ.erase k) (a k) ≠ 0) : affine b t a k α u (a k) = α := by
  simp [affine,ramp_self,hk]

theorem affine_fderiv_eq {k : κ} (α : ℝ) (u : E) (ht : t ≠ 0)
    (hk : basin b t a (Finset.univ.erase k) (a k) ≠ 0) (v : E) :
      fderiv ℝ (affine b t a k α u) (a k) v = ⟪u,v⟫ := by
  set q := basin b t a (Finset.univ.erase k) with hq
  have h₁ : HasFDerivAt q (fderiv ℝ q (a k)) (a k) :=
      ((contDiff_basin_smooth b t a _).differentiable two_ne_zero (a k)).hasFDerivAt
  have h₂ (d : ι) : HasFDerivAt (ramp b t a k d) (fderiv ℝ (ramp b t a k d) (a k)) (a k) :=
      ((contDiff_ramp_smooth b t a k d).differentiable two_ne_zero (a k)).hasFDerivAt
  have h₃ : HasFDerivAt (affine b t a k α u) _ (a k) := (h₁.const_mul (α*(q (a k))⁻¹)).add (HasFDerivAt.fun_sum fun d (_ : d ∈ Finset.univ) => (h₂ d).const_mul (⟪u,b d⟫-α*(q (a k))⁻¹*fderiv ℝ q (a k) (b d)))
  rw [h₃.fderiv]
  simp only [add_apply,smul_apply,sum_apply,smul_eq_mul,ramp_fderiv_eq b t a _ ht hk]
  have h₄ : fderiv ℝ q (a k) v = ∑ d, fderiv ℝ q (a k) (b d)*⟪v,b d⟫ := by
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_smul,smul_eq_mul,b.repr_apply_apply,real_inner_comm,mul_comm]
  have h₅ : ⟪u,v⟫ = ∑ d, ⟪u,b d⟫*⟪v,b d⟫ := by
    rw [← b.sum_inner_mul_inner u v]
    exact Finset.sum_congr rfl fun d _ => by rw [real_inner_comm v]
  rw [h₄,h₅,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

/-- The bounds for the affine features on a compact set. -/
theorem exists_affine_near [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K) {k : κ} (α : ℝ)
    (u : E) (ht : t ≠ 0) (hk : basin b t a (Finset.univ.erase k) (a k) ≠ 0) :
    ∃ C, 0 ≤ C ∧ ∀ θ ∈ K, abs (affine b t a k α u θ-(α+⟪u,θ-a k⟫)) ≤ C*‖θ-a k‖^2 := by
  obtain ⟨C,hC,h⟩ := exists_abs_sub_fderiv_le (contDiff_affine_smooth b t a k α u) hK (a k)
  refine ⟨C,hC,fun θ hθ => ?_⟩
  have h₁ := h θ hθ
  rwa [affine_self b t a α u hk,affine_fderiv_eq b t a α u ht hk,sub_sub] at h₁

theorem exists_affine_far [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K) {j k : κ}
    (hj : j ≠ k) (α : ℝ) (u : E) :
    ∃ C, 0 ≤ C ∧ ∀ θ ∈ K, abs (affine b t a k α u θ) ≤ C*‖θ-a j‖^2 := by
  set q := basin b t a (Finset.univ.erase k) with hq
  obtain ⟨C,hC,h⟩ :=
      exists_quadratic (contDiff_basin_smooth b t a (Finset.univ.erase k)) (basin_nonneg b t a _) hK
        (basin_zero b t a (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩))
  set β : ι → ℝ := fun d => ⟪u,b d⟫-α*(q (a k))⁻¹*fderiv ℝ q (a k) (b d)
  set D := abs (α*(q (a k))⁻¹)+∑ d, abs (β d)*abs (t*q (a k))⁻¹ with hD
  have hD₀ : 0 ≤ D := add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
  refine ⟨D*C,mul_nonneg hD₀ hC,fun θ hθ => ?_⟩
  have hq₀ : 0 ≤ q θ := basin_nonneg b t a _ θ
  have h₁ (d : ι) : abs (β d*ramp b t a k d θ) ≤ abs (β d)*abs (t*q (a k))⁻¹*q θ := by
    rw [abs_mul,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [ramp,abs_mul,abs_mul,abs_of_nonneg hq₀]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hq₀ (Real.abs_sin_le_one _)) (abs_nonneg _)
  calc abs (affine b t a k α u θ) ≤ abs (α*(q (a k))⁻¹*q θ)+∑ d, abs (β d*ramp b t a k d θ) := (abs_add_le _ _).trans (add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _)
    _ ≤ abs (α*(q (a k))⁻¹)*q θ+∑ d, abs (β d)*abs (t*q (a k))⁻¹*q θ := add_le_add (by rw [abs_mul,abs_of_nonneg hq₀]) (Finset.sum_le_sum fun d _ => h₁ d)
    _ = D*q θ := by rw [← Finset.sum_mul,← add_mul]
    _ ≤ D*(C*‖θ-a j‖^2) := mul_le_mul_of_nonneg_left (h θ hθ) hD₀
    _ = _ := by ring

omit [Fintype κ] [DecidableEq κ] in
/-- The bowls are positive away from their centers. -/
theorem two_le_basin (ht : 0 < t) {s : Finset κ} {θ : E} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : ∀ j ∈ s, t*‖θ-a j‖ ≤ Real.pi) (h₁ : ∀ j ∈ s, ρ ≤ ‖θ-a j‖) : (2/Real.pi^2*t^2*ρ^2)^s.card ≤
      basin b t a s θ := by
  rw [← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j hj => ?_
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ (h₁ j hj) 2) (by positivity)).trans
      (two_le_bowl b t ht (h j hj))

end NonparametricBayes.TrigFeatures
end
