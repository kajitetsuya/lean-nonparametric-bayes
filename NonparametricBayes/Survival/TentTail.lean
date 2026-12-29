/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.LevelMaximum
public import NonparametricBayes.PolyaTree.DyadicIntegral

/-! # The high levels of a random tent expansion
If the Laplace transforms of the coefficients at level k are bounded at the points √(k+1) and -√(k+1), then the mean of the supremum of the levels J to K is bounded by a tail of a convergent series and by the sum of the biases. This gives the tightness in Theorem 3 of Castillo and van der Pas, arXiv:2005.02889v3, p. 10 of the PDF.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set unitInterval
open scoped ENNReal
namespace NonparametricBayes.TentTail

variable {Θ : Type*} [MeasurableSpace Θ]

/-- The largest coefficient of a level. -/
def levelMax (z : List Bool → ℝ) (k : ℕ) : ℝ :=
    (binaryLevel k).sup'
      ⟨List.replicate k false,mem_binaryLevel_iff_length_eq.mpr (List.length_replicate ..)⟩ fun l =>
        |z l|

theorem le_levelMax (z : List Bool → ℝ) {k : ℕ} {l : List Bool} (hl : l.length = k) : |z l| ≤
    levelMax z k := Finset.le_sup' (fun l => |z l|) (mem_binaryLevel_iff_length_eq.mpr hl)

theorem levelMax_nonneg (z : List Bool → ℝ) (k : ℕ) : 0 ≤ levelMax z k := (abs_nonneg _).trans (le_levelMax z (List.length_replicate (n := k) (a := false)))

theorem exists_levelMax_le_abs (z : List Bool → ℝ) (k : ℕ) : ∃ l : binaryLevel k, levelMax z k ≤
    |z l| := by
  obtain ⟨l,hl,h⟩ :=
      Finset.exists_mem_eq_sup' (s := binaryLevel k)
        ⟨List.replicate k false,mem_binaryLevel_iff_length_eq.mpr (List.length_replicate ..)⟩ fun l
          => |z l|
  exact ⟨⟨l,hl⟩,h.le⟩

theorem card_binaryLevel (k : ℕ) : (binaryLevel k).card = 2^k := by
  have h : ((binaryLevel k).card : ℝ) = 2^k := by
    rw [Finset.card_eq_sum_ones]
    push_cast
    induction k with
    | zero => simp [binaryLevel_zero]
    | succ k ih => rw [sum_binaryLevel_succ,Finset.sum_add_distrib,ih,pow_succ]; ring
  exact_mod_cast h

/-- The sum of the levels J to K-1. -/
def tail (z : List Bool → ℝ) (J K : ℕ) (x : I) : ℝ := ∑ k ∈ Finset.Ico J K, tentLevel z k x

/-- A bound for the supremum of the levels J to K-1. -/
def tailBound (z : List Bool → ℝ) (J K : ℕ) : ℝ := ∑ k ∈ Finset.Ico J K, levelMax z k/(2*(√2)^k)

theorem tail_le (z : List Bool → ℝ) (J K : ℕ) (x : I) : |tail z J K x| ≤ tailBound z J K :=
  (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun _ _ => abs_tentLevel_le (fun _ hl => le_levelMax z hl) x)

/-- The mean of the largest coefficient of a level. -/
theorem lintegral_ofReal_levelMax_le {μ : Measure Θ} (hμ : μ univ ≤ 1) {X : List Bool → Θ → ℝ}
    (hX : ∀ l, Measurable (X l)) {k : ℕ} {C b : ℝ} (hC : 0 ≤ C) (hb : 0 ≤ b)
    (h₁ : ∀ l : List Bool, l.length = k → ∫⁻ θ, ENNReal.ofReal (Real.exp (√(k+1 : ℝ)*X l θ)) ∂μ ≤ ENNReal.ofReal (Real.exp (C*(k+1)+√(k+1 : ℝ)*b)))
    (h₂ : ∀ l : List Bool, l.length = k → ∫⁻ θ, ENNReal.ofReal (Real.exp (-(√(k+1 : ℝ)*X l θ))) ∂μ ≤ ENNReal.ofReal (Real.exp (C*(k+1)+√(k+1 : ℝ)*b))) :
    ∫⁻ θ, ENNReal.ofReal (levelMax (fun l => X l θ) k) ∂μ ≤ ENNReal.ofReal ((C+2)*√(k+1 : ℝ)+b) := by
  have hk : (0 : ℝ) < k+1 := by positivity
  have ht : 0 < √(k+1 : ℝ) := Real.sqrt_pos.mpr hk
  have hc : Fintype.card (binaryLevel k) = 2^k := (Fintype.card_coe _).trans (card_binaryLevel k)
  have e : Real.log (2*(Fintype.card (binaryLevel k) : ℝ)) = (k+1)*Real.log 2 := by
    rw [hc]
    push_cast
    rw [← pow_succ',Real.log_pow]
    push_cast
    ring
  have hl₀ : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hl₁ : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (zero_lt_two' ℝ)]
  have h := LevelMaximum.lintegral_max_le (ι := binaryLevel k) hμ (X := fun l => X l) (fun l => hX l) ht (c := C*(k+1)+√(k+1 : ℝ)*b) (by
    rw [e]
    positivity) (by rw [hc]; positivity) (fun l => h₁ l (mem_binaryLevel_iff_length_eq.mp l.2))
      (fun l => h₂ l (mem_binaryLevel_iff_length_eq.mp l.2))
        (M := fun θ => levelMax (fun l => X l θ) k) fun θ => exists_levelMax_le_abs (fun l => X l θ)
          k
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [e,div_le_iff₀ ht]
  have hs : √(k+1 : ℝ)*√(k+1 : ℝ) = k+1 := Real.mul_self_sqrt hk.le
  have h₃ : ((C+2)*√(k+1 : ℝ)+b)*√(k+1 : ℝ) = (C+2)*(k+1)+√(k+1 : ℝ)*b := by linear_combination (C+2)*hs
  rw [h₃]
  nlinarith [mul_le_mul_of_nonneg_left hl₁ hk.le,(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

theorem measurable_levelMax {X : List Bool → Θ → ℝ} (hX : ∀ l, Measurable (X l)) (k : ℕ) : Measurable fun θ => levelMax (fun l => X l θ) k := by
  have e : (fun θ => levelMax (fun l => X l θ) k) =
      (binaryLevel k).sup'
        ⟨List.replicate k false,mem_binaryLevel_iff_length_eq.mpr (List.length_replicate ..)⟩ fun l
          θ => |X l θ| := by
    funext θ
    exact (Finset.sup'_apply (C := fun _ : Θ => ℝ)
        ⟨List.replicate k false,mem_binaryLevel_iff_length_eq.mpr (List.length_replicate ..)⟩
          (fun l θ => |X l θ|) θ).symm
  rw [e]
  exact Finset.measurable_sup' _ fun l _ => continuous_abs.measurable.comp (hX l)

/-- The mean of the bound for the supremum of the levels J to K-1. -/
theorem lintegral_ofReal_tailBound_le {μ : Measure Θ} (hμ : μ univ ≤ 1) {X : List Bool → Θ → ℝ}
    (hX : ∀ l, Measurable (X l)) {J K : ℕ} {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 ≤ β)
    (h₁ : ∀ l : List Bool, l.length ∈ Finset.Ico J K → ∫⁻ θ, ENNReal.ofReal (Real.exp (√(l.length+1 : ℝ)*X l θ)) ∂μ ≤ ENNReal.ofReal (Real.exp (C*(l.length+1)+√(l.length+1 : ℝ)*(β*(√2)^l.length))))
    (h₂ : ∀ l : List Bool, l.length ∈ Finset.Ico J K → ∫⁻ θ, ENNReal.ofReal (Real.exp (-(√(l.length+1 : ℝ)*X l θ))) ∂μ ≤ ENNReal.ofReal (Real.exp (C*(l.length+1)+√(l.length+1 : ℝ)*(β*(√2)^l.length)))) :
    ∫⁻ θ, ENNReal.ofReal (tailBound (fun l => X l θ) J K) ∂μ ≤ ENNReal.ofReal ((C+2)*(∑ k ∈ Finset.Ico J K, √(k+1 : ℝ)/(√2)^k)+β*(K-J : ℕ)) := by
  have hp (k : ℕ) : (0 : ℝ) < 2*(√2)^k := by positivity
  have hs (k : ℕ) : (0 : ℝ) < (√2)^k := by positivity
  have m (k : ℕ) : Measurable fun θ => ENNReal.ofReal (levelMax (fun l => X l θ) k/(2*(√2)^k)) := by
    exact ((measurable_levelMax hX k).div_const _).ennreal_ofReal
  have p (θ : Θ) : ENNReal.ofReal (tailBound (fun l => X l θ) J K) = ∑ k ∈ Finset.Ico J K, ENNReal.ofReal (levelMax (fun l => X l θ) k/(2*(√2)^k)) := by
    exact ENNReal.ofReal_sum_of_nonneg fun k _ => div_nonneg (levelMax_nonneg _ k) (hp k).le
  have b (k : ℕ) (hk : k ∈ Finset.Ico J K) : ∫⁻ θ, ENNReal.ofReal (levelMax (fun l => X l θ) k/(2*(√2)^k)) ∂μ ≤ ENNReal.ofReal ((C+2)*(√(k+1 : ℝ)/(√2)^k)+β) := by
    have h :=
        lintegral_ofReal_levelMax_le hμ hX (k := k) hC (b := β*(√2)^k) (by positivity)
          (fun l hl => by subst hl; exact h₁ l hk) (fun l hl => by subst hl; exact h₂ l hk)
    have e : ∀ θ, ENNReal.ofReal (levelMax (fun l => X l θ) k/(2*(√2)^k)) = ENNReal.ofReal (2*(√2)^k)⁻¹*ENNReal.ofReal (levelMax (fun l => X l θ) k) := fun θ => by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (hp k).le),div_eq_inv_mul]
    simp only [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul' le_rfl h).trans ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (hp k).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e₁ : (2*(√2)^k)⁻¹*((C+2)*√(k+1 : ℝ)+β*(√2)^k) = ((C+2)*(√(k+1 : ℝ)/(√2)^k)+β)/2 := by field_simp
    rw [e₁]
    have : 0 ≤ (C+2)*(√(k+1 : ℝ)/(√2)^k)+β := by positivity
    linarith
  calc ∫⁻ θ, ENNReal.ofReal (tailBound (fun l => X l θ) J K) ∂μ = ∫⁻ θ, ∑ k ∈ Finset.Ico J K, ENNReal.ofReal (levelMax (fun l => X l θ) k/(2*(√2)^k)) ∂μ := lintegral_congr p
    _ = ∑ k ∈ Finset.Ico J K, ∫⁻ θ, ENNReal.ofReal (levelMax (fun l => X l θ) k/(2*(√2)^k)) ∂μ := lintegral_finsetSum _ fun k _ => m k
    _ ≤ ∑ k ∈ Finset.Ico J K, ENNReal.ofReal ((C+2)*(√(k+1 : ℝ)/(√2)^k)+β) := Finset.sum_le_sum b
    _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,mul_comm β]

theorem summable_level : Summable fun k : ℕ => √(k+1 : ℝ)/(√2)^k := by
  have h : Summable fun k : ℕ => (k+1 : ℝ)*(1/√2)^k := by
    have hr : ‖(1/√2 : ℝ)‖ < 1 := by
      rw [Real.norm_eq_abs,abs_of_pos (by positivity),div_lt_one (by positivity)]
      exact Real.lt_sqrt_of_sq_lt (by norm_num)
    have h₁ := (summable_pow_mul_geometric_of_norm_lt_one 1 hr).add (summable_geometric_of_norm_lt_one hr)
    refine h₁.congr fun k => ?_
    ring
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) h
  rw [div_pow,one_pow,mul_one_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  exact Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩

end NonparametricBayes.TentTail
end
