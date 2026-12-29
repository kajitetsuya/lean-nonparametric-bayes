/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.MomentInterpolation

/-! # Recovering coefficients with a polynomial moment table
GV (2017), Lemma E.6, pp. 552–553. A square table reproducing
the monomials makes the local coordinates unique. Prescribing
the moments in a column then gives a dual for that coefficient.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NonparametricBayes
variable {n : ℕ} {B : Fin n → ℝ → ℝ} {w : Fin n → Fin n → ℝ}

def powerTableMap (w : Fin n → Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun v i := ∑ k, v k*w k i
  map_add' a b := by ext; simp [add_mul,Finset.sum_add_distrib]
  map_smul' a b := by ext; simp [Finset.mul_sum,mul_assoc]

def PowerTable (B : Fin n → ℝ → ℝ) (w : Fin n → Fin n → ℝ) : Prop :=
  ∀ k : Fin n, ∀ x ∈ Ico (0:ℝ) 1, (∑ i, w k i*B i x) = x^k.val

theorem PowerTable.surjective (h : PowerTable B w) : Function.Surjective (powerTableMap w) := by
  apply LinearMap.surjective_of_injective
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  apply monomialSum_injective_zero
  unfold unitBase
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (measurableSet_Ico (a := (0:ℝ)) (b := 1))] with x hx
  have he (i : Fin n) : (∑ k, v k*w k i) = 0 := congrFun hv i
  change (∑ k, v k*x^k.val) = 0
  simp_rw [← h _ x hx,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,he,zero_mul,Finset.sum_const_zero]

theorem PowerTable.eq_ite (h : PowerTable B w) (i : Fin n) (u : Fin n → ℝ)
    (he : ∀ k, (∑ j, w k j*u j) = w k i) (j : Fin n) :
    u j = if i = j then 1 else 0 := by
  obtain ⟨v,hv⟩ := h.surjective (fun l => if l = j then 1 else 0)
  have hh (l : Fin n) : (∑ k, v k*w k l) = if l = j then 1 else 0 := congrFun hv l
  calc
    u j = ∑ l, (∑ k, v k*w k l)*u l := by simp [hh]
    _ = ∑ k, v k*(∑ l, w k l*u l) := by
      simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
      rw [Finset.sum_comm]
    _ = _ := by simp_rw [he,hh]

theorem PowerTable.integral_unitBase_eq_ite (h : PowerTable B w) (i : Fin n) (g : ℝ → ℝ)
    (hg : ∀ k : Fin n, (∫ x, g x*x^k.val ∂unitBase) = w k i)
    (hi : ∀ j, Integrable (fun x => g x*B j x) unitBase) (j : Fin n) :
    (∫ x, g x*B j x ∂unitBase) = if i = j then 1 else 0 := by
  refine h.eq_ite i (fun l => ∫ x, g x*B l x ∂unitBase) ?_ j
  intro k
  have ht (l : Fin n) := (hi l).const_mul (w k l)
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun l _ => ht l),← hg]
  apply integral_congr_ae
  unfold unitBase
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (measurableSet_Ico (a := (0:ℝ)) (b := 1))] with x hx
  rw [← h k x hx,Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

end NonparametricBayes
