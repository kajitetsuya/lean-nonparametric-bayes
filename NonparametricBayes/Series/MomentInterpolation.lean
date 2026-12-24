/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.UniformGrid
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Prescribing the moments of a polynomial
GV (2017), Appendix E.2, Lemma E.6, pp. 552–553.
This auxiliary result supplies a continuous density for a
local coefficient functional. The density can be signed.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NonparametricBayes

variable {n : ℕ}

def monomialSum (v : Fin n → ℝ) (x : ℝ) : ℝ := ∑ i, v i*x^i.val

theorem monomialSum_continuous (v : Fin n → ℝ) : Continuous (monomialSum v) := by
  unfold monomialSum
  fun_prop

theorem integrable_unitBase {f : ℝ → ℝ} (hf : Continuous f) : Integrable f unitBase :=
  hf.integrableOn_Icc.mono_set Ico_subset_Icc_self

theorem monomialSum_injective_zero (v : Fin n → ℝ) (h : monomialSum v =ᵐ[unitBase] 0) :
    v = 0 := by
  have he := Measure.eqOn_Ico_of_ae_eq (μ := (volume : Measure ℝ)) (a := 0) (b := 1)
    h (monomialSum_continuous v).continuousOn continuous_const.continuousOn
  let p : Fin n → ℝ := fun i => i.val/((n:ℝ)+1)
  have hp : Function.Injective p := by
    intro i j hij
    apply Fin.ext
    exact_mod_cast (div_left_inj₀ (by positivity : (n:ℝ)+1 ≠ 0)).mp hij
  apply Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hp
  intro j
  apply he
  refine ⟨by unfold p; positivity,?_⟩
  rw [show p j = j.val/((n:ℝ)+1) by rfl,div_lt_iff₀ (by positivity),one_mul]
  exact lt_add_of_lt_of_nonneg (Nat.cast_lt.mpr j.isLt) zero_le_one

def monomialMoments (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun v j := ∫ x, monomialSum v x*x^j.val ∂unitBase
  map_add' u v := by
    ext j
    have he (x : ℝ) : monomialSum (u+v) x = monomialSum u x+monomialSum v x := by
      simp only [monomialSum,Pi.add_apply,add_mul,Finset.sum_add_distrib]
    simp only [he,add_mul,Pi.add_apply]
    exact integral_add
      (integrable_unitBase ((monomialSum_continuous u).mul (continuous_id.pow _)))
      (integrable_unitBase ((monomialSum_continuous v).mul (continuous_id.pow _)))
  map_smul' a v := by
    ext j
    have he (x : ℝ) : monomialSum (a • v) x = a*monomialSum v x := by
      simp only [monomialSum,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
    simp only [he,mul_assoc,integral_const_mul,RingHom.id_apply,Pi.smul_apply,smul_eq_mul]

theorem monomialMoments_injective (n : ℕ) : Function.Injective (monomialMoments n) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  have hc := monomialSum_continuous v
  have he (i : Fin n) : (∫ x, monomialSum v x*x^i.val ∂unitBase) = 0 := congrFun hv i
  have hs (x : ℝ) : monomialSum v x ^ 2 =
      ∑ i, v i*(monomialSum v x*x^i.val) := by
    rw [pow_two]
    conv_lhs => rhs; unfold monomialSum
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hz : (∫ x, monomialSum v x ^ 2 ∂unitBase) = 0 := by
    simp_rw [hs]
    rw [integral_finsetSum _ (fun i _ => integrable_unitBase (by fun_prop))]
    simp [integral_const_mul,he]
  have ha := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
    (integrable_unitBase (hc.pow 2))).mp hz
  apply monomialSum_injective_zero
  filter_upwards [ha] with x hx
  exact sq_eq_zero_iff.mp hx

theorem exists_moment_polynomial (b : Fin n → ℝ) :
    ∃ g : ℝ → ℝ, Continuous g ∧ ∀ j : Fin n, (∫ x, g x*x^j.val ∂unitBase) = b j := by
  obtain ⟨v,hv⟩ := LinearMap.surjective_of_injective (monomialMoments_injective n) b
  exact ⟨monomialSum v,monomialSum_continuous v,fun j => congrFun hv j⟩

end NonparametricBayes
