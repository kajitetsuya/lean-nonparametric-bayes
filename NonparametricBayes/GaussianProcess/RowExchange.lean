/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.TraceMean

/-! # The exchange inequality for an iid Gram sum
Rosa, arXiv:2512.20503v1, Theorem 2. Every exchange acts only on the augmented sample.
The auxiliary row is then integrated out by independence.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.EmpiricalGram

open Matrix
attribute [local instance] isProbabilityMeasure_sample

variable {X ι : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    [Fintype ι] [DecidableEq ι] {V : X → Matrix ι ι ℝ} {n : ℕ} {R : ℝ}

def centered (S : Matrix ι ι ℝ) (V : X → Matrix ι ι ℝ) (x : Fin n → X) :=
  ∑ i, (V (x i)-S)

omit [Fintype ι] [DecidableEq ι] in
theorem centered_hermitian (h : ∀ᵐ x ∂P, (V x).IsHermitian) :
    ∀ᵐ x ∂sample P n, (centered (average P V) V x).IsHermitian := by
  have he (i : Fin n) : ∀ᵐ x ∂sample P n, (V (x i)).IsHermitian :=
    (measurePreserving_eval (fun _ : Fin n => P) i).quasiMeasurePreserving.ae h
  filter_upwards [ae_all_iff.mpr he] with x hx
  unfold IsHermitian centered
  rw [conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => ((hx i).sub (average_hermitian h)).eq

theorem integral_sample_le_factor (hV : ∀ᵐ x ∂P, GoodRow R (V x))
    (hi : ∀ i j, Integrable (fun x => V x i j) P)
    (i : Fin n) (k : ℕ)
    (hw : Integrable (fun z => work (V (z.1 i)) (V z.2)
      (centered (average P V) V z.1) k) ((sample P n).prod P))
    (hc : Integrable (fun z => charge (V (z.1 i)) (V z.2)
      (centered (average P V) V z.1) k) ((sample P n).prod P)) :
    (∫ x, work (V (x i)) (average P V) (centered (average P V) V x) k ∂sample P n) ≤
      factor R k *
      (∫ x, charge (V (x i)) (average P V) (centered (average P V) V x) k ∂sample P n) := by
  let S := average P V
  let Y := fun z : (Fin n → X) × X => centered S V z.1
  let u := fun z : (Fin n → X) × X => V (z.1 i)
  let v := fun z : (Fin n → X) × X => V z.2
  have hf : MeasurePreserving Prod.fst ((sample P n).prod P) (sample P n) :=
    measurePreserving_fst
  have hu : ∀ᵐ z ∂(sample P n).prod P, GoodRow R (u z) :=
    hf.quasiMeasurePreserving.ae
      ((measurePreserving_eval (fun _ : Fin n => P) i).quasiMeasurePreserving.ae hV)
  have hy : ∀ᵐ z ∂(sample P n).prod P, (Y z).IsHermitian :=
    hf.quasiMeasurePreserving.ae (centered_hermitian (hV.mono fun _ h => h.1))
  have hd (z) : Y z-Y (replacement X i z) = u z-v z := by
    unfold Y centered u v
    simpa using replacement_sum (fun x => V x-S) i z
  have he := integral_work_le_factor (U := u) (V := v) (Y := Y) (measurePreserving_replacement P i)
    hu hy (fun z => congrArg V (replacement_apply i z).1)
    (fun z => congrArg V (replacement_apply i z).2.1) hd hw hc
  unfold u v Y S at he
  unfold sample at hw hc
  rw [integral_prod _ hw,integral_prod _ hc] at he
  simp only [integral_work_eq_work hi,integral_charge_eq_charge hi] at he
  exact he

end NonparametricBayes.EmpiricalGram
