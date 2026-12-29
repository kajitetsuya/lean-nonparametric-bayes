/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.RowExchange

/-! # A dimension-sensitive matrix bound under a compact row envelope
Rosa, arXiv:2512.20503v1, Theorem 2. This form covers dependent coordinates within a row
and arbitrary positive semidefinite summands satisfying a quadratic
bound. The spectral event is specified by inclusion, up to null sets.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.EmpiricalGram

open Matrix
attribute [local instance] isProbabilityMeasure_sample

variable {X T ι : Type*} [MeasurableSpace X] [TopologicalSpace T] [MeasurableSpace T]
    [SecondCountableTopology T] [BorelSpace T]
    {P : Measure X} [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι]
    {K : Set T} {n : ℕ} {R s θ : ℝ} {f : X → T} {V : T → Matrix ι ι ℝ}

theorem gram_le (hn : 0 < n) (ht : θ ∈ Ioc (0:ℝ) 1) (hs : 0 < s) (hr : 0 < R)
    (hK : IsCompact K) (hf : Measurable f) (hb : ∀ᵐ x ∂P, f x ∈ K) (hv : Continuous V)
    (hV : ∀ᵐ x ∂P, GoodRow R (V (f x)))
    (hS : (s • (1 : Matrix ι ι ℝ)-average P (V ∘ f)).PosSemidef)
    (hj : (Fintype.card ι:ℝ) ≤ exp (exponent n θ s R / 800))
    {A : Set (Fin n → X)} (ha : ∀ᵐ x ∂sample P n, x ∈ A →
      ∀ h : (centered (average P (V ∘ f)) (V ∘ f) x).IsHermitian,
        ∃ i, (n:ℝ)*θ*s/2 ≤ |h.eigenvalues i|) :
    sample P n A ≤ ENNReal.ofReal (exp (1-exponent n θ s R/800)) := by
  let S := average P (V ∘ f)
  let Y := centered (n := n) S V
  have hy : Continuous Y := by
    unfold Y centered
    exact continuous_finsetSum _ fun i _ => (hv.comp (continuous_apply i)).sub continuous_const
  have h₁ (i : Fin n) : Continuous (fun x : Fin n → T => V (x i)) :=
    hv.comp (continuous_apply i)
  have hu (i : Fin n) : Continuous (fun x : (Fin n → T) × T => V (x.1 i)) :=
    (h₁ i).comp continuous_fst
  have hw (k : ℕ) : Continuous (fun x : (Fin n → T) × T => Y x.1 ^ k) :=
    (hy.comp continuous_fst).pow k
  have h₂ : ∀ i j, Integrable (fun x => (V ∘ f) x i j) P :=
    fun i j => integrable_compact_stat hK hf hb (hv.matrix_elem i j)
  suffices sample P n A ≤ ENNReal.ofReal
      (exp (1-exponent (Fintype.card (Fin n)) θ s R/800)) by simpa using this
  refine spectral_tail_le (U := fun i x => V (f (x i))) ht hs hr
    (by simpa using hn) hS (centered_hermitian (V := V ∘ f) (hV.mono fun _ h => h.1))
    (fun _ => rfl) ?_ ?_ ?_ (by simpa using hj) (by simpa using ha)
  · intro i k
    exact sample_integrable hK hf hb
      (((h₁ i).sub (continuous_const (y := S))).matrix_mul (hy.pow (2*k+1))).matrix_trace
  · intro i k
    exact sample_integrable hK hf hb
      (((h₁ i).matrix_mul (hy.pow (2*k))).matrix_trace.add
        ((continuous_const (y := S)).matrix_mul (hy.pow (2*k))).matrix_trace)
  intro i k
  refine integral_sample_le_factor (V := V ∘ f) hV h₂ i k ?_ ?_
  · exact augmented_integrable hK hf hb
      (((hu i).sub (hv.comp continuous_snd)).matrix_mul (hw (2*k+1))).matrix_trace
  exact augmented_integrable hK hf hb
    (((hu i).matrix_mul (hw (2*k))).matrix_trace.add
      ((hv.comp continuous_snd).matrix_mul (hw (2*k))).matrix_trace)

end NonparametricBayes.EmpiricalGram
