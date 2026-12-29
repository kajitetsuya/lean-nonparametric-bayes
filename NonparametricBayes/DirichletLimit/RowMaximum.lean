/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.SquareEnvelope
public import NonparametricBayes.DirichletLimit.EnvelopeLaw

/-! # Measurable control of row maxima at the square-root scale
Ray and van der Vaart, EJS 15 (2021), Theorem 1, p. 2225 and Lemma 5, pp. 2234–2235. A second moment suffices without a higher moment.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LaplaceTransform

open BridgeLimit
open scoped Topology
variable {X Ω : Type*} {n : ℕ}

def cap (G : X → ℝ) (x : Fin n → X) :=
  ⨅ k : ℕ, √(width k ^ 2 + (n:ℝ)*empirical (excess k ∘ G) x)

theorem cap_nonneg (G : X → ℝ) (x : Fin n → X) : 0 ≤ cap G x :=
  le_ciInf fun _ => sqrt_nonneg _

theorem cap_le (G : X → ℝ) (x : Fin n → X) (k : ℕ) :
    cap G x ≤ √(width k ^ 2 + (n:ℝ)*empirical (excess k ∘ G) x) :=
  ciInf_le ⟨0,forall_mem_range.mpr fun _ => sqrt_nonneg _⟩ k

theorem le_cap (G : X → ℝ) (x : Fin n → X) (i : Fin n) : G (x i) ≤ cap G x :=
  (le_abs_self _).trans (le_ciInf fun k => empirical_sup_le x k i)

theorem tendsto_cap_div_sqrt {G : X → ℝ} {x : ∀ n, Fin n → X} {b : ℕ → ℝ}
    (he : ∀ k : ℕ, Tendsto (fun n => empirical (excess k ∘ G) (x n)) atTop (𝓝 (b k)))
    (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n => cap G (x n) / √n) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun n =>
    ha.trans_le (div_nonneg (cap_nonneg _ _) (sqrt_nonneg _)),?_⟩
  intro a ha
  obtain ⟨k,hk⟩ := (hb.sqrt.eventually (gt_mem_nhds
    (show √(0:ℝ) < a by simpa using ha))).exists
  have h := ((tendsto_const_nhds (x := width k ^ 2)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))).add (he k)
  rw [zero_add] at h
  filter_upwards [h.sqrt.eventually (gt_mem_nhds hk),eventually_gt_atTop 0] with n hn hp
  refine (div_le_div_of_nonneg_right (cap_le G (x n) k) (sqrt_nonneg _)).trans_lt ?_
  have h₀ : 0 ≤ empirical (excess k ∘ G) (x n) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => le_max_right _ _)
  rw [← sqrt_div (by positivity),add_div,mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)]
  exact hn

variable [MeasurableSpace X] [MeasurableSpace Ω] {G : X → ℝ}
    {Z : ℕ → Ω → X}

theorem row_measurable (hz : ∀ i, Measurable (Z i)) (hm : Measurable G) (n : ℕ) :
    Measurable (fun ω => empirical G (row Z n ω)) :=
  measurable_const.mul (Finset.measurable_sum _ fun i _ => hm.comp (hz i))

theorem cap_measurable (hz : ∀ i, Measurable (Z i)) (hm : Measurable G) (n : ℕ) :
    Measurable (fun ω => cap G (row Z n ω)) := by
  unfold cap
  refine Measurable.iInf fun k => ?_
  exact (measurable_const.add (measurable_const.mul
    (row_measurable hz (excess_measurable hm k) n))).sqrt

theorem ae_tendsto_cap_div_sqrt {μ : Measure Ω} {P : Measure X}
    (hme : ∀ i, MeasurePreserving (Z i) μ P) (hind : iIndepFun Z μ)
    (hm : Measurable G) (hi : Integrable (fun x => G x ^ 2) P) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => cap G (row Z n ω) / √n) atTop (𝓝 0) := by
  filter_upwards [ae_all_iff.mpr fun k => ae_tendsto_empirical hme hind
    (excess_measurable hm k) (excess_integrable hm hi k)] with ω hω
  exact tendsto_cap_div_sqrt (x := fun n => row Z n ω) hω (tendsto_integral_excess hm hi)

end NonparametricBayes.LaplaceTransform
