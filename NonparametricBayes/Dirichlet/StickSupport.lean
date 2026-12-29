/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.Stick

/-! # Full support of stick weights
GV (2017), Lemma 3.4, p. 31. The allocation map is onto the infinite
simplex. Product neighborhoods of breaks suffice for positive probability
of arbitrary ℓ¹ neighborhoods of weights. Exhaustion is not needed for
nearby draws, which may leave a positive remainder.
-/
@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
namespace NonparametricBayes

theorem continuous_stickWeight : Continuous stickWeight := by
  apply continuous_pi
  intro i
  unfold stickWeight stickRemainder
  fun_prop

/-- Explicit inverse, using zero after the first exhaustive break. -/
theorem exists_stickWeight_surjective {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : HasSum p 1) :
    ∃ v : ℕ → ℝ, (∀ i, v i ∈ Icc 0 1) ∧ stickWeight v = p := by
  let r := fun n => 1 - ∑ i ∈ Finset.range n, p i
  let v := fun n => p n / r n
  have hle (n) : p n ≤ r n := by
    have hu := hs.summable.sum_le_tsum (Finset.range (n+1)) (fun i _ => hp i)
    rw [hs.tsum_eq, Finset.sum_range_succ] at hu
    unfold r
    linarith
  have hn (n) := (hp n).trans (hle n)
  have he (n) : r n * v n = p n := by
    by_cases h : r n = 0
    · exact (show r n * v n = 0 by rw [h,zero_mul]).trans
        (le_antisymm (hp n) ((hle n).trans_eq h))
    exact mul_div_cancel₀ _ h
  have hv (n) : v n ∈ Icc 0 1 :=
    ⟨div_nonneg (hp n) (hn n), div_le_one_of_le₀ (hle n) (hn n)⟩
  have hr (n) : stickRemainder v n = r n := by
    induction n with
    | zero => simp [stickRemainder, r]
    | succ n ih =>
      rw [stickRemainder_succ, ih, mul_sub, mul_one, he]
      simp only [r, Finset.sum_range_succ]
      ring
  exact ⟨v, hv, funext fun i => by rw [stickWeight, hr, he]⟩

/-- A finite overlap certificate controls the whole variation norm, even
when the second vector is only a subprobability. -/
theorem l1_le_of_prefix_overlap {p q : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hs : HasSum p 1) {a : ℝ} (ht : HasSum q a) (ha : a ≤ 1) (n : ℕ) :
    (∑' i, |p i - q i|) ≤ 2 - 2 * ∑ i ∈ Finset.range n, min (p i) (q i) := by
  have hh : Summable (fun i => min (p i) (q i)) :=
    Summable.of_nonneg_of_le (fun i => le_min (hp i) (hq i)) (fun i => min_le_left _ _) hs.summable
  have he : (fun i => |p i - q i|) = fun i => p i + q i - 2 * min (p i) (q i) := by
    funext i
    rcases le_total (p i) (q i) with h|h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  rw [he, ((hs.add ht).sub (hh.hasSum.mul_left 2)).tsum_eq]
  have hle := hh.sum_le_tsum (Finset.range n) (fun i _ => le_min (hp i) (hq i))
  linarith

/-- Full product support for the breaks gives ℓ¹ support at every probability
vector. Positive probability can be witnessed by a measurable open cylinder
neighborhood if the breaks are measurable. -/
theorem stick_l1_support {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {V : Ω → ℕ → ℝ}
    (hv : ∀ᵐ ω ∂P, ∀ i, V ω i ∈ Icc 0 1)
    (hf : ∀ v : ℕ → ℝ, (∀ i, v i ∈ Icc 0 1) → ∀ U ∈ 𝓝 v, 0 < P (V ⁻¹' U))
    {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : HasSum p 1) {ε : ℝ} (hε : 0 < ε) :
    0 < P {ω | (∑' i, |p i - stickWeight (V ω) i|) < ε} := by
  obtain ⟨v,hv',he⟩ := exists_stickWeight_surjective hp hs
  obtain ⟨n,hn⟩ := (hs.tendsto_sum_nat.eventually
    (Ioi_mem_nhds (show 1 - ε/2 < 1 by linarith))).exists
  let F := fun z => ∑ i ∈ Finset.range n, min (p i) (stickWeight z i)
  have hc : Continuous F := continuous_finsetSum _ fun i _ =>
    continuous_const.min ((continuous_apply i).comp continuous_stickWeight)
  have hF : 1 - ε/2 < F v := by simpa [F, he] using hn
  have hpos := hf v hv' _ (hc.continuousAt (Ioi_mem_nhds hF))
  refine hpos.trans_le (measure_mono_ae ?_)
  filter_upwards [hv] with ω hw hω
  have hh : 1 - ε/2 < F (V ω) := hω
  have ha : 1 - (⨅ n, stickRemainder (V ω) n) ≤ 1 :=
    sub_le_self _ (le_ciInf fun i => (stickRemainder_mem hw i).1)
  have hd := l1_le_of_prefix_overlap hp (stickWeight_nonneg hw) hs (stickWeight_hasSum hw) ha n
  change (∑' i, |p i - stickWeight (V ω) i|) < ε
  unfold F at hh
  linarith

end NonparametricBayes
