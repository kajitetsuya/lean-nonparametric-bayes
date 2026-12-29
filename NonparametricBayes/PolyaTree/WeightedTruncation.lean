/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.EnvelopeTransfer

/-! # From coordinate convergence to weighted uniform convergence
Castillo (2017), Theorem 3, pp. 2080–2081. Entries have any
index type and the relative weight need only vanish off finite
sets. The limit inherits the same envelope bound.
-/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → I → ℝ} {G : Ω → I → ℝ} {r w : I → ℝ}

/-- The ratio `Y i / w i` tends to zero off finite sets. -/
def WeightedNull (w Y : I → ℝ) := Tendsto (fun i => Y i / w i) cofinite (𝓝 0)

theorem weightedNull_of_bound (hw : ∀ i, 0 < w i) (hr : WeightedNull w r)
    {Y : I → ℝ} {K : ℝ} (hb : ∀ i, |Y i| ≤ K*r i) : WeightedNull w Y := by
  have ht : Tendsto (fun i => K * (r i/w i)) cofinite (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := K)).mul hr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [neg_zero] using ht.neg) ht
  · intro i
    simpa only [neg_div,mul_div_assoc] using div_le_div_of_nonneg_right (abs_le.mp (hb i)).1 (hw i).le
  intro i
  simpa only [mul_div_assoc] using div_le_div_of_nonneg_right (abs_le.mp (hb i)).2 (hw i).le

def weightGap (w : I → ℝ) (ε : ℝ) (f g : Ω → I → ℝ) :=
  {ω | ∃ i, ε*w i < |f ω i - g ω i|}

theorem tendsto_gap [IsFiniteMeasure μ] (hm : ∀ n i, Measurable (fun ω => X n ω i))
    (ht : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => X n ω i) atTop (𝓝 (G ω i)))
    (hw : ∀ i, 0 < w i) {ε : ℝ} (he : 0 < ε) (s : Finset I) :
    Tendsto (fun n => μ {ω | ∃ i ∈ s, ε*w i < |X n ω i-G ω i|}) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    have hi : TendstoInMeasure μ (fun n ω => X n ω i) atTop (fun ω => G ω i) :=
      tendstoInMeasure_of_tendsto_ae (fun n => (hm n i).aestronglyMeasurable)
        (ht.mono fun _ h => h i)
    have hh := (tendstoInMeasure_iff_dist.mp hi (ε*w i) (mul_pos he (hw i))).add ih
    rw [zero_add] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => bot_le) ?_
    intro n
    refine (measure_mono ?_).trans (measure_union_le _ _)
    rintro ω ⟨j,hj,h⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact Or.inl (by simpa only [Real.dist_eq,mem_ofPred_eq] using h.le)
    exact Or.inr ⟨j,hj,h⟩

theorem EnvelopeTight.tendsto_measure_weightGap [IsFiniteMeasure μ] (hX : EnvelopeTight μ X r)
    (hm : ∀ n i, Measurable (fun ω => X n ω i))
    (ht : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => X n ω i) atTop (𝓝 (G ω i)))
    (hw : ∀ i, 0 < w i) (hr : WeightedNull w r) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => μ (weightGap w ε (X n) G)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun u hu => (not_lt_of_ge bot_le hu).elim,?_⟩
  intro u hu
  have hz : Tendsto (fun a : ℝ≥0∞ => a+a+a) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.add tendsto_id).add tendsto_id :
      Tendsto (fun a : ℝ≥0∞ => a+a+a) (𝓝 0) (𝓝 (0+0+0))).mono_left nhdsWithin_le_nhds
  have hp : ∀ᶠ a : ℝ≥0∞ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hu'⟩ := (hp.and (hz.eventually (gt_mem_nhds hu))).exists
  obtain ⟨K,hK,hb,hg⟩ := hX.exists_transfer ht (show 0 < δ from hδ)
  have ha : Tendsto (fun i => 2*K*(r i/w i)) cofinite (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := 2*K)).mul hr
  have hs : {i | ¬ 2*K*(r i/w i) < ε}.Finite := ha.eventually (gt_mem_nhds he)
  have hf := tendsto_gap hm ht hw he hs.toFinset
  filter_upwards [eventually_gt_atTop (0:ℕ),hf.eventually (gt_mem_nhds hδ)] with n hn hn'
  refine lt_of_le_of_lt ?_ hu'
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add (hb n hn) hg)) (le_of_lt hn')))
  rintro ω ⟨i,hi⟩
  by_cases hx : i ∈ hs.toFinset
  · exact Or.inr ⟨i,hx,hi⟩
  rw [Finite.mem_toFinset,mem_ofPred_eq,not_not] at hx
  rw [← mul_div_assoc,div_lt_iff₀ (hw i)] at hx
  left
  by_contra h
  have h₁ : |X n ω i| ≤ K*r i := le_of_not_gt fun hz => h (Or.inl ⟨i,hz⟩)
  have h₂ : |G ω i| ≤ K*r i := le_of_not_gt fun hz => h (Or.inr ⟨i,hz⟩)
  linarith [abs_sub (X n ω i) (G ω i)]

end NonparametricBayes
