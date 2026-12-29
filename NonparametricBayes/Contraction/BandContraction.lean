/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.BandRisk
public import NonparametricBayes.Contraction.RemainingMass

/-! # Local contraction from prior-weighted tests
GV (2017), Theorems 8.19 and 8.23, pp. 207–209. The evidence
witness need only control joint KL. The scale may stay bounded
away from zero without tending to infinity.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger
variable {ι : Type*} {l : Filter ι}
variable {X Θ : ι → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Θ i)]
    [∀ i, MeasurableSpace.CountableOrCountablyGenerated (Θ i) (X i)]
    {P : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)]
    {π : ∀ i, Measure (Θ i)} [∀ i, IsFiniteMeasure (π i)]
    {K : ∀ i, Kernel (Θ i) (X i)} [∀ i, IsMarkovKernel (K i)]
    {R : ∀ i, Kernel (X i) (Θ i)} [∀ i, IsMarkovKernel (R i)]

theorem rejects_sieve_of_band_costs (hR : ∀ i, IsPosterior (π i) (K i) (R i))
    (d : ∀ i, Θ i → ℝ) (hd : ∀ i, Measurable (d i))
    (S : ∀ i, Set (Θ i)) (hs : ∀ i, MeasurableSet (S i))
    {r v : ι → ℝ} {c b : ℝ} (hc : 0 < c) (hb : 0 < b)
    (hr : ∀ᶠ i in l, 0 < r i) (hv : ∀ᶠ i in l, b ≤ v i)
    (J : ℕ)
    (h : ∀ᶠ i in l, ∃ W : Set (Θ i), MeasurableSet W ∧ 0 < π i W ∧
      (∀ θ ∈ W, FiniteKL (P i) (K i θ) ∧ (kl (P i) (K i θ)).toReal ≤ v i) ∧
      BandCosts (P i) (K i) (π i) W (S i) (d i) (r i) (v i) c J) :
    ∀ M : ι → ℝ, Tendsto M l atTop →
      Rejects l P R (fun i => {θ | θ ∈ S i ∧ M i*r i ≤ d i θ}) := by
  intro M hM
  let m := fun i => ⌊M i / 2⌋₊
  have hm : Tendsto m l atTop := tendsto_nat_floor_atTop.comp
    (hM.atTop_div_const (by norm_num : (0:ℝ) < 2))
  obtain ⟨ht,hv'⟩ := layerScale_tendsto hc hb hm hv
  let A := fun i => {θ | θ ∈ S i ∧ (m i:ℝ)*r i < d i θ}
  have ha (i) : MeasurableSet (A i) := (hs i).inter (measurableSet_lt measurable_const (hd i))
  have hu : Rejects l P R A := by
    have hl := layerSeries_tendsto ht
    have hlim := (hl.add (tendsto_layerScale_kl_error hc hb hm hv)).add hl
    rw [zero_add,zero_add] at hlim
    apply rejects_of_mean ha
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun _ => bot_le) ?_
    filter_upwards [h,hr,hv',ht.eventually (eventually_gt_atTop 0),hm.eventually (eventually_ge_atTop J),
      hm.eventually (eventually_gt_atTop 0)] with i hi he hvt hti hj hm'
    obtain ⟨W,hW,hw,hk,hT⟩ := hi
    have hh := (hR i).lintegral_le_layerSeries (hs i) (hd i) hw.ne' hT he hj hm' hti hvt le_rfl
      (measurable_ratio (P i) (K i)).lintegral_prod_right
        (withDensity_lintegral_ratio_le_bind _ _ _)
    refine hh.trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
    rw [ENNReal.ofReal_div_of_pos (add_pos hti hti)]
    exact measure_lintegral_lt_le_of_kl (π := π i) (measurable_ratio _ _) hW
      (fun θ _ => ratio_ae _ _ θ) (add_pos hti hti) hk
  apply hu.mono
  filter_upwards [hr,hM.eventually (eventually_gt_atTop 0)] with i he hmi
  intro θ hθ
  have hlt : (m i : ℝ) < M i :=
    (Nat.floor_le (by positivity : 0 ≤ M i / 2)).trans_lt (by linarith)
  exact ⟨hθ.1,(mul_lt_mul_of_pos_right hlt he).trans_le hθ.2⟩

theorem contracts_of_band_costs (hR : ∀ i, IsPosterior (π i) (K i) (R i))
    (d : ∀ i, Θ i → ℝ) (hd : ∀ i, Measurable (d i))
    (S : ∀ i, Set (Θ i)) (hs : ∀ i, MeasurableSet (S i))
    (hoff : Rejects l P R (fun i => (S i)ᶜ))
    {r v : ι → ℝ} {c b : ℝ} (hc : 0 < c) (hb : 0 < b)
    (hr : ∀ᶠ i in l, 0 < r i) (hv : ∀ᶠ i in l, b ≤ v i)
    (J : ℕ)
    (h : ∀ᶠ i in l, ∃ W : Set (Θ i), MeasurableSet W ∧ 0 < π i W ∧
      (∀ θ ∈ W, FiniteKL (P i) (K i θ) ∧ (kl (P i) (K i θ)).toReal ≤ v i) ∧
      BandCosts (P i) (K i) (π i) W (S i) (d i) (r i) (v i) c J) :
    Contracts l P R (fun i θ => ENNReal.ofReal (d i θ)) (fun i => ENNReal.ofReal (r i)) := by
  intro M hM
  have hu := rejects_sieve_of_band_costs hR d hd S hs hc hb hr hv J h M hM
  apply (hu.union hoff).mono
  filter_upwards [hr,hM.eventually (eventually_gt_atTop 0)] with i he hmi
  intro θ hθ
  by_cases hθs : θ ∈ S i
  · left
    refine ⟨hθs,?_⟩
    have hle : ENNReal.ofReal (M i * r i) ≤ ENNReal.ofReal (d i θ) := by
      rw [ENNReal.ofReal_mul hmi.le]
      exact hθ
    exact le_of_not_gt fun hbad =>
      ((ENNReal.ofReal_lt_ofReal_iff (mul_pos hmi he)).mpr hbad).not_ge hle
  exact Or.inr hθs

end NonparametricBayes
