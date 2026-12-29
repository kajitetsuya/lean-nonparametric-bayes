/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.KLLayers
public import NonparametricBayes.Contraction.RemainingMass

/-! # Local entropy contraction with only first log moments
GV (2017), Theorem 8.11, pp. 200–202, with a general experiment.
The main witness provides only KL control. No variance bound is needed
there. The separate residual may use either criterion of Theorem 8.20.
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

/-- Local mass growth at half the testing exponent suffices even at
bounded information. Rejection of the residual uses a separate argument
and can be proved with a different witness. -/
theorem contracts_of_kl_bands (hR : ∀ i, IsPosterior (π i) (K i) (R i))
    (d : ∀ i, Θ i → ℝ) (hd : ∀ i, Measurable (d i))
    (S : ∀ i, Set (Θ i)) (hs : ∀ i, MeasurableSet (S i))
    (hoff : Rejects l P R (fun i => (S i)ᶜ))
    {r v : ι → ℝ} {c b : ℝ} (hc : 0 < c) (hb : 0 < b)
    (hr : ∀ᶠ i in l, 0 < r i) (hv : ∀ᶠ i in l, b ≤ v i)
    (J : ℕ)
    (h : ∀ᶠ i in l, ∃ W : Set (Θ i), MeasurableSet W ∧ 0 < π i W ∧
      (∀ θ ∈ W, FiniteKL (P i) (K i θ) ∧ (kl (P i) (K i θ)).toReal ≤ v i) ∧
      (∀ j : ℕ, J ≤ j → HasTestCover (P i) (K i) (band (S i) (d i) (j*r i))
        (v i) (6*c*v i*j^2)) ∧
      ∀ j : ℕ, J ≤ j → π i (band (S i) (d i) (j*r i)) ≤
        π i W * ENNReal.ofReal (Real.exp (3*c*v i*j^2))) :
    Contracts l P R (fun i θ => ENNReal.ofReal (d i θ)) (fun i => ENNReal.ofReal (r i)) := by
  intro M hM
  let m := fun i => ⌊M i / 2⌋₊
  have hm : Tendsto m l atTop := tendsto_nat_floor_atTop.comp
    (hM.atTop_div_const (by norm_num : (0:ℝ) < 2))
  obtain ⟨ht,hv'⟩ := layerScale_tendsto hc hb hm hv
  let A := fun i => {θ | θ ∈ S i ∧ (m i:ℝ)*r i < d i θ}
  have ha (i) : MeasurableSet (A i) := (hs i).inter (measurableSet_lt measurable_const (hd i))
  have hu : Rejects l P R A := by
    have hl := layerSeries_tendsto ht
    have h₂ := ENNReal.Tendsto.mul (tendsto_const_nhds (x := (2:ℝ≥0∞)))
      (Or.inl (by norm_num)) hl (Or.inr (by finiteness))
    have hlim := (hl.add (tendsto_layerScale_kl_error hc hb hm hv)).add h₂
    rw [mul_zero,zero_add,zero_add] at hlim
    apply rejects_of_mean ha
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun _ => bot_le) ?_
    filter_upwards [h,hr,hv',ht.eventually (eventually_gt_atTop 0),hm.eventually (eventually_ge_atTop J),
      hm.eventually (eventually_gt_atTop 0)] with i hi he hvt hti hj hm'
    obtain ⟨W,hW,hw,hk,hT,hp⟩ := hi
    let U := shell (S i) (d i) (m i*r i)
    refine (hR i).risk_layers_kl_le (ha i) hW hw hti hk (U := U) ?_ ?_
      (layerTests_of_bands he hj hvt hT) (measure_shell_le_of_bands he hj hp)
    · intro k
      exact (hs i).inter ((measurableSet_lt measurable_const (hd i)).inter
        (measurableSet_le (hd i) measurable_const))
    · intro θ hθ
      have hpos : 0 < (m i : ℝ)*r i := by positivity
      obtain ⟨k,hh,_⟩ := shell_exists (S := S i) hpos hθ.1 (j := 1) le_rfl
        (d := d i) (θ := θ) (by simpa using hθ.2)
      exact mem_iUnion.mpr ⟨k,hh⟩
  apply (hu.union hoff).mono
  filter_upwards [hr,hM.eventually (eventually_gt_atTop 0)] with i he hmi
  intro θ hθ
  by_cases hθs : θ ∈ S i
  · left
    refine ⟨hθs,?_⟩
    have hlt : (m i : ℝ) < M i :=
      (Nat.floor_le (by positivity : 0 ≤ M i / 2)).trans_lt (by linarith)
    have hle : ENNReal.ofReal (M i * r i) ≤ ENNReal.ofReal (d i θ) := by
      rw [ENNReal.ofReal_mul hmi.le]
      exact hθ
    apply (mul_lt_mul_of_pos_right hlt he).trans_le
    exact le_of_not_gt fun hbad =>
      ((ENNReal.ofReal_lt_ofReal_iff (mul_pos hmi he)).mpr hbad).not_ge hle
  exact Or.inr hθs

end NonparametricBayes
