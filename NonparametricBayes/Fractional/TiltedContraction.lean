/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.TiltedLimit

/-! # Contraction under misspecification
GV (2017), Theorem 8.36, pp. 220–221. Arbitrary diverging
multipliers under information bounded below, and fixed sufficiently
large multipliers when testing information diverges.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes
variable {I : Type*} {L : Filter I} {X Θ : I → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Θ i)]
    {n : I → ℕ} {P : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)]
    {π : ∀ i, Measure (Θ i)} [∀ i, IsFiniteMeasure (π i)]
    {q : ∀ i, Θ i → X i → ℝ} {W S : ∀ i, Set (Θ i)} {d : ∀ i, Θ i → ℝ}
    {u r : I → ℝ} {δ : I → ℝ≥0∞} {J : ℕ}
    (F : ∀ i, Kernel (Fin (n i) → X i) (Θ i)) [∀ i, IsMarkovKernel (F i)]
    (hm : ∀ i, Measurable (Function.uncurry (q i)))
    (hs : ∀ i, MeasurableSet (S i)) (hd : ∀ i, Measurable (d i))
    (hδ : Tendsto δ L (𝓝 0))
    (h : ∀ᶠ i in L, TiltedRow (P i) (π i) (q i) (n i) (W i) (S i) (d i) (u i) (r i) (δ i) J)

include h hs hδ hd

theorem contracts_tilted :
    Contracts L (fun i => sampleLaw (P i) (n i))
      (fun i => updateKernel (π i) (repeatedWeight (q i) (n i)) (repeatedWeight_measurable (hm i) _) (F i))
      (fun i θ => ENNReal.ofReal (d i θ)) (fun i => ENNReal.ofReal (r i)) := by
  intro M hM
  let m := fun i => ⌊M i / 3⌋₊
  have hmt : Tendsto m L atTop := tendsto_nat_floor_atTop.comp
    (hM.atTop_div_const (by norm_num : (0:ℝ) < 3))
  have hv : ∀ᶠ i in L, 1 ≤ (n i:ℝ)*(r i)^2 := by
    filter_upwards [h] with i hi
    exact hi.2.2.2.1.trans (mul_le_mul_of_nonneg_left hi.2.2.1 (Nat.cast_nonneg _))
  obtain ⟨ht,hv'⟩ := layerScale_tendsto (by norm_num : (0:ℝ)<1/24) zero_lt_one hmt hv
  have hj := (hmt.eventually (eventually_ge_atTop J)).and (hmt.eventually (eventually_gt_atTop 0))
  refine (rejects_tilted_scale F hm hs hd hδ h m hj hv' ht).mono ?_
  filter_upwards [h,hM.eventually (eventually_gt_atTop 0)] with i hi hmi
  intro θ hθ
  have hlt : 2*(m i:ℝ) < M i := by
    linarith [show (m i:ℝ) ≤ M i/3 from Nat.floor_le (by positivity)]
  have hle : ENNReal.ofReal (M i * r i) ≤ ENNReal.ofReal (d i θ) := by
    rw [ENNReal.ofReal_mul hmi.le]
    exact hθ
  have hu : M i * r i ≤ d i θ := le_of_not_gt fun hbad =>
    ((ENNReal.ofReal_lt_ofReal_iff (mul_pos hmi hi.1)).mpr hbad).not_ge hle
  change 2*((m i:ℝ)*r i) < d i θ
  rw [← mul_assoc]
  exact (mul_lt_mul_of_pos_right hlt hi.1).trans_le hu

theorem rejects_tilted_fixed (ht : Tendsto (fun i => (n i:ℝ)*(r i)^2) L atTop) :
    ∀ᶠ M : ℝ in atTop, Rejects L (fun i => sampleLaw (P i) (n i))
      (fun i => updateKernel (π i) (repeatedWeight (q i) (n i)) (repeatedWeight_measurable (hm i) _) (F i))
      (fun i => {θ | M*r i ≤ d i θ}) := by
  let m := max J 5
  have hm' : 0 < m := by unfold m;omega
  have he : 1 ≤ (1/24:ℝ)*(m:ℝ)^2 := by
    have hu : 5 ≤ (m:ℝ) := by exact_mod_cast (le_max_right J 5)
    nlinarith
  have hv : ∀ᶠ i in L, n i*(r i)^2 ≤ layerScale (1/24) (n i*(r i)^2) m :=
    Eventually.of_forall fun i => le_mul_of_one_le_left (by positivity) he
  have hm'' := rejects_tilted_scale F hm hs hd hδ h (fun _ => m)
    (Eventually.of_forall fun _ => ⟨le_max_left _ _,hm'⟩) hv
    (ht.const_mul_atTop (zero_lt_one.trans_le he))
  filter_upwards [eventually_gt_atTop (2*(m:ℝ))] with M hM
  refine hm''.mono ?_
  filter_upwards [h] with i hi
  intro θ hθ
  change 2*((m:ℝ)*r i) < d i θ
  rw [← mul_assoc]
  exact (mul_lt_mul_of_pos_right hM hi.1).trans_le hθ

end NonparametricBayes
