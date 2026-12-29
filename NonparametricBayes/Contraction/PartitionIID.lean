/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.PartitionContraction

/-! # Metric partition theorem for independent replicates
GV (2017), Theorem 8.14, pp. 203–204. Restrict each test to its own
part of the bad region. The prior may charge the uncovered region.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

theorem rejects_partition_iid {I Θ X Y : Type*} [Countable I]
    [MeasurableSpace X] [MeasurableSpace Θ]
    [∀ n : ℕ, MeasurableSpace.CountableOrCountablyGenerated Θ (Fin n → X)]
    {P : Measure X} [IsProbabilityMeasure P]
    {π : ℕ → Measure Θ} [∀ n, IsProbabilityMeasure (π n)]
    {K : ∀ n : ℕ, Kernel Θ (Fin n → X)} [∀ n, IsMarkovKernel (K n)]
    {R : ∀ n : ℕ, Kernel (Fin n → X) Θ} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior (π n) (K n) (R n))
    (q : Θ → Measure X) [∀ θ, IsProbabilityMeasure (q θ)]
    (A W : ℕ → Set Θ) (S : ℕ → I → Set Θ) (ha : ∀ n, MeasurableSet (A n))
    {C : ℝ} (hc : 0 ≤ C) (ε : ℕ → ℝ) (ht : Tendsto (fun n : ℕ => n*(ε n)^2) atTop atTop)
    (hw : ∀ᶠ n : ℕ in atTop, MeasurableSet (W n) ∧
      ENNReal.ofReal (Real.exp (-(C*(n*(ε n)^2)))) ≤ π n (W n))
    (hm : ∀ᶠ n in atTop, ∀ θ ∈ W n, K n θ = sampleLaw (q θ) n ∧
      InKLRegion P (q θ) (ENNReal.ofReal ((ε n)^2)) (ENNReal.ofReal ((ε n)^2)))
    (hu : ∀ᶠ n in atTop, (A n ⊆ ⋃ i, S n i) ∧ ∀ i, MeasurableSet (S n i))
    (d : Θ → Θ → ℝ) (e : Y → Θ → ℝ) (r : ℕ → ℝ) (F : ℕ → I → Finset Y)
    (htri : ∀ᶠ n in atTop, ∀ i, ∀ y, ∀ x ∈ S n i, ∀ z ∈ S n i, d x z ≤ e y x + e y z)
    (hn : ∀ᶠ n in atTop, ∀ i, π n (S n i) = 0 ∨ StrictNet (S n i) e (r n/2) (F n i))
    (hcost : ∀ᶠ n : ℕ in atTop, (∑' i, ((F n i).card * π n (S n i))^(1/2:ℝ)) ≤
      ENNReal.ofReal (Real.exp (n*(ε n)^2)))
    (hlocal : ∀ᶠ n : ℕ in atTop, ∀ i, ∀ x ∈ A n ∩ S n i,
      Testable (sampleLaw P n) (K n) {z | z ∈ A n ∩ S n i ∧ d x z < r n}
        (ENNReal.ofReal (Real.exp (-(2*(C+4)*(n*(ε n)^2)))))
        (ENNReal.ofReal (Real.exp (-(2*(C+4)*(n*(ε n)^2)))))) :
    Rejects atTop (fun n => sampleLaw P n) R A := by
  refine contracts_partition hR ht hc A W ha hw ?_ (fun n i => A n ∩ S n i)
    (N := fun n i => if π n (S n i) = 0 then ∞ else (F n i).card) ?_ ?_ ?_
  · filter_upwards [hm] with n h
    intro θ hθ
    obtain ⟨he,hkl⟩ := h θ hθ
    have hi := exists_iid_information (sq_nonneg (ε n)) n hkl
    unfold centeredLogMoment at hi ⊢
    rw [he]
    exact hi
  · filter_upwards [hu,hn] with n h hN
    refine ⟨fun θ hθ => ?_,fun i => ⟨(ha n).inter (h.2 i),?_⟩⟩
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (h.1 hθ)
      exact mem_iUnion.mpr ⟨i,hθ,hi⟩
    by_cases hz : π n (S n i) = 0
    · rw [ite_eq_left hz]; exact le_top
    rw [ite_eq_right hz]
    rcases (S n i).eq_empty_or_nonempty with he|⟨x,hx⟩
    · simp [he]
    obtain ⟨y,hy,_⟩ := (hN i).resolve_left hz x hx
    exact prob_le_one.trans (by exact_mod_cast (Finset.card_pos.mpr ⟨y,hy⟩))
  · filter_upwards [hcost] with n h
    refine (tsum_le_tsum fun i => ENNReal.rpow_le_rpow ?_ (by norm_num : (0:ℝ) ≤ 1/2)).trans h
    have hsub : π n (A n ∩ S n i) ≤ π n (S n i) := measure_mono inter_subset_right
    by_cases hz : π n (S n i) = 0
    · simp [show π n (A n ∩ S n i) = 0 from bot_unique (hsub.trans_eq hz)]
    rw [ite_eq_right hz]
    exact mul_le_mul' le_rfl hsub
  filter_upwards [hn,htri,hlocal] with n hN hT hL
  intro i
  by_cases hz : π n (S n i) = 0
  · rw [ite_eq_left hz,ENNReal.top_mul (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne']
    exact ⟨fun _ => 1,measurable_const,fun _ => le_rfl,le_top,fun _ _ => by simp⟩
  rw [ite_eq_right hz]
  exact testable_of_external_net (d := e) (e := d) (C := F n i) (r := r n)
    le_rfl (fun x hx => (hN i).resolve_left hz x hx.2) (fun y _ x hx z hz => hT i y x hx.2 z hz.2) (hL i)

end NonparametricBayes
