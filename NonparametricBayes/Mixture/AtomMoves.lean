/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.StickRefresh

/-! # Constraints on the locations of a few atoms
Used for Ascolani (2026), arXiv:2606.29109v1, Proposition 1 of the supplement. Disjoint balls are given, and in each ball one atom has a weight of at least `c`. If the first moment of the first `N` atoms on a ball, centered at the center of the ball, is at most `e`, then the location of that atom is in a ball of radius `e/c`, given all other atoms. A move of an atom inside its ball does not change the masses of the balls or the constraints for the other balls. So the constraints multiply the prior probability by the product of the probabilities of the small balls, each divided by the probability of the large ball.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes.AtomMoves
open StickMixture StickRefresh

section Mass
variable {E : Type*} [MeasurableSpace E]

/-- A move of one atom that does not cross the boundary of a set does not change the mass of the set. -/
theorem mixing_move_eq {s : Set E} (hs : MeasurableSet s) (i : ℕ) (z : ℕ → ℝ × E) {y : E}
    (h : (z i).2 ∈ s ↔ y ∈ s) : (mixing (move i (z,y)) : Measure E) s =
      (mixing z : Measure E) s := by
  have h₁ (j : ℕ) : (move i (z,y) j).2 ∈ s ↔ (z j).2 ∈ s := by
    by_cases hj : j = i
    · subst hj; rw [move_self]; exact h.symm
    · rw [snd_move_eq_snd_fst hj]
  have h₂ : (Prod.fst ∘ move i (z,y) : ℕ → ℝ) = Prod.fst ∘ z := funext fun j => move_fst i j (z,y)
  have h₄ (j : ℕ) : s.indicator (1 : E → ℝ≥0∞) (move i (z,y) j).2 = s.indicator 1 (z j).2 := by
    by_cases hj : (z j).2 ∈ s
    · rw [indicator_of_mem hj,indicator_of_mem ((h₁ j).mpr hj)]; rfl
    · rw [indicator_of_notMem hj,indicator_of_notMem (mt (h₁ j).mp hj)]
  unfold mixing streamDraw
  rw [h₂]
  by_cases h₃ : ∑' j, stickMass (Prod.fst ∘ z) j = 1
  · rw [seriesDraw_coe _ _ h₃,seriesDraw_coe _ _ h₃,atomicSeries_apply _ _ hs,atomicSeries_apply _ _ hs]
    exact tsum_congr fun j => congrArg _ (h₄ j)
  · have h₅ (x : ℕ → E) : (seriesDraw x (stickMass (Prod.fst ∘ z)) 0 : Measure E) = Measure.dirac (x 0) := by simp [seriesDraw,h₃]
    rw [h₅,h₅,Measure.dirac_apply' _ hs,Measure.dirac_apply' _ hs]
    exact h₄ 0

omit [MeasurableSpace E] in
theorem move_move_eq (i : ℕ) (z : ℕ → ℝ × E) (x y : E) : move i (move i (z,x),y) =
    move i (z,y) := by simp [move]

omit [MeasurableSpace E] in
theorem move_eq (i : ℕ) (z : ℕ → ℝ × E) : move i (z,(z i).2) = z := by simp [move]

variable {m : ℝ≥0} {G : Measure E} [IsProbabilityMeasure G]

/-- The cost of a constraint on one location. -/
theorem move_le (hm : 0 < m) (i : ℕ) {F A : Set (ℕ → ℝ × E)} (hF : MeasurableSet F) (hA : MeasurableSet A) {B : Set E} {β : ℝ≥0∞} (hB : G B ≠ 0)
    (h : ∀ z ∈ F, G {y | move i (z,y) ∈ F} ≤ β ∧ ∀ y ∈ B, move i (z,y) ∈ A) : sticks m G F ≤ β/G B*sticks m G A := by
  refine fiber_le (measurable_move i) (map_move_eq_sticks hm G i) hF hA hB (measure_ne_top _ _)
      le_rfl fun z x hx => ?_
  have h₁ := h _ hx
  simp only [move_move_eq] at h₁
  exact h₁

/-- Two different atoms have different locations. -/
theorem ae_snd_ne_snd [MeasurableEq E] [NullSingletonClass G] (hm : 0 < m) : ∀ᵐ z ∂sticks m G,
    ∀ i j, i ≠ j → (z i).2 ≠ (z j).2 := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  by_cases hij : i = j
  · exact ae_of_all _ fun z h => (h hij).elim
  have hF : MeasurableSet {z : ℕ → ℝ × E | (z i).2 = (z j).2} := measurableSet_eq_fun (measurable_pi_apply i).snd (measurable_pi_apply j).snd
  have h₁ := move_le (G := G) hm i hF MeasurableSet.univ (B := univ) (β := 0) (by rw [measure_univ]; exact one_ne_zero) fun z _ => ⟨?_,fun _ _ => mem_univ _⟩
  · rw [ENNReal.zero_div,zero_mul] at h₁
    refine (ae_iff.mpr ?_ : ∀ᵐ z ∂sticks m G, (z i).2 ≠ (z j).2).mono fun z hz _ => hz
    simp only [ne_eq,not_not]
    exact le_antisymm h₁ zero_le
  · have h₂ : {y | move i (z,y) ∈ {z : ℕ → ℝ × E | (z i).2 = (z j).2}} = {(z j).2} := by
      ext y
      change (move i (z,y) i).2 = (move i (z,y) j).2 ↔ y = (z j).2
      rw [move_self,snd_move_eq_snd_fst (Ne.symm hij)]
    rw [h₂,measure_singleton]
end Mass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
variable {m : ℝ≥0} {G : Measure E} [IsProbabilityMeasure G]

/-- The first moment of the first `N` atoms on a ball. -/
def part (a : E) (δ : ℝ) (N : ℕ) (z : ℕ → ℝ × E) : E := ∑ i ∈ Finset.range N, (Metric.ball a δ).indicator (fun θ => weight z i • (θ-a)) (z i).2

theorem measurable_part (a : E) (δ : ℝ) (N : ℕ) : Measurable (part a δ N) := by
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  have h₁ : Measurable fun z : ℕ → ℝ × E => weight z i • ((z i).2-a) := (measurable_weight i).smul ((measurable_pi_apply i).snd.sub_const a)
  have h₂ : MeasurableSet {z : ℕ → ℝ × E | (z i).2 ∈ Metric.ball a δ} := (measurable_pi_apply i).snd Metric.isOpen_ball.measurableSet
  exact h₁.indicator h₂

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- A move of an atom outside the ball does not change the first moment. -/
theorem part_outside_eq {a : E} {δ : ℝ} (N : ℕ) {i : ℕ} {z : ℕ → ℝ × E} {y : E}
    (h : (z i).2 ∉ Metric.ball a δ) (hy : y ∉ Metric.ball a δ) : part a δ N (move i (z,y)) =
      part a δ N z := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [weight_move_eq]
  by_cases hj : j = i
  · subst hj; rw [move_self,indicator_of_notMem h,indicator_of_notMem hy]
  · rw [snd_move_eq_snd_fst hj]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- A move of an atom inside the ball. -/
theorem part_inside_eq {a : E} {δ : ℝ} {N i : ℕ} (hi : i < N) {z : ℕ → ℝ × E} {y : E}
    (h : (z i).2 ∈ Metric.ball a δ) (hy : y ∈ Metric.ball a δ) : part a δ N (move i (z,y)) =
      part a δ N z+weight z i • (y-(z i).2) := by
  unfold part
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hi),
      ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hi),move_self,indicator_of_mem
        h,indicator_of_mem hy,weight_move_eq]
  have h₁ : ∑ j ∈ (Finset.range N).erase i, (Metric.ball a δ).indicator (fun θ => weight (move i (z,y)) j • (θ-a)) (move i (z,y) j).2 = ∑ j ∈ (Finset.range N).erase i, (Metric.ball a δ).indicator (fun θ => weight z j • (θ-a)) (z j).2 :=
    Finset.sum_congr rfl fun j hj
      => by rw [weight_move_eq,snd_move_eq_snd_fst (Finset.ne_of_mem_erase hj)]
  rw [h₁]
  change weight z i • (y-a)+_ = weight z i • ((z i).2-a)+_+_
  rw [smul_sub,smul_sub,smul_sub]
  abel

/-- The atom `i` is in the ball with a weight of at least `c`, and the first moment on the ball is at most `e`. -/
def pin (a : E) (δ : ℝ) (N : ℕ) (c e : ℝ) (i : ℕ) : Set (ℕ → ℝ × E) := {z | (z i).2 ∈ Metric.ball a δ ∧ c ≤ weight z i ∧ ‖part a δ N z‖ ≤ e}

theorem measurableSet_pin (a : E) (δ : ℝ) (N : ℕ) (c e : ℝ) (i : ℕ) : MeasurableSet (pin a δ N c e i) := by
  have h₁ : MeasurableSet {z : ℕ → ℝ × E | (z i).2 ∈ Metric.ball a δ} := (measurable_pi_apply i).snd Metric.isOpen_ball.measurableSet
  have h₂ : MeasurableSet {z : ℕ → ℝ × E | c ≤ weight z i} := measurableSet_le measurable_const (measurable_weight i)
  have h₃ : MeasurableSet {z : ℕ → ℝ × E | ‖part a δ N z‖ ≤ e} := measurableSet_le (measurable_part a δ N).norm measurable_const
  exact h₁.inter (h₂.inter h₃)

/-- The cost of the constraint on one ball. -/
theorem pin_le (hm : 0 < m) {a : E} {δ : ℝ} (hG : G (Metric.ball a δ) ≠ 0) {N i : ℕ} (hi : i < N) {c e : ℝ} (hc : 0 < c) {β : ℝ≥0∞} (hβ : ∀ u, G (Metric.closedBall u (e/c)) ≤ β) {H : Set (ℕ → ℝ × E)} (hH : MeasurableSet H)
    (h : ∀ z ∈ H, (z i).2 ∈ Metric.ball a δ → ∀ y ∈ Metric.ball a δ, move i (z,y) ∈ H) : sticks m G (H ∩ pin a δ N c e i) ≤ β/G (Metric.ball a δ)*sticks m G H := by
  refine move_le hm i (hH.inter (measurableSet_pin a δ N c e i)) hH hG fun z hz => ⟨?_,h z hz.1 hz.2.1⟩
  have hw : 0 < weight z i := hc.trans_le hz.2.2.1
  refine (measure_mono fun y hy => ?_).trans (hβ ((z i).2-(weight z i)⁻¹ • part a δ N z))
  obtain ⟨h₁,_,h₃⟩ := (hy : _ ∧ _).2
  rw [move_self] at h₁
  rw [part_inside_eq hi hz.2.1 h₁] at h₃
  rw [mem_closedBall_iff_norm]
  have h₄ : y-((z i).2-(weight z i)⁻¹ • part a δ N z) = (weight z i)⁻¹ • (part a δ N z+weight z i • (y-(z i).2)) := by
    rw [smul_add,smul_smul,inv_mul_cancel₀ hw.ne',one_smul]
    abel
  rw [h₄,norm_smul,norm_inv,Real.norm_of_nonneg hw.le,inv_mul_eq_div]
  exact div_le_div₀ ((norm_nonneg _).trans h₃) h₃ hc hz.2.2.1

/-- **The cost of the constraints on several disjoint balls.** -/
theorem pins_le (hm : 0 < m) {J : Type*} [DecidableEq J] {a : J → E} {δ : ℝ} (hd : ∀ j k, j ≠ k → Disjoint (Metric.ball (a j) δ) (Metric.ball (a k) δ)) {q : ℝ≥0∞} (hq : q ≠ 0) (hG : ∀ k, q ≤ G (Metric.ball (a k) δ)) {N : ℕ} {ι : J → ℕ} (hι : ∀ k, ι k < N)
    {c e : ℝ} (hc : 0 < c) {β : ℝ≥0∞} (hβ : ∀ u, G (Metric.closedBall u (e/c)) ≤ β) {H : Set (ℕ → ℝ × E)} (hH : MeasurableSet H)
    (h : ∀ k, ∀ z ∈ H, (z (ι k)).2 ∈ Metric.ball (a k) δ → ∀ y ∈ Metric.ball (a k) δ, move (ι k) (z,y) ∈ H) (s : Finset J) :
    sticks m G {z | z ∈ H ∧ ∀ k ∈ s, z ∈ pin (a k) δ N c e (ι k)} ≤ (β/q)^s.card*sticks m G H := by
  have hms (s : Finset J) : MeasurableSet {z | z ∈ H ∧ ∀ k ∈ s, z ∈ pin (a k) δ N c e (ι k)} := by
    have h₁ : {z | z ∈ H ∧ ∀ k ∈ s, z ∈ pin (a k) δ N c e (ι k)} = H ∩ ⋂ k ∈ s, pin (a k) δ N c e (ι k) := by
      ext z
      simp only [mem_ofPred_eq,mem_inter_iff,mem_iInter]
    rw [h₁]
    exact hH.inter (Finset.measurableSet_biInter s fun k _ => measurableSet_pin _ _ _ _ _ _)
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have h₁ : {z | z ∈ H ∧ ∀ j ∈ insert k s, z ∈ pin (a j) δ N c e (ι j)} = {z | z ∈ H ∧ ∀ j ∈ s, z ∈ pin (a j) δ N c e (ι j)} ∩ pin (a k) δ N c e (ι k) := by
      ext z
      simp only [mem_ofPred_eq,mem_inter_iff,Finset.forall_mem_insert]
      tauto
    have h₂ := pin_le hm (ne_of_gt ((pos_iff_ne_zero.mpr hq).trans_le (hG k))) (hι k) hc hβ (hms s) ?_
    · rw [h₁,Finset.card_insert_of_notMem hk,pow_succ',mul_assoc]
      exact h₂.trans (mul_le_mul' (ENNReal.div_le_div_left (hG k) _) ih)
    · intro z hz hzk y hy
      refine ⟨h k z hz.1 hzk y hy,fun j hj => ?_⟩
      have hjk : j ≠ k := fun h => hk (h ▸ hj)
      obtain ⟨h₃,h₄,h₅⟩ := hz.2 j hj
      have h₆ (x : E) (hx : x ∈ Metric.ball (a k) δ) : x ∉ Metric.ball (a j) δ := fun h => Set.disjoint_left.mp (hd j k hjk) h hx
      have h₇ : ι j ≠ ι k := fun h => h₆ _ hzk (h ▸ h₃)
      exact ⟨by rw [snd_move_eq_snd_fst h₇]; exact h₃,by rw [weight_move_eq]; exact h₄,
                                                           by rw [part_outside_eq N (h₆ _ hzk)
                                                             (h₆ _ hy)]; exact h₅⟩

end NonparametricBayes.AtomMoves
end
