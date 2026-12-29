/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Sampling from weights in size-biased order
GV (2017), Section 14.2, pp. 448–453. A random sequence `y` carries weights `u (y i)`. The structural condition is that the law of `y`, weighted by the mass left after the position `m`, does not change if the entries `m` and `m+1` are exchanged. This is an adjacent-swap form of the symmetry in Lemma 14.15. The other residual factors in that lemma do not change under the exchange. Under this condition the sums over all choices of indices reduce to sums over labels in order of appearance, where a new label always takes the next position. The entries can carry marks with any dependence, and the weights only need a finite expected sum.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes.SpeciesSampling

variable {E : Type*} [MeasurableSpace E]

/-- The mass of the entries from the position `m` on. -/
def tailMass (u : E → ℝ≥0∞) (y : ℕ → E) (m : ℕ) : ℝ≥0∞ := ∑' j, u (y (j+m))

/-- The sequence with the entries `m` and `m+1` exchanged. -/
def exchange (m : ℕ) (y : ℕ → E) : ℕ → E := fun i => y (Equiv.swap m (m+1) i)

omit [MeasurableSpace E] in
theorem exchange_of_lt {m i : ℕ} (h : i < m) (y : ℕ → E) : exchange m y i = y i :=
  congrArg y (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega))

omit [MeasurableSpace E] in
theorem tailMass_eq_add_tailMass (u : E → ℝ≥0∞) (y : ℕ → E) (m : ℕ) : tailMass u y m =
    u (y m)+tailMass u y (m+1) := by
  unfold tailMass
  rw [tsum_eq_zero_add' CompleteLattice.summable,zero_add]
  exact congrArg _ (tsum_congr fun j => by rw [add_right_comm,add_assoc])

omit [MeasurableSpace E] in
theorem tailMass_le (u : E → ℝ≥0∞) (y : ℕ → E) (m : ℕ) : tailMass u y m ≤ tailMass u y 0 :=
  tsum_comp_le_tsum_of_injective (add_left_injective m) fun i => u (y i)

theorem measurable_exchange (m : ℕ) : Measurable (exchange (E := E) m) := Measurable.of_eval fun _ => measurable_pi_apply _

theorem measurable_tailMass {u : E → ℝ≥0∞} (hu : Measurable u) (m : ℕ) : Measurable fun y => tailMass u y m :=
  Measurable.tsum fun _ => hu.comp (measurable_pi_apply _)

/-- The law weighted by the mass after the position `m` is invariant under the exchange of the entries `m` and `m+1`. -/
def SwapInvariant (μ : Measure (ℕ → E)) (u : E → ℝ≥0∞) : Prop :=
  ∀ m, ∀ F : (ℕ → E) → ℝ≥0∞, Measurable F → ∫⁻ y, tailMass u y (m+1)*F (exchange m y) ∂μ = ∫⁻ y, tailMass u y (m+1)*F y ∂μ

variable {μ : Measure (ℕ → E)} {u : E → ℝ≥0∞}

theorem next_eq (hs : SwapInvariant μ u) (hu : Measurable u) (hf : ∫⁻ y, tailMass u y 0 ∂μ ≠ ∞)
    {k : ℕ} {F : (ℕ → E) → E → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) (hi : ∀ m, k ≤ m → ∀ y a, F (exchange m y) a = F y a) {C : ℝ≥0∞} (hC : C ≠ ∞) (hb : ∀ y a, F y a ≤ C) :
    ∫⁻ y, ∑' j, u (y (j+k))*F y (y (j+k)) ∂μ = ∫⁻ y, tailMass u y k*F y (y k) ∂μ := by
  have hm (i : ℕ) : Measurable fun y : ℕ → E => F y (y i) := hF.comp (measurable_id.prodMk (measurable_pi_apply i))
  have hum (i : ℕ) : Measurable fun y : ℕ → E => u (y i) := hu.comp (measurable_pi_apply i)
  have hw (i : ℕ) : Measurable fun y : ℕ → E => u (y i)*F y (y i) := (hum i).mul (hm i)
  have ht (n i : ℕ) : Measurable fun y : ℕ → E => tailMass u y n*F y (y i) := (measurable_tailMass hu n).mul (hm i)
  let A (n : ℕ) : ℝ≥0∞ := ∫⁻ y, ∑ j ∈ Finset.range n, u (y (j+k))*F y (y (j+k)) ∂μ
  let B (n : ℕ) : ℝ≥0∞ := ∫⁻ y, tailMass u y (n+k)*F y (y (n+k)) ∂μ
  have hstep (n : ℕ) : A (n+1)+B (n+1) = A n+B n := by
    have h₁ : B (n+1) = ∫⁻ y, tailMass u y (n+k+1)*F y (y (n+k)) ∂μ := by
      refine Eq.trans ?_ (hs (n+k) (fun y => F y (y (n+k))) (hm (n+k)))
      refine lintegral_congr fun y => ?_
      have h : exchange (n+k) y (n+k) = y (n+1+k) := congrArg y ((Equiv.swap_apply_left _ _).trans (add_right_comm n k 1))
      rw [hi (n+k) (Nat.le_add_left k n) y,h,add_right_comm n 1 k]
    have h₂ : A (n+1) = A n+∫⁻ y, u (y (n+k))*F y (y (n+k)) ∂μ := by
      unfold A
      rw [← lintegral_add_right _ (hw _)]
      exact lintegral_congr fun y => Finset.sum_range_succ _ _
    rw [h₁,h₂,add_assoc,← lintegral_add_right _ (ht _ _)]
    refine congrArg _ (lintegral_congr fun y => ?_)
    rw [← add_mul,← tailMass_eq_add_tailMass]
  have hconst (n : ℕ) : A n+B n = ∫⁻ y, tailMass u y k*F y (y k) ∂μ := by
    induction n with
    | zero => simp [A,B]
    | succ n ih => exact (hstep n).trans ih
  have hA : Tendsto A atTop (𝓝 (∫⁻ y, ∑' j, u (y (j+k))*F y (y (j+k)) ∂μ)) := by
    rw [lintegral_tsum fun j => (hw _).aemeasurable]
    refine (ENNReal.tendsto_nat_tsum _).congr fun n => ?_
    exact (lintegral_finsetSum _ fun j _ => hw _).symm
  have hB : Tendsto B atTop (𝓝 0) := by
    have h₁ : Tendsto (fun n => ∫⁻ y, tailMass u y (n+k) ∂μ) atTop (𝓝 0) := by
      have h : Tendsto (fun n => ∫⁻ y, tailMass u y (n+k) ∂μ) atTop (𝓝 (∫⁻ _, 0 ∂μ)) := by
        refine tendsto_lintegral_of_dominated_convergence (fun y => tailMass u y 0) (fun n => measurable_tailMass hu _)
          (fun n => .of_forall fun y => tailMass_le u y _) hf ?_
        filter_upwards [ae_lt_top (measurable_tailMass hu 0) hf] with y hy
        have h := ENNReal.tendsto_sum_nat_add (fun j => u (y j)) (by simpa [tailMass] using hy.ne)
        exact h.comp (tendsto_add_atTop_nat k)
      simpa using h
    have h₂ : Tendsto (fun n => (∫⁻ y, tailMass u y (n+k) ∂μ)*C) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const h₁ (Or.inr hC)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂ (fun _ => zero_le) fun n => ?_
    change ∫⁻ y, tailMass u y (n+k)*F y (y (n+k)) ∂μ ≤ _
    rw [← lintegral_mul_const _ (measurable_tailMass hu _)]
    exact lintegral_mono fun y => mul_le_mul_right (hb _ _) _
  have h := hA.add hB
  rw [add_zero] at h
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr fun n => (hconst n).symm)

/-- The next pick. A sum over all entries from the position `k` on, weighted by the entries, equals the value at the position `k`, weighted by the mass that is left. The function can depend on the sequence if it does not change when later entries are exchanged. -/
theorem next_pick_eq (hs : SwapInvariant μ u) (hu : Measurable u) (hf : ∫⁻ y, tailMass u y 0 ∂μ ≠ ∞)
    {k : ℕ} {F : (ℕ → E) → E → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) (hi : ∀ m, k ≤ m → ∀ y a, F (exchange m y) a = F y a) :
    ∫⁻ y, ∑' j, u (y (j+k))*F y (y (j+k)) ∂μ = ∫⁻ y, tailMass u y k*F y (y k) ∂μ := by
  have hsup (a : ℝ≥0∞) : ⨆ n : ℕ, min a n = a := by
    rw [← inf_iSup_eq,ENNReal.iSup_natCast,inf_top_eq]
  have hmono (a : ℝ≥0∞) : Monotone fun n : ℕ => min a (n : ℝ≥0∞) := fun m n h => min_le_min_left _ (Nat.cast_le.mpr h)
  have hm (i n : ℕ) : Measurable fun y : ℕ → E => min (F y (y i)) (n : ℝ≥0∞) :=
    (hF.comp (measurable_id.prodMk (measurable_pi_apply i))).min measurable_const
  have hum (i : ℕ) : Measurable fun y : ℕ → E => u (y i) := hu.comp (measurable_pi_apply i)
  have h (n : ℕ) := next_eq hs hu hf (F := fun y a => min (F y a) n) (hF.min measurable_const)
    (fun m h y a => by rw [hi m h y a]) (ENNReal.natCast_ne_top n) fun _ _ => min_le_right _ _
  have hw (i n : ℕ) : Measurable fun y : ℕ → E => u (y i)*min (F y (y i)) (n : ℝ≥0∞) := (hum i).mul (hm i n)
  have ht (n : ℕ) : Measurable fun y : ℕ → E => tailMass u y k*min (F y (y k)) (n : ℝ≥0∞) := (measurable_tailMass hu k).mul (hm k n)
  have h₁ : ∫⁻ y, ∑' j, u (y (j+k))*F y (y (j+k)) ∂μ = ⨆ n : ℕ, ∫⁻ y, ∑' j, u (y (j+k))*min (F y (y (j+k))) n ∂μ := by
    rw [← lintegral_iSup (fun n => Measurable.tsum fun j => hw (j+k) n)
      fun m n h y => tsum_le_tsum fun j => mul_le_mul_right (hmono _ h) _]
    refine lintegral_congr fun y => ?_
    have h (n : ℕ) : ∑' j, u (y (j+k))*min (F y (y (j+k))) (n : ℝ≥0∞) = ∫⁻ j, u (y (j+k))*min (F y (y (j+k))) (n : ℝ≥0∞) ∂Measure.count := (lintegral_count _).symm
    simp_rw [h]
    have h₁ : Monotone fun (n : ℕ) (j : ℕ) => u (y (j+k))*min (F y (y (j+k))) (n : ℝ≥0∞) := fun m n h j => mul_le_mul_right (hmono _ h) _
    rw [← lintegral_iSup (fun n => .of_discrete) h₁,lintegral_count]
    exact tsum_congr fun j => by rw [← ENNReal.mul_iSup,hsup]
  have h₂ : ∫⁻ y, tailMass u y k*F y (y k) ∂μ = ⨆ n : ℕ, ∫⁻ y, tailMass u y k*min (F y (y k)) n ∂μ := by
    rw [← lintegral_iSup ht fun m n h y => mul_le_mul_right (hmono _ h) _]
    exact lintegral_congr fun y => by rw [← ENNReal.mul_iSup,hsup]
  rw [h₁,h₂]
  exact iSup_congr h

/-- One more than the largest label. For labels in order of appearance, this is the number of different labels. -/
def height {n : ℕ} (c : Fin n → ℕ) : ℕ := Finset.univ.sup fun i => c i+1

theorem lt_height {n : ℕ} (c : Fin n → ℕ) (i : Fin n) : c i < height c := Finset.le_sup (f := fun i => c i+1) (Finset.mem_univ i)

/-- The probability of the labels `c` given the sequence, if the total mass is one. A label that is already present has the weight of its entry. A new label is the next position, and it has the mass that is left. All other labels have probability zero. -/
def pathWeight (u : E → ℝ≥0∞) (y : ℕ → E) : ∀ {n : ℕ}, (Fin n → ℕ) → ℝ≥0∞
  | 0, _ => 1
  | n+1, c => pathWeight u y (fun i : Fin n => c i.castSucc)*
      if c (Fin.last n) < height (fun i : Fin n => c i.castSucc) then u (y (c (Fin.last n)))
      else if c (Fin.last n) = height (fun i : Fin n => c i.castSucc) then tailMass u y (height fun i : Fin n => c i.castSucc) else 0

theorem measurable_pathWeight (hu : Measurable u) {n : ℕ} (c : Fin n → ℕ) : Measurable fun y => pathWeight u y c := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    refine (ih _).mul ?_
    split_ifs
    · exact hu.comp (measurable_pi_apply _)
    · exact measurable_tailMass hu _
    · exact measurable_const

omit [MeasurableSpace E] in
theorem tailMass_exchange_eq (u : E → ℝ≥0∞) (y : ℕ → E) {k m : ℕ} (h : k ≤ m) :
    tailMass u (exchange m y) k = tailMass u y k := by
  have h₁ (y : ℕ → E) : tailMass u y k = ∑' i : {i : ℕ // k ≤ i}, u (y i) := by
    let e : ℕ ≃ {i : ℕ // k ≤ i} := ⟨fun j => ⟨j+k,Nat.le_add_left k j⟩,fun i => i.1-k,fun j => Nat.add_sub_cancel j k,fun i => Subtype.ext (Nat.sub_add_cancel i.2)⟩
    exact e.tsum_eq fun i => u (y i)
  have h₂ (i : ℕ) : k ≤ i ↔ k ≤ Equiv.swap m (m+1) i := by
    rw [Equiv.swap_apply_def]
    split_ifs <;> omega
  rw [h₁,h₁]
  exact ((Equiv.swap m (m+1)).subtypeEquiv h₂).tsum_eq fun i => u (y i)

omit [MeasurableSpace E] in
theorem pathWeight_exchange_eq (u : E → ℝ≥0∞) (y : ℕ → E) {n : ℕ} (c : Fin n → ℕ) {m : ℕ}
    (h : height c ≤ m) :
    pathWeight u (exchange m y) c = pathWeight u y c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h₁ : height (fun i : Fin n => c i.castSucc) ≤ m := (Finset.sup_le fun i _ => lt_height c i.castSucc).trans h
    unfold pathWeight
    rw [ih _ h₁,tailMass_exchange_eq u y h₁,exchange_of_lt ((lt_height c _).trans_le h)]

/-- Sampling from the weights and sampling in order of appearance give the same law, jointly with every function of the sequence that does not depend on the order of the entries. -/
theorem sequential_picks_eq (hs : SwapInvariant μ u) (hu : Measurable u)
    (hf : ∫⁻ y, tailMass u y 0 ∂μ ≠ ∞) {n : ℕ} {F : (ℕ → E) → (Fin n → E) → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) (hi : ∀ m y x, F (exchange m y) x = F y x) :
    ∑' J : Fin n → ℕ, ∫⁻ y, (∏ i, u (y (J i)))*F y (fun i => y (J i)) ∂μ = ∑' c : Fin n → ℕ, ∫⁻ y, pathWeight u y c*F y (fun i => y (c i)) ∂μ := by
  induction n with
  | zero => exact tsum_congr fun J => by simp [pathWeight]
  | succ n ih =>
    have hum (i : ℕ) : Measurable fun y : ℕ → E => u (y i) := hu.comp (measurable_pi_apply i)
    have hsn : Measurable fun p : (Fin n → E) × E => (Fin.snoc p.1 p.2 : Fin (n+1) → E) := by
      refine Measurable.of_eval fun i => ?_
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using measurable_snd
      · have h : Measurable fun p : (Fin n → E) × E => p.1 i := (measurable_pi_apply i).comp measurable_fst
        simpa using h
    have hFm (c : Fin n → ℕ) (j : ℕ) : Measurable fun y : ℕ → E => F y (Fin.snoc (fun i => y (c i)) (y j)) := by
      have h : Measurable fun y : ℕ → E => ((fun i => y (c i) : Fin n → E),y j) := (Measurable.of_eval fun i => measurable_pi_apply _).prodMk (measurable_pi_apply _)
      exact hF.comp (measurable_id.prodMk (hsn.comp h))
    have hsnoc (y : ℕ → E) (c : Fin n → ℕ) (j : ℕ) : (fun i => y ((Fin.snoc c j : Fin (n+1) → ℕ) i)) = Fin.snoc (fun i => y (c i)) (y j) := by
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    let e : (Fin n → ℕ) × ℕ ≃ (Fin (n+1) → ℕ) := (Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ => ℕ)
    have he (p : (Fin n → ℕ) × ℕ) : e p = Fin.snoc p.1 p.2 := rfl
    let F' (y : ℕ → E) (x : Fin n → E) : ℝ≥0∞ := ∑' j, u (y j)*F y (Fin.snoc x (y j))
    have hF' : Measurable (Function.uncurry F') := by
      refine Measurable.tsum fun j => ((hum j).comp measurable_fst).mul ?_
      exact hF.comp (measurable_fst.prodMk (hsn.comp (measurable_snd.prodMk ((measurable_pi_apply j).comp measurable_fst))))
    have hi' (m : ℕ) (y : ℕ → E) (x : Fin n → E) : F' (exchange m y) x = F' y x := by
      unfold F'
      simp_rw [hi m y]
      exact (Equiv.swap m (m+1)).tsum_eq fun j => u (y j)*F y (Fin.snoc x (y j))
    have h₁ : ∑' J : Fin (n+1) → ℕ, ∫⁻ y, (∏ i, u (y (J i)))*F y (fun i => y (J i)) ∂μ = ∑' J : Fin n → ℕ, ∫⁻ y, (∏ i, u (y (J i)))*F' y (fun i => y (J i)) ∂μ := by
      rw [← e.tsum_eq,tsum_prod']
      refine tsum_congr fun J => ?_
      have hJ (j : ℕ) : Measurable fun y : ℕ → E => (∏ i, u (y (e (J,j) i)))*F y (fun i => y (e (J,j) i)) := by
        have h₁ : Measurable fun y : ℕ → E => ∏ i, u (y (e (J,j) i)) := Finset.measurable_fun_prod _ fun i _ => hum _
        have h₂ : Measurable fun y : ℕ → E => F y (fun i => y (e (J,j) i)) := by
          have h : (fun y : ℕ → E => F y (fun i => y (e (J,j) i))) = fun y => F y (Fin.snoc (fun i => y (J i)) (y j)) := funext fun y => congrArg (F y) (hsnoc y J j)
          rw [h]
          exact hFm J j
        exact h₁.mul h₂
      rw [← lintegral_tsum fun j => (hJ j).aemeasurable]
      refine lintegral_congr fun y => ?_
      unfold F'
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun j => ?_
      rw [he,hsnoc,Fin.prod_univ_castSucc]
      simp [mul_assoc]
    rw [h₁,ih hF' hi',← e.tsum_eq,tsum_prod']
    refine tsum_congr fun c => ?_
    let k := height c
    let W (j : ℕ) (y : ℕ → E) : ℝ≥0∞ := pathWeight u y c*(if j < k then u (y j) else if j = k then tailMass u y k else 0)*F y (Fin.snoc (fun i => y (c i)) (y j))
    have hW (j : ℕ) : ∫⁻ y, pathWeight u y (e (c,j))*F y (fun i => y (e (c,j) i)) ∂μ = ∫⁻ y, W j y ∂μ := by
      refine lintegral_congr fun y => ?_
      simp only [he]
      rw [hsnoc]
      simp [W,k,pathWeight]
    simp_rw [hW]
    have hpm := measurable_pathWeight hu c
    have hWm (j : ℕ) : Measurable (W j) := by
      refine (hpm.mul ?_).mul (hFm c j)
      split_ifs
      · exact hum j
      · exact measurable_tailMass hu _
      · exact measurable_const
    have hsplit (f : ℕ → ℝ≥0∞) : ∑' j, f j = ∑ j ∈ Finset.range k, f j+∑' j, f (j+k) := (Summable.sum_add_tsum_nat_add' (f := f) (k := k) CompleteLattice.summable).symm
    have h₂ : ∑' j, ∫⁻ y, W j y ∂μ = ∑ j ∈ Finset.range k, ∫⁻ y, W j y ∂μ+∫⁻ y, W k y ∂μ := by
      rw [hsplit]
      refine congrArg _ ((tsum_eq_single 0 fun j hj => ?_).trans (by rw [zero_add]))
      refine (lintegral_congr fun y => ?_).trans lintegral_zero
      have h₃ : ¬j+k < k := by omega
      have h₄ : ¬j+k = k := by omega
      simp only [W]
      rw [ite_eq_right h₃,ite_eq_right h₄,mul_zero,zero_mul]
    rw [h₂]
    let G (y : ℕ → E) (a : E) : ℝ≥0∞ := pathWeight u y c*F y (Fin.snoc (fun i => y (c i)) a)
    have hG : Measurable (Function.uncurry G) := by
      have h₁ : Measurable fun p : (ℕ → E) × E => ((fun i => p.1 (c i) : Fin n → E),p.2) :=
        (Measurable.of_eval fun i => (measurable_pi_apply (c i)).comp measurable_fst).prodMk measurable_snd
      have h₂ : Measurable fun p : (ℕ → E) × E => (Fin.snoc (fun i => p.1 (c i)) p.2 : Fin (n+1) → E) := hsn.comp h₁
      have h₃ : Measurable fun p : (ℕ → E) × E => F p.1 (Fin.snoc (fun i => p.1 (c i)) p.2) := hF.comp (measurable_fst.prodMk h₂)
      have h₄ : Measurable fun p : (ℕ → E) × E => pathWeight u p.1 c := hpm.comp measurable_fst
      exact h₄.mul h₃
    have hGi (m : ℕ) (hm : k ≤ m) (y : ℕ → E) (a : E) : G (exchange m y) a = G y a := by
      unfold G
      rw [pathWeight_exchange_eq u y c hm,hi m y]
      refine congrArg _ (congrArg _ (congrArg (fun x : Fin n → E => (Fin.snoc x a : Fin (n+1) → E)) (funext fun i => ?_)))
      exact exchange_of_lt ((lt_height c i).trans_le hm) y
    have h₃ := next_pick_eq hs hu hf hG hGi
    have h₄ : ∫⁻ y, W k y ∂μ = ∫⁻ y, tailMass u y k*G y (y k) ∂μ := by
      refine lintegral_congr fun y => ?_
      simp only [W,G,lt_irrefl,ite_false,ite_true]
      ring
    have h₅ (j : ℕ) (hj : j ∈ Finset.range k) : ∫⁻ y, W j y ∂μ = ∫⁻ y, u (y j)*G y (y j) ∂μ := by
      refine lintegral_congr fun y => ?_
      simp only [W,G,Finset.mem_range.mp hj,ite_true]
      ring
    have hGm (j : ℕ) : Measurable fun y : ℕ → E => u (y j)*G y (y j) := (hum j).mul (hG.comp (measurable_id.prodMk (measurable_pi_apply j)))
    rw [h₄,← h₃,Finset.sum_congr rfl h₅,← lintegral_finsetSum _ fun j _ => hGm j,← lintegral_add_left (Finset.measurable_fun_sum _ fun j _ => hGm j)]
    refine lintegral_congr fun y => ?_
    rw [← hsplit fun j => u (y j)*G y (y j)]
    unfold F' G
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun j => by ring

end NonparametricBayes.SpeciesSampling
