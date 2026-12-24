/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.BlockMeans
public import NonparametricBayes.Mixture.ShiftKernel

/-! # The evidence of the partition into the true groups
Ascolani, Lijoi, Rebaudo, and Zanella, arXiv:2205.12924v1, the proof of Theorem 1. If no observation is close to the right end of the support of its group, then the partition into the true groups has a large weight. If every group has an observation close to the left end of its support, then every partition with fewer blocks has the weight zero.
-/
@[expose] public section
noncomputable section
open MeasureTheory Finset
open scoped ENNReal Nat Classical
namespace NonparametricBayes.GroupEvidence
open BlockSums PartitionSums GroupBounds BlockMeans ShiftKernel

theorem exp_le_one_sub {y : ℝ} (h₀ : 0 ≤ y) (h₁ : y ≤ 1/2) : Real.exp (-(2*y)) ≤ 1-y := by
  have h₂ := Real.add_one_le_exp (2*y)
  have h₃ : Real.exp (-(2*y))*Real.exp (2*y) = 1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  have h₄ := Real.exp_pos (-(2*y))
  nlinarith [mul_le_mul_of_nonneg_left h₂ h₄.le]

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {g : ℝ → ℝ} {a b m M H : ℝ} {τ : κ → ℝ} {J : ι → κ} {x : ι → ℝ} {Q : Measure ℝ}

/-- Every short interval with the right end τ has a mass of at least L times its length. A density of at least L near τ, which is the condition T4 in the supplement of the paper, implies this. The condition of the paper that τ is in the interior of the support does not imply it, and the consistency result is false without such a condition (by a counterexample on paper, not in Lean). -/
def Thick (Q : Measure ℝ) (L r τ : ℝ) : Prop := ∀ u, 0 < u → u ≤ r → ENNReal.ofReal (L*u) ≤ Q (Set.Ioo (τ-u) τ)

/-- The likelihood ratios of the observations. -/
def ratios (g : ℝ → ℝ) (τ : κ → ℝ) (J : ι → κ) (x : ι → ℝ) (i : ι) (θ : ℝ) : ℝ≥0∞ := shiftRatio g (τ (J i)) (x i) θ

omit [Fintype ι] [Fintype κ] in
/-- The weight of a block inside one group. -/
theorem weight_ge (h : Kernel g a b m M H) {L r u : ℝ} {j : κ} (hQ : Thick Q L r (τ j)) (hL : 0 ≤ L) (hu : 0 < u) (hr : u ≤ r) (hH : H*u ≤ m/2) {B : Finset ι} (hB : B.Nonempty) (hJ : ∀ i ∈ B, J i = j)
    (hx : ∀ i ∈ B, x i ∈ Set.Icc (τ j+a) (τ j+b-u)) : ENNReal.ofReal ((#B-1)!*(L*u*Real.exp (-(2*(H*u/m)))^#B)) ≤ weight (ratios g τ J x) Q B := by
  have hm := h.pos
  have hy : 0 ≤ H*u/m := div_nonneg (mul_nonneg h.lipschitz_nonneg hu.le) hm.le
  have hy₁ : H*u/m ≤ 1/2 := by
    rw [div_le_iff₀ hm]
    linarith
  set E := Real.exp (-(2*(H*u/m)))
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have k : ∀ θ ∈ Set.Ioo (τ j-u) (τ j), ENNReal.ofReal E^#B ≤ ∏ i ∈ B, ratios g τ J x i θ := by
    intro θ hθ
    rw [← prod_const]
    refine Finset.prod_le_prod fun i hi => ?_
    obtain ⟨h₁,h₂⟩ := hx i hi
    have p₁ : x i-τ j ∈ Set.Icc a b := ⟨by linarith,by linarith⟩
    have p₂ : x i-θ ∈ Set.Icc a b := ⟨by linarith [hθ.2],by linarith [hθ.1]⟩
    have p₃ := h.lower _ p₁
    have p₄ : 0 < g (x i-τ j) := hm.trans_le p₃
    have p₅ := (abs_le.mp (h.lipschitz _ p₂ _ p₁)).1
    have p₆ : |x i-θ-(x i-τ j)| ≤ u := abs_le.mpr ⟨by linarith [hθ.2],by linarith [hθ.1]⟩
    have p₇ : H*u ≤ H*u/m*g (x i-τ j) := by
      calc H*u = H*u/m*m := (div_mul_cancel₀ _ hm.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left p₃ hy
    have p₈ : E*g (x i-τ j) ≤ g (x i-θ) := by
      have q₁ := mul_le_mul_of_nonneg_right (exp_le_one_sub hy hy₁) p₄.le
      have q₂ := mul_le_mul_of_nonneg_left p₆ h.lipschitz_nonneg
      calc E*g (x i-τ j) ≤ (1-H*u/m)*g (x i-τ j) := q₁
        _ ≤ _ := by linarith
    rw [ratios,hJ i hi,shiftRatio,ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr p₄).ne') (Or.inl ENNReal.ofReal_ne_top),← ENNReal.ofReal_mul hE]
    exact ENNReal.ofReal_le_ofReal p₈
  rw [weight,ite_eq_right hB.ne_empty,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  refine mul_le_mul' le_rfl ?_
  calc ENNReal.ofReal (L*u*E^#B) = ENNReal.ofReal E^#B*ENNReal.ofReal (L*u) := by rw [ENNReal.ofReal_mul (mul_nonneg hL hu.le),ENNReal.ofReal_pow hE,mul_comm]
    _ ≤ ENNReal.ofReal E^#B*Q (Set.Ioo (τ j-u) (τ j)) := mul_le_mul' le_rfl (hQ u hu hr)
    _ = ∫⁻ _ in Set.Ioo (τ j-u) (τ j), ENNReal.ofReal E^#B ∂Q := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ θ in Set.Ioo (τ j-u) (τ j), ∏ i ∈ B, ratios g τ J x i θ ∂Q := lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall k))
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- The partition into the true groups is one of the ordered partitions. -/
theorem groups_le (w : Finset ι → ℝ≥0∞) (J : ι → κ) : ∏ j, w (univ.filter fun i => J i = j) ≤ blocks w (Fintype.card κ) univ := by
  let e := Fintype.equivFin κ
  rw [blocks_labelings]
  refine le_trans (le_of_eq ?_) (single_le_sum (f := fun f : ι → Fin (Fintype.card κ) => ∏ k, w (univ.filter fun i => f i = k)) (fun _ _ => zero_le) (mem_univ fun i => e (J i)))
  rw [← e.prod_comp]
  refine prod_congr rfl fun j _ => ?_
  congr 2
  funext i
  exact propext e.injective.eq_iff.symm

/-- The lower bound for the evidence of the true number of groups. Every group has at least cn observations, where n is the sample size. -/
theorem blocks_ge (h : Kernel g a b m M H) {L r u c : ℝ} (hQ : ∀ j, Thick Q L r (τ j)) (hL : 0 ≤ L) (hu : 0 < u) (hr : u ≤ r) (hH : H*u ≤ m/2) (hc : 0 ≤ c) (hJ : ∀ j, 0 < count J univ j) (hn : ∀ j, c*Fintype.card ι ≤ count J univ j)
    (hx : ∀ i, x i ∈ Set.Icc (τ (J i)+a) (τ (J i)+b-u)) :
    ENNReal.ofReal ((L*(c*(Fintype.card ι*u))*Real.exp (-(2*(H*u/m)*Fintype.card ι)))^Fintype.card κ*reference J univ) ≤ blocks (weight (ratios g τ J x) Q) (Fintype.card κ) univ := by
  have hy : 0 ≤ H*u/m := div_nonneg (mul_nonneg h.lipschitz_nonneg hu.le) h.pos.le
  refine le_trans ?_ (groups_le _ J)
  rw [reference,← card_univ (α := κ),← prod_const,← prod_mul_distrib,ENNReal.ofReal_prod_of_nonneg fun j _ => mul_nonneg (by positivity) (scale_pos _).le]
  refine Finset.prod_le_prod fun j _ => ?_
  have hB : (univ.filter fun i => J i = j).Nonempty := card_pos.mp (hJ j)
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (weight_ge h (hQ j) hL hu hr hH hB (fun i hi => (mem_filter.mp hi).2) fun i hi => (mem_filter.mp hi).2 ▸ hx i)
  change _ ≤ ((count J univ j-1)! : ℝ)*(L*u*Real.exp (-(2*(H*u/m)))^count J univ j)
  set N := count J univ j
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (hJ j)
  have hN' : (N : ℝ) ≤ Fintype.card ι := by
    have := count_le (J := J) univ j
    rw [card_univ] at this
    exact_mod_cast this
  have e₁ : scale N*N = ((N-1)! : ℝ) := by
    rw [scale,ite_eq_right (hJ j).ne',← Nat.mul_factorial_pred (n := N) (hJ j).ne']
    push_cast
    field_simp
  have e₂ : Real.exp (-(2*(H*u/m)*Fintype.card ι)) ≤ Real.exp (-(2*(H*u/m)))^N := by
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left hN' (mul_nonneg zero_le_two hy)
    linarith
  have hs := (scale_pos N).le
  calc L*(c*(Fintype.card ι*u))*Real.exp (-(2*(H*u/m)*Fintype.card ι))*scale N = scale N*(c*Fintype.card ι)*(L*u*Real.exp (-(2*(H*u/m)*Fintype.card ι))) := by ring
    _ ≤ scale N*N*(L*u*Real.exp (-(2*(H*u/m)))^N) := mul_le_mul (mul_le_mul_of_nonneg_left (hn j) hs) (mul_le_mul_of_nonneg_left e₂ (by positivity)) (by positivity) (by positivity)
    _ = _ := by rw [e₁]

/-- If there are observations in all groups that cannot share a block, then the partitions with fewer blocks have the weight zero. -/
theorem blocks_zero {f : ι → ℝ → ℝ≥0∞} (y : κ → ι) (hy : ∀ j k, j ≠ k → ∀ θ, f (y j) θ = 0 ∨ f (y k) θ = 0) {s : ℕ} (hs : s < Fintype.card κ) : blocks (weight f Q) s univ = 0 := by
  rw [blocks_labelings]
  refine sum_eq_zero fun v _ => ?_
  obtain ⟨j,k,hjk,e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun j => v (y j)) (by rwa [Fintype.card_fin])
  refine prod_eq_zero (mem_univ (v (y j))) ?_
  rw [weight_eq]
  have : ∫⁻ θ, ∏ i ∈ univ.filter (fun i => v i = v (y j)), f i θ ∂Q = ∫⁻ _, 0 ∂Q := by
    refine lintegral_congr fun θ => ?_
    rcases hy j k hjk θ with h | h
    · exact prod_eq_zero (mem_filter.mpr ⟨mem_univ _,rfl⟩) h
    · exact prod_eq_zero (mem_filter.mpr ⟨mem_univ _,e.symm⟩) h
  rw [this,lintegral_zero,mul_zero]

omit [Fintype ι] [Fintype κ] in
/-- Observations close to the left ends of the supports of their groups cannot share a block. -/
theorem left_points (h : Kernel g a b m M H) {η : ℝ} (hs : Separated a b η τ) {y : κ → ι} (hx : ∀ j, x (y j) ∈ Set.Ico (τ j+a) (τ j+a+η/2)) (hη : 0 < η) (j k : κ) (hjk : j ≠ k) (θ : ℝ) : ENNReal.ofReal (g (x (y j)-θ)) = 0 ∨ ENNReal.ofReal (g (x (y k)-θ)) = 0 := by
  by_contra h'
  push Not at h'
  have k₁ (z : ℝ) (hz : ENNReal.ofReal (g z) ≠ 0) : z ∈ Set.Icc a b := by
    by_contra h₀
    exact hz (by rw [h.zero z h₀,ENNReal.ofReal_zero])
  obtain ⟨h₁,h₂⟩ := k₁ _ h'.1
  obtain ⟨h₃,h₄⟩ := k₁ _ h'.2
  have h₅ := hx j
  have h₆ := hx k
  have h₇ : |τ j-τ k| < b-a+η := by
    refine abs_lt.mpr ⟨?_,?_⟩ <;> linarith [h₅.1,h₅.2,h₆.1,h₆.2]
  exact h₇.not_ge (hs j k hjk)

omit [Fintype κ] in
/-- The likelihoods are multiples of the likelihood ratios. -/
theorem blocks_ratios [IsProbabilityMeasure Q] (h : Kernel g a b m M H) (hx : ∀ i, x i ∈ support a b (τ (J i))) (s : ℕ) :
    blocks (weight (fun i θ => ENNReal.ofReal (g (x i-θ))) Q) s univ = (∏ i, ENNReal.ofReal (g (x i-τ (J i))))*blocks (weight (ratios g τ J x) Q) s univ := by
  rw [← blocks_mul]
  have hp (i : ι) : 0 < g (x i-τ (J i)) := h.pos.trans_le (h.lower _ ⟨by linarith [(hx i).1],by linarith [(hx i).2]⟩)
  have e : (fun i θ => ENNReal.ofReal (g (x i-θ))) = fun i θ => ENNReal.ofReal (g (x i-τ (J i)))*ratios g τ J x i θ := by
    funext i θ
    exact (ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr (hp i)).ne' ENNReal.ofReal_ne_top).symm
  have hr (i : ι) : Measurable (ratios g τ J x i) := (h.measurable_ratio (τ (J i))).of_uncurry_left
  congr 1
  funext B
  rw [e,weight_mul _ hr]

end NonparametricBayes.GroupEvidence
end
