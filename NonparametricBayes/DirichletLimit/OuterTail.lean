/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.DirichletLimit.OuterPairs
import EmpiricalProcess.Maximal.OuterOttaviani
import EmpiricalProcess.Donsker.GlivenkoCantelliEnvelope

/-! # Uniform tails of the empirical process without an envelope
Van der Vaart and Wellner (2023), Lemmas 2.3.9 and 2.3.11, for suprema that are not assumed measurable. Used for Franssen and van der Vaart (2022), Theorem 1. If the supremum of the scaled sums is bounded in outer probability, uniformly in the sample size, then its outer tail has order two, uniformly in the sample size. The proof splits a large sample into blocks and uses the inequality of Ottaviani for outer probabilities. The outer mean of the oscillation of a Donsker class is therefore small without a square integrable envelope.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Real Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonparametricBayes.OuterTest

variable {X T : Type*} [MeasurableSpace X]

/-- The supremum of the sums. -/
def sumNorm (H : T → X → ℝ) (n : ℕ) (z : Fin n → X) : ℝ≥0∞ := supNorm fun t => ∑ i, H t (z i)

omit [MeasurableSpace X] in
theorem sumNorm_eq (H : T → X → ℝ) {n : ℕ} (hn : 0 < n) (z : Fin n → X) : sumNorm H n z = ENNReal.ofReal √(n : ℝ)*rowNorm H n z := by
  have h₀ : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  unfold sumNorm rowNorm supNorm
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun t => ?_
  rw [Real.eNorm_eq_ofReal_abs,Real.eNorm_eq_ofReal_abs,← ENNReal.ofReal_mul h₀.le,abs_mul,abs_of_pos (inv_pos.mpr h₀),mul_inv_cancel_left₀ h₀.ne']

omit [MeasurableSpace X] in
theorem lt_rowNorm_iff_ofReal_sqrt_mul_lt_sumNorm (H : T → X → ℝ) {n : ℕ} (hn : 0 < n)
    (z : Fin n → X) (c : ℝ≥0∞) : c < rowNorm H n z ↔ ENNReal.ofReal √(n : ℝ)*c < sumNorm H n z := by
  have h₀ : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  rw [sumNorm_eq H hn]
  exact (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.mpr h₀).ne' ENNReal.ofReal_ne_top).symm

/-- The sums over the blocks of a sample with K blocks of m observations. -/
def blockSum (H : T → X → ℝ) (K m : ℕ) (i : ℕ) (y : Fin K → Fin m → X) (t : T) : ℝ := if h : 1 ≤ i ∧ i ≤ K then ∑ j, H t (y ⟨i-1,by omega⟩ j) else 0

omit [MeasurableSpace X] in
theorem dependsOn_blockSum (H : T → X → ℝ) (K m i : ℕ) :
    DependsOn (blockSum H K m i) {c : Fin K | (c : ℕ)+1 = i} := by
  intro x y h
  funext t
  unfold blockSum
  split_ifs with h₁
  · refine Finset.sum_congr rfl fun j _ => ?_
    have h₂ : x ⟨i-1,by omega⟩ = y ⟨i-1,by omega⟩ := h _ (show i-1+1 = i by omega)
    rw [h₂]
  · rfl

variable (P : Measure X) [IsProbabilityMeasure P]

/-- The law of the blocks. -/
abbrev blockLaw (P : Measure X) (K m : ℕ) : Measure (Fin K → Fin m → X) := Measure.infinitePi fun _ : Fin K => Measure.pi fun _ : Fin m => P

/-- The observations in some consecutive blocks. -/
def chunk {K m k l : ℕ} (h : k+l ≤ K) (y : Fin K → Fin m → X) (r : Fin (l*m)) : X := y ⟨k+(finProdFinEquiv.symm r).1,by omega⟩ (finProdFinEquiv.symm r).2

theorem measurePreserving_chunk {K m k l : ℕ} (h : k+l ≤ K) :
    MeasurePreserving (chunk (X := X) (m := m) h) (blockLaw P K m)
      (Measure.pi fun _ : Fin (l*m) => P) := by
  have hm : Measurable (chunk (X := X) (m := m) h) := Measurable.of_eval fun r => (measurable_pi_apply _).comp (measurable_pi_apply _)
  refine ⟨hm,?_⟩
  have h₁ : blockLaw P K m = (Measure.infinitePi fun _ : Fin K × Fin m => P).map (MeasurableEquiv.curry (Fin K) (Fin m) X) := by
    rw [Measure.infinitePi_map_curry (fun (_ : Fin K) (_ : Fin m) => P)]
    simp only [Measure.infinitePi_eq_pi]
  rw [h₁,Measure.map_map hm (MeasurableEquiv.measurable _),← Measure.infinitePi_eq_pi]
  let e (r : Fin (l*m)) : Fin K × Fin m := (⟨k+(finProdFinEquiv.symm r).1,by omega⟩,(finProdFinEquiv.symm r).2)
  have he : Function.Injective e := by
    intro r r' h₂
    have h₃ := congrArg (fun q : Fin K × Fin m => (q.1 : ℕ)) h₂
    have h₄ := congrArg Prod.snd h₂
    refine finProdFinEquiv.symm.injective (Prod.ext (Fin.ext ?_) h₄)
    change k+_ = k+_ at h₃
    omega
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Fin K × Fin m => P) he

omit [MeasurableSpace X] in
theorem block_total_eq (H : T → X → ℝ) {K m k l : ℕ} (h : k+l ≤ K) (y : Fin K → Fin m → X) (t : T) :
    (∑ i ∈ Finset.Ioc k (k+l), blockSum H K m i y) t = ∑ r, H t (chunk h y r) := by
  have h₁ : Finset.Ioc k (k+l) = Finset.Ico (k+1) (k+l+1) := by ext i; simp only [Finset.mem_Ioc,Finset.mem_Ico]; omega
  rw [h₁,Finset.sum_Ico_eq_sum_range,show k+l+1-(k+1) = l by omega,Finset.sum_range,Finset.sum_apply,← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h₂ : 1 ≤ k+1+(a : ℕ) ∧ k+1+(a : ℕ) ≤ K := by omega
  unfold blockSum chunk
  rw [dite_eq_left h₂]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Equiv.symm_apply_apply]
  have h₃ : (⟨k+1+(a : ℕ)-1,by omega⟩ : Fin K) = ⟨k+a,by omega⟩ := Fin.ext (show k+1+(a : ℕ)-1 = k+a by omega)
  rw [h₃]

/-- The outer tail of the sum over some blocks. -/
theorem measure_blockLaw_le (H : T → X → ℝ) {K m k n : ℕ} (hkn : k ≤ n) (hn : n ≤ K) (c : ℝ≥0∞) :
    blockLaw P K m {y | c < supNorm (∑ i ∈ Finset.Ioc k n, blockSum H K m i y)} ≤ (Measure.pi fun _ : Fin ((n-k)*m) => P) {z | c < sumNorm H _ z} := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hkn
  have h₁ := measurePreserving_chunk (m := m) P hn
  have h₂ : {y : Fin K → Fin m → X | c < supNorm (∑ i ∈ Finset.Ioc k (k+l), blockSum H K m i y)} = chunk hn ⁻¹' {z | c < sumNorm H (l*m) z} := by
    ext y
    have h₃ : (∑ i ∈ Finset.Ioc k (k+l), blockSum H K m i y) = fun t => ∑ r, H t (chunk hn y r) :=
        funext fun t => block_total_eq H hn y t
    change c < supNorm _ ↔ c < supNorm _
    rw [h₃]
  rw [h₂]
  have h₄ : k+l-k = l := by omega
  rw [h₄]
  refine (measure_mono (preimage_mono (subset_toMeasurable (Measure.pi fun _ : Fin (l*m) => P) _))).trans ?_
  rw [h₁.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet,measure_toMeasurable]

/-- The first coordinates of a product measure do not lower the outer measure. -/
theorem measure_infinitePi_eq_measure {Y : Type*} [MeasurableSpace Y] (Q : Measure Y)
    [IsProbabilityMeasure Q] {K : ℕ} (i : Fin K) (E : Set Y) :
      (Measure.infinitePi fun _ : Fin K => Q) {y | y i ∈ E} = Q E := by
  obtain ⟨k,rfl⟩ : ∃ k, K = k+1 := ⟨K-1,by have := i.2; omega⟩
  rw [Measure.infinitePi_eq_pi]
  have h := measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => Q) i
  have h₁ : {y : Fin (k+1) → Y | y i ∈ E} = MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => Y) i ⁻¹' (E ×ˢ univ) := by
    ext y
    simp only [mem_preimage,mem_prod,mem_univ,and_true]
    rfl
  rw [h₁,h.measure_preimage_equiv,Measure.prod_prod,measure_univ,mul_one]

/-- The outer probability that one of K independent points is in a set. -/
theorem le_union_measure {Y : Type*} [MeasurableSpace Y] (Q : Measure Y) [IsProbabilityMeasure Q]
    (K : ℕ) (E : Set Y) : 1-(1-Q E)^K ≤
      (Measure.infinitePi fun _ : Fin K => Q) {y | ∃ i, y i ∈ E} := by
  classical
  set M := toMeasurable Q E
  have hM : MeasurableSet M := measurableSet_toMeasurable _ _
  let B (E : Set Y) (j : ℕ) : Set (Fin K → Y) := if h : j < K then {y | y ⟨j,h⟩ ∈ E} else ∅
  have h₁ (E : Set Y) : {y : Fin K → Y | ∃ i, y i ∈ E} = ⋃ j ∈ Finset.range K, B E j := by
    ext y
    simp only [mem_iUnion,Finset.mem_range,exists_prop]
    constructor
    · rintro ⟨i,hi⟩
      refine ⟨i,i.2,?_⟩
      unfold B
      rw [dite_eq_left i.2]
      exact hi
    · rintro ⟨j,hj,h⟩
      unfold B at h
      rw [dite_eq_left hj] at h
      exact ⟨_,h⟩
  have h₂ : (Measure.infinitePi fun _ : Fin K => Q) {y | ∃ i, y i ∈ M} ≤ (Measure.infinitePi fun _ : Fin K => Q) {y | ∃ i, y i ∈ E} := by
    rw [h₁,h₁]
    refine measure_biUnion_cover_le _ (fun j => ?_) fun j => ?_
    · unfold B
      split_ifs with hj
      · exact fun y hy => subset_toMeasurable Q E hy
      · exact subset_rfl
    · unfold B
      split_ifs with hj
      · rw [measure_infinitePi_eq_measure,measure_infinitePi_eq_measure,measure_toMeasurable]
      · rfl
  refine le_trans (le_of_eq ?_) h₂
  have h₃ : {y : Fin K → Y | ∃ i, y i ∈ M} = (univ.pi fun _ : Fin K => Mᶜ)ᶜ := by
    ext y
    simp
  rw [h₃,Measure.infinitePi_eq_pi,prob_compl_eq_one_sub (MeasurableSet.univ_pi fun _ => hM.compl),Measure.pi_pi,Finset.prod_const,Finset.card_univ,Fintype.card_fin,prob_compl_eq_one_sub hM,measure_toMeasurable]

theorem root_mul_le {K m l : ℕ} (hl : l ≤ K) : ENNReal.ofReal √((l*m : ℕ) : ℝ) ≤ ENNReal.ofReal √(K : ℝ)*ENNReal.ofReal √(m : ℝ) := by
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _),← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
  push_cast
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (Nat.cast_nonneg _)

/-- The outer tail of the scaled sums has order two, uniformly in the sample size. No envelope is needed. -/
theorem uniform_tail_le (H : T → X → ℝ) {x : ℝ≥0∞} {N : ℕ} (hN : 0 < N)
    (h : ∀ m ≥ N, (Measure.pi fun _ : Fin m => P) {z | x < rowNorm H m z} ≤ 1/4) {m : ℕ}
      (hm : N ≤ m) {K : ℕ} (hK : 0 < K) :
    (Measure.pi fun _ : Fin m => P) {z | 4*(ENNReal.ofReal √(K : ℝ)*x) < rowNorm H m z} ≤ (2*(K : ℝ≥0∞))⁻¹ := by
  have hm₀ : 0 < m := hN.trans_le hm
  set μ := blockLaw P K m
  set c := ENNReal.ofReal √(K : ℝ)*ENNReal.ofReal √(m : ℝ)*x
  have h₁ {k n : ℕ} (hk : k ≤ n) (hn : n ≤ K) : μ {y | c < supNorm (∑ i ∈ Finset.Ioc k n, blockSum H K m i y)} ≤ 1/4 := by
    rcases hk.eq_or_lt with rfl | hk'
    · have : {y : Fin K → Fin m → X | c < supNorm (∑ i ∈ Finset.Ioc k k, blockSum H K m i y)} = ∅ := by
        refine eq_empty_of_forall_notMem fun y hy => ?_
        have hy' : c < supNorm (∑ i ∈ Finset.Ioc k k, blockSum H K m i y) := hy
        rw [Finset.Ioc_self,Finset.sum_empty,isNormLike_supNorm.map_zero] at hy'
        exact not_lt_zero hy'
      rw [this,measure_empty]
      exact zero_le
    refine (measure_blockLaw_le P H hk hn c).trans ?_
    have hl : 1 ≤ n-k := by omega
    have hL : N ≤ (n-k)*m := hm.trans (Nat.le_mul_of_pos_left m hl)
    refine (measure_mono fun z hz => ?_).trans (h _ hL)
    refine (lt_rowNorm_iff_ofReal_sqrt_mul_lt_sumNorm H (hN.trans_le hL) z x).mpr
        (lt_of_le_of_lt ?_ hz)
    exact mul_le_mul_left (root_mul_le (by omega)) _
  have h₂ :=
      ottaviani_outer (P := fun _ : Fin K => Measure.pi fun _ : Fin m => P) (N := supNorm)
        (X := blockSum H K m) (block := fun c : Fin K => (c : ℕ)+1) isNormLike_supNorm
          (fun i => dependsOn_blockSum H K m i) K c c
  have h₃ : (Finset.Icc 1 K).sup (fun k => μ {y | c < supNorm (partialSum (blockSum H K m) K y-partialSum (blockSum H K m) k y)}) ≤ 1/4 := by
    refine Finset.sup_le fun k hk => ?_
    have hk' := (Finset.mem_Icc.mp hk).2
    simp only [partialSum_sub (blockSum H K m) hk']
    exact h₁ hk' le_rfl
  have h₄ : μ {y | c < supNorm (partialSum (blockSum H K m) K y)} ≤ 1/4 := h₁ (Nat.zero_le K) le_rfl
  have h₅ : (3/4 : ℝ≥0∞)*μ {y | c+c < maxSum supNorm (blockSum H K m) K y} ≤ 1/4 := by
    refine le_trans (mul_le_mul_left ?_ _) (h₂.trans h₄)
    refine le_trans (le_of_eq ?_) (tsub_le_tsub_left h₃ 1)
    refine (ENNReal.sub_eq_of_eq_add (by norm_num) ?_).symm
    rw [← ENNReal.add_div,show (3 : ℝ≥0∞)+1 = 4 by norm_num,ENNReal.div_self (by norm_num) (by norm_num)]
  set p := (Measure.pi fun _ : Fin m => P) {z | 4*(ENNReal.ofReal √(K : ℝ)*x) < rowNorm H m z}
  have h₆ : μ {y | ∃ i, y i ∈ {z | 4*(ENNReal.ofReal √(K : ℝ)*x) < rowNorm H m z}} ≤ μ {y | c+c < maxSum supNorm (blockSum H K m) K y} := by
    refine measure_mono fun y hy => ?_
    obtain ⟨i,hi⟩ := hy
    have h₇ := (lt_rowNorm_iff_ofReal_sqrt_mul_lt_sumNorm H hm₀ (y i) _).mp hi
    have h₈ : sumNorm H m (y i) = supNorm (partialSum (blockSum H K m) (i+1) y-partialSum (blockSum H K m) i y) := by
      rw [partialSum_sub (blockSum H K m) (Nat.le_succ _) y]
      have h₉ : Finset.Ioc (i : ℕ) ((i : ℕ)+1) = {(i : ℕ)+1} := by ext j; simp only [Finset.mem_Ioc,Finset.mem_singleton]; omega
      rw [Nat.succ_eq_add_one,h₉,Finset.sum_singleton]
      unfold sumNorm
      congr 1
      funext t
      unfold blockSum
      have h₁₀ : 1 ≤ (i : ℕ)+1 ∧ (i : ℕ)+1 ≤ K := ⟨by omega,i.2⟩
      rw [dite_eq_left h₁₀]
      rfl
    rw [h₈] at h₇
    by_contra h₉
    have h₁₀ : maxSum supNorm (blockSum H K m) K y ≤ c+c := not_lt.mp h₉
    have h₁₁ (k : ℕ) (hk : k ≤ K) : supNorm (partialSum (blockSum H K m) k y) ≤ c+c := by
      rcases Nat.eq_zero_or_pos k with rfl | hk₀
      · rw [partialSum_zero,isNormLike_supNorm.map_zero]
        exact zero_le
      · exact (Finset.le_sup (f := fun k => supNorm (partialSum (blockSum H K m) k y)) (Finset.mem_Icc.mpr ⟨hk₀,hk⟩)).trans h₁₀
    refine absurd h₇ (not_lt.mpr ?_)
    refine (isNormLike_supNorm.sub_le _ _).trans ((add_le_add (h₁₁ _ i.2) (h₁₁ _ i.2.le)).trans (le_of_eq ?_))
    unfold c
    ring
  have h₇ :=
      (le_union_measure (Measure.pi fun _ : Fin m => P) K
        {z | 4*(ENNReal.ofReal √(K : ℝ)*x) < rowNorm H m z}).trans h₆
  change 1-(1-p)^K ≤ _ at h₇
  have hp : p ≤ 1 := prob_le_one
  have hp' : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp
  have h₈ : (3/4 : ℝ≥0∞)*(1-(1-p)^K) ≤ 1/4 := (mul_le_mul_right h₇ _).trans h₅
  obtain ⟨q,hq⟩ : ∃ q : ℝ≥0, (q : ℝ≥0∞) = p := ⟨p.toNNReal,ENNReal.coe_toNNReal hp'⟩
  have hq₁ : (q : ℝ) ≤ 1 := by
    rw [← hq] at hp
    exact_mod_cast hp
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h₉ : (3/4 : ℝ)*(1-(1-(q : ℝ))^K) ≤ 1/4 := by
    have h₁₀ : (3/4 : ℝ≥0∞)*(1-(1-p)^K) = ENNReal.ofReal ((3/4 : ℝ)*(1-(1-(q : ℝ))^K)) := by
      rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_sub _ (pow_nonneg (sub_nonneg.mpr hq₁) _),ENNReal.ofReal_pow (sub_nonneg.mpr hq₁),ENNReal.ofReal_sub _ (NNReal.coe_nonneg q),ENNReal.ofReal_one,ENNReal.ofReal_coe_nnreal,hq,ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    rw [h₁₀,show (1/4 : ℝ≥0∞) = ENNReal.ofReal (1/4) by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num] at h₈
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp h₈
  have h₁₀ : (1-(q : ℝ))^K ≤ Real.exp (-(K*q)) := by
    have := pow_le_pow_left₀ (sub_nonneg.mpr hq₁) (Real.one_sub_le_exp_neg (q : ℝ)) K
    rwa [← Real.exp_natCast_mul,mul_neg] at this
  have h₁₁ : (K : ℝ)*q ≤ 1/2 := by
    have h₁₂ : 2/3 ≤ Real.exp (-(K*q)) := by linarith
    have h₁₃ : (K : ℝ)*q+1 ≤ Real.exp (K*q) := Real.add_one_le_exp _
    have h₁₄ : Real.exp (-(K*q))*Real.exp (K*q) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (K*q : ℝ),Real.exp_pos (-(K*q) : ℝ)]
  rw [← hq]
  refine ENNReal.le_inv_iff_mul_le.mpr ?_
  have h₁₂ : (q*(2*K) : ℝ≥0) ≤ 1 := by
    refine NNReal.coe_le_coe.mp ?_
    push_cast
    linarith
  exact_mod_cast h₁₂

/-- The constant in the bound for the outer mean. -/
def tailConstant : ℝ≥0∞ := 4*(2+∑' j : ℕ, (2*(((j+1)^2 : ℕ) : ℝ≥0∞))⁻¹)

theorem tailConstant_ne_top : tailConstant ≠ ⊤ := by
  have h₁ : Summable fun j : ℕ => (((j+1 : ℕ) : ℝ)^2)⁻¹ := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)
  have h₂ : ∑' j : ℕ, (2*(((j+1)^2 : ℕ) : ℝ≥0∞))⁻¹ ≠ ⊤ := by
    refine ne_top_of_le_ne_top h₁.tsum_ofReal_ne_top (tsum_le_tsum fun j => ?_)
    rw [ENNReal.ofReal_inv_of_pos (by positivity),← Nat.cast_pow,ENNReal.ofReal_natCast]
    exact ENNReal.inv_le_inv.mpr (le_mul_of_one_le_left zero_le one_le_two)
  exact ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨by norm_num,h₂⟩)

/-- The outer mean of the scaled sums is bounded by a constant times a level with a small outer tail. No envelope is needed. -/
theorem mean_le (H : T → X → ℝ) {x : ℝ≥0∞} (hx : x ≠ 0) (hx' : x ≠ ⊤) {N : ℕ} (hN : 0 < N) (h : ∀ m ≥ N, (Measure.pi fun _ : Fin m => P) {z | x < rowNorm H m z} ≤ 1/4) {m : ℕ} (hm : N ≤ m) :
    outerLIntegral (Measure.pi fun _ : Fin m => P) (rowNorm H m) ≤ tailConstant*x := by
  set μ := Measure.pi fun _ : Fin m => P
  set V := measurableCover μ (rowNorm H m)
  have hV : Measurable V := measurable_measurableCover _ _
  have h₀ : 4*x ≠ 0 := mul_ne_zero (by norm_num) hx
  have h₀' : 4*x ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hx'
  let E (j : ℕ) : Set (Fin m → X) := {z | 4*x*(j+1 : ℕ) < V z}
  have hE (j : ℕ) : MeasurableSet (E j) := measurableSet_lt measurable_const hV
  have h₁ (z : Fin m → X) : V z ≤ 4*x*(2+∑' j : ℕ, (E j).indicator (fun _ => (1 : ℝ≥0∞)) z) := by
    set t := V z/(4*x)
    have h₂ := le_one_add_tsum_indicator (t-1)
    have h₃ : V z = 4*x*t := (ENNReal.mul_div_cancel h₀ h₀').symm
    have h₄ : t ≤ 1+(t-1) := le_add_tsub
    refine h₃.le.trans (mul_le_mul_right (h₄.trans ((add_le_add le_rfl h₂).trans ?_)) _)
    rw [← add_assoc,one_add_one_eq_two]
    refine add_le_add le_rfl (tsum_le_tsum fun j => ?_)
    split_ifs with h₅
    · have h₆ : ((j+1 : ℕ) : ℝ≥0∞) < t := by
        by_contra h₇
        have h₈ : t-1 ≤ j := tsub_le_iff_right.mpr (by simpa using not_lt.mp h₇)
        have h₉ : ((j+1 : ℕ) : ℝ≥0∞) ≤ j := by push_cast; exact h₅.trans h₈
        have := Nat.cast_le.mp h₉
        omega
      have h₇ : z ∈ E j := by
        change 4*x*(j+1 : ℕ) < V z
        rw [mul_comm]
        exact (ENNReal.lt_div_iff_mul_lt (Or.inl h₀) (Or.inl h₀')).mp h₆
      rw [indicator_of_mem h₇]
    · exact zero_le
  have h₂ (j : ℕ) : μ (E j) ≤ (2*(((j+1)^2 : ℕ) : ℝ≥0∞))⁻¹ := by
    have h₃ := uniform_tail_le P H hN h hm (K := (j+1)^2) (by positivity)
    have h₄ : ENNReal.ofReal √(((j+1)^2 : ℕ) : ℝ) = ((j+1 : ℕ) : ℝ≥0∞) := by
      rw [Nat.cast_pow,Real.sqrt_sq (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
    rw [h₄,measure_lt_eq_measure_lt_measurableCover] at h₃
    have h₅ : 4*x*((j+1 : ℕ) : ℝ≥0∞) = 4*(((j+1 : ℕ) : ℝ≥0∞)*x) := by ring
    unfold E
    rw [h₅]
    exact h₃
  rw [outerLIntegral_eq_lintegral_measurableCover]
  have hS : Measurable fun z => ∑' j : ℕ, (E j).indicator (fun _ => (1 : ℝ≥0∞)) z := Measurable.tsum fun j => measurable_const.indicator (hE j)
  have hT : Measurable fun z => 2+∑' j : ℕ, (E j).indicator (fun _ => (1 : ℝ≥0∞)) z := hS.const_add 2
  calc
    ∫⁻ z, V z ∂μ ≤ ∫⁻ z, 4*x*(2+∑' j : ℕ, (E j).indicator (fun _ => (1 : ℝ≥0∞)) z) ∂μ := lintegral_mono h₁
    _ = 4*x*(2+∑' j : ℕ, μ (E j)) := by
      rw [lintegral_const_mul _ hT,lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,lintegral_tsum fun j => (measurable_const.indicator (hE j)).aemeasurable]
      simp only [lintegral_indicator_const (hE _),one_mul]
    _ ≤ 4*x*(2+∑' j : ℕ, (2*(((j+1)^2 : ℕ) : ℝ≥0∞))⁻¹) := mul_le_mul_right (add_le_add le_rfl (tsum_le_tsum h₂)) _
    _ = tailConstant*x := by unfold tailConstant; ring

/-- The outer mean of the oscillation is small. The class need not have a square integrable envelope. -/
theorem donsker_mean {F : Set (X → ℝ)} (hd : IsDonskerL2 P F) {ε : ℝ} (he : 0 < ε) : ∃ δ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, outerLIntegral (Measure.pi fun _ : Fin n => P) (rowNorm (evals (centeredPairs P F δ)) n) ≤ ENNReal.ofReal ε := by
  set c := tailConstant.toReal
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  have hx : 0 < ε/(c+1) := by positivity
  obtain ⟨δ,hδ,h⟩ := hd.2.2 (ε/(c+1)) hx 4⁻¹ (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨δ,hδ,?_⟩
  filter_upwards [eventually_ge_atTop (N+1)] with m hm
  have h₁ (m : ℕ) (hm : m ≥ N+1) : (Measure.pi fun _ : Fin m => P) {z | ENNReal.ofReal (ε/(c+1)) < rowNorm (evals (centeredPairs P F δ)) m z} ≤ 1/4 := by
    have h₂ := measurePreserving_canonLaw_init P m
    rw [measure_lt_eq_measure_lt_measurableCover,← h₂.measure_preimage (measurableSet_lt measurable_const (measurable_measurableCover _ _)).nullMeasurableSet]
    have h₃ := measurableCover_canonLaw_comp_init_ae_eq P m (rowNorm (evals (centeredPairs P F δ)) m)
    have h₄ : canonLaw P ((fun ω : ℕ → X => fun i : Fin m => ω i) ⁻¹' {z | ENNReal.ofReal (ε/(c+1)) < measurableCover (Measure.pi fun _ : Fin m => P) (rowNorm (evals (centeredPairs P F δ)) m) z}) = canonLaw P {ω | ENNReal.ofReal (ε/(c+1)) < rowNorm (evals (centeredPairs P F δ)) m fun i => ω i} := by
      rw [measure_lt_eq_measure_lt_measurableCover (μ := canonLaw P)]
      refine measure_congr ?_
      filter_upwards [h₃] with ω hω
      exact Iff.of_eq (congrArg (ENNReal.ofReal (ε/(c+1)) < ·) hω.symm)
    refine h₄.le.trans ((measure_mono ?_).trans ((hN m (by omega)).trans (by rw [one_div])))
    intro ω hw
    change ENNReal.ofReal (ε/(c+1)) < rowNorm (evals (centeredPairs P F δ)) m (fun i => ω i) at hw
    unfold rowNorm at hw
    obtain ⟨u,hh⟩ := lt_iSup_iff.mp hw
    rcases u with ⟨_,u,⟨f,hf,g,hg',hu,rfl⟩,rfl⟩
    rw [Real.eNorm_eq_ofReal_abs] at hh
    exact ⟨f,hf,g,hg',hu,lt_of_not_ge fun hle => hh.not_ge (ENNReal.ofReal_le_ofReal hle)⟩
  refine (mean_le P _ (ENNReal.ofReal_pos.mpr hx).ne' ENNReal.ofReal_ne_top N.succ_pos h₁ hm).trans ?_
  rw [← ENNReal.ofReal_toReal tailConstant_ne_top,← ENNReal.ofReal_mul hc]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_div_assoc',div_le_iff₀ (by positivity)]
  nlinarith

end NonparametricBayes.OuterTest
end
