/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.CellRatio
public import NonparametricBayes.PolyaTree.RetainedNodes
public import NonparametricBayes.PolyaTree.SplitConsistency

/-! # Consistency of random binary laws around an arbitrary base law
After GV (2017), Theorem 7.16, pp. 175–176, which has equal shapes on each level and splits centered at one half. The extension here is not stated there. The base law has arbitrary conditional split probabilities that stay away from zero and one. The random laws need not have densities, and only the truth has a density with respect to the base law. The uniform base has all split probabilities equal to one half.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
namespace NonparametricBayes

theorem split_affinity_le {t m : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hm : m ∈ Icc (0:ℝ) 1) :
    (t-m)^2 ≤ 8*(1-Real.sqrt t*Real.sqrt m-Real.sqrt (1-t)*Real.sqrt (1-m)) := by
  have hu := sub_nonneg.mpr ht.2
  have hv := sub_nonneg.mpr hm.2
  have ha : (Real.sqrt t+Real.sqrt m)^2 ≤ 4 := by
    have h1 : Real.sqrt t ≤ 1 := (Real.sqrt_le_sqrt ht.2).trans_eq Real.sqrt_one
    have h2 : Real.sqrt m ≤ 1 := (Real.sqrt_le_sqrt hm.2).trans_eq Real.sqrt_one
    nlinarith [Real.sqrt_nonneg t,Real.sqrt_nonneg m]
  have he : t-m = (Real.sqrt t-Real.sqrt m)*(Real.sqrt t+Real.sqrt m) := by
    rw [mul_comm,← sq_sub_sq,Real.sq_sqrt ht.1,Real.sq_sqrt hm.1]
  rw [he,mul_pow]
  refine (mul_le_mul_of_nonneg_left ha (sq_nonneg _)).trans ?_
  nlinarith [Real.sq_sqrt ht.1,Real.sq_sqrt hm.1,Real.sq_sqrt hu,Real.sq_sqrt hv,
    sq_nonneg (Real.sqrt (1-t)-Real.sqrt (1-m))]

def baseWeight (p q : List Bool → ℝ) (l : List Bool) := Real.sqrt (p l)*Real.sqrt (q l)

theorem baseWeight_nonneg (p q : List Bool → ℝ) (l : List Bool) : 0 ≤ baseWeight p q l := by
  unfold baseWeight
  positivity

variable {p q t m : List Bool → ℝ} {G : Set (List Bool)}

theorem BinaryFlow.base_increment_le (hp : BinaryFlow p t) (hq : BinaryFlow q m) (l : List Bool) :
    baseWeight p q l*(t l-m l)^2 ≤
      8*(baseWeight p q l-(baseWeight p q (false::l)+baseWeight p q (true::l))) := by
  refine (mul_le_mul_of_nonneg_left (split_affinity_le (hp.2 l).2.1 (hq.2 l).2.1)
      (baseWeight_nonneg p q l)).trans_eq ?_
  unfold baseWeight
  rw [(hp.2 l).2.2.1,(hp.2 l).2.2.2,(hq.2 l).2.2.1,(hq.2 l).2.2.2,Real.sqrt_mul (hp.2 l).1,Real.sqrt_mul (hp.2 l).1,
    Real.sqrt_mul (hq.2 l).1,Real.sqrt_mul (hq.2 l).1]
  ring

theorem base_charge_summable (hp : BinaryFlow p t) (hq : BinaryFlow q m)
    {M : ℝ} (hm : 0 ≤ M) (hg : ∀ l ∈ G, p l ≤ M*baseWeight p q l) :
    Summable (levelCharge G p (fun l => (t l-m l)^2)) := by
  let a := fun n => ∑ l ∈ binaryLevel n, baseWeight p q l
  have hn (l) : 0 ≤ G.indicator (fun l => p l*(t l-m l)^2) l := by
    by_cases hl : l ∈ G
    · rw [indicator_of_mem hl];exact mul_nonneg (hp.2 l).1 (sq_nonneg _)
    rw [indicator_of_notMem hl]
  have hu (n) : levelCharge G p (fun l => (t l-m l)^2) n ≤ 8*M*(a n-a (n+1)) := by
    unfold a levelCharge
    rw [sum_binaryLevel_succ,← Finset.sum_sub_distrib,Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    have hs := mul_le_mul_of_nonneg_left (hp.base_increment_le hq l) hm
    rw [show 8*M = M*8 by ring,mul_assoc]
    apply le_trans _ hs
    rw [← mul_assoc]
    by_cases hl : l ∈ G
    · rw [indicator_of_mem hl]
      exact mul_le_mul_of_nonneg_right (hg _ hl) (sq_nonneg _)
    rw [indicator_of_notMem hl]
    exact mul_nonneg (mul_nonneg hm (baseWeight_nonneg p q l)) (sq_nonneg _)
  refine summable_of_sum_range_le (fun n => Finset.sum_nonneg (fun l _ => hn l)) (c := 8*M*a 0) fun n => ?_
  apply (Finset.sum_le_sum (s := Finset.range n) (fun i _ => hu i)).trans
  rw [← Finset.mul_sum,Finset.sum_range_sub']
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (Finset.sum_nonneg
    (fun l _ => baseWeight_nonneg p q l))) (by positivity)

variable {P B : Measure (ℕ → Bool)} [IsProbabilityMeasure P] [IsProbabilityMeasure B]

def ratioRegion (P B : Measure (ℕ → Bool)) (M : ℕ) := {x | ∀ k, (cellRatio P B k x).toReal ≤ M}

theorem measurableSet_ratioRegion (M : ℕ) : MeasurableSet (ratioRegion P B M) := by
  simp only [ratioRegion,ofPred_forall]
  refine MeasurableSet.iInter fun n => ?_
  have hm := (cellRatio_measurable P B n).mono ((pathFiltration Bool).le n) le_rfl
  exact measurableSet_le hm.ennreal_toReal measurable_const

theorem tendsto_measure_compl_ratioRegion (hp : P ≪ B) :
    Tendsto (fun M => P ((ratioRegion P B M)ᶜ)) atTop (𝓝 0) := by
  have hm : Antitone (fun M => (ratioRegion P B M)ᶜ) := by
    intro i j hij
    exact compl_subset_compl.mpr (fun x hx k => (hx k).trans (Nat.cast_le.mpr hij))
  have ht := tendsto_measure_iInter_atTop (μ := P)
    (fun i => (measurableSet_ratioRegion (P := P) (B := B) i).compl.nullMeasurableSet) hm
      ⟨0,measure_ne_top _ _⟩
  have he : P (⋂ i, (ratioRegion P B i)ᶜ) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hp.ae_le (cellRatio_tendsto hp),hp.ae_le (Measure.rnDeriv_ne_top P B)] with x hx hq
    obtain ⟨b,hb⟩ := ((ENNReal.tendsto_toReal hq).comp hx).bddAbove_range
    obtain ⟨M,hM⟩ := exists_nat_gt b
    intro h
    exact mem_iInter.mp h M (fun k => (hb (mem_range_self k)).trans hM.le)
  rwa [he] at ht

/-- Nodes that carry almost all of the truth and have a finite total squared distance to the base splits. -/
theorem exists_base_nodes (hp : P ≪ B) (hB : BinaryFlow (binaryMass B) m) {δ : ℝ≥0∞} (hd : 0 < δ) :
    ∃ G : Set (List Bool), (∀ b l, b::l ∈ G → l ∈ G) ∧
      Summable (levelCharge G (binaryMass P) (fun l => (binaryTransition P l-m l)^2)) ∧
      ∃ S : Set (ℕ → Bool), P (Sᶜ) < δ ∧ ∀ x ∈ S, ∀ n, pathNode x n ∈ G := by
  obtain ⟨M,hM⟩ := ((tendsto_measure_compl_ratioRegion hp).eventually (gt_mem_nhds hd)).exists
  let G := {l | ∃ x ∈ ratioRegion P B M, x ∈ binaryCell l}
  refine ⟨G,?_,?_,ratioRegion P B M,hM,?_⟩
  · rintro b l ⟨x,hx,h⟩
    rw [binaryCell_cons] at h
    exact ⟨x,hx,h.1⟩
  · refine base_charge_summable (binaryFlow_binaryMass P) hB (Real.sqrt_nonneg (M:ℝ)) ?_
    rintro l ⟨x,hx,hl⟩
    have he := binaryCell_eq_pathCell x l.length
    rw [show pathNode x l.length = l from hl] at he
    have hb := hx l.length
    rw [cellRatio,← he,ENNReal.toReal_div] at hb
    have hu : binaryMass P l ≤ M*binaryMass B l := by
      by_cases hz : B (binaryCell l) = 0
      · simp [binaryMass,measureReal_def,hz,hp hz]
      exact (div_le_iff₀ (ENNReal.toReal_pos hz (measure_ne_top _ _))).mp hb
    have hn : 0 ≤ binaryMass P l := measureReal_nonneg
    unfold baseWeight
    rw [mul_left_comm,← Real.sqrt_mul (Nat.cast_nonneg _)]
    exact (Real.mul_self_sqrt hn).symm.le.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt hu) (Real.sqrt_nonneg _))
  · intro x hx n
    exact ⟨x,hx,by rw [binaryCell_eq_pathCell];exact fun _ _ => rfl⟩

theorem base_split_criterion (hp : P ≪ B) (hB : BinaryFlow (binaryMass B) m) {ε : ℝ} (he : 0 < ε) :
    ∃ G : Set (List Bool),
      Summable (levelCharge G (binaryMass P) (fun l => (binaryTransition P l-m l)^2)) ∧
      ∀ (Q : Measure (ℕ → Bool)) [IsProbabilityMeasure Q],
        ∀ u, BinaryFlow (binaryMass Q) u → ε ≤ tvDist P Q →
        ENNReal.ofReal (ε^2/64) ≤ splitCost G (binaryMass P) (binaryTransition P) u := by
  obtain ⟨G,hg,hs,S,hS,hg'⟩ :=
      exists_base_nodes hp hB (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε^2/64))
  refine ⟨G,hs,?_⟩
  intro Q hQ u hu hd
  by_contra! hx
  have hR : P.real (Sᶜ) < ε^2/64 := by
    have ht := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hS
    rwa [ENNReal.toReal_ofReal (by positivity)] at ht
  have htv : tvDist P Q ≤ ε/2 := by
    refine tvDist_le_of_levels fun n => ?_
    let a := levelCharge G (binaryMass P) (fun l => binaryGap (binaryTransition P l) (u l))
    have hn (j : ℕ) : 0 ≤ a j := by
      refine Finset.sum_nonneg fun l _ => ?_
      by_cases hl : l ∈ G
      · rw [indicator_of_mem hl]
        exact mul_nonneg measureReal_nonneg
            (binaryGap_bounds ((binaryFlow_binaryMass P).2 l).2.1 (hu.2 l).2.1).1
      rw [indicator_of_notMem hl]
    have h1 : ENNReal.ofReal (∑ j ∈ Finset.range n, a j) < ENNReal.ofReal (ε^2/64) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hn j)]
      exact lt_of_le_of_lt (sum_le_tsum (Finset.range n)) hx
    have h2 := (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < ε^2/64)).mp h1
    have h3 := (sum_binaryLevel_le_measureReal_compl P hg' n).trans_lt hR
    have h4 := sq_levelVariation_le (binaryFlow_binaryMass P) hu hg n
    unfold a at h2
    nlinarith
  linarith

theorem splitGap_base_le {δ t u m : ℝ} (hd : 0 < δ) (ht : 0 ≤ t) (hu : 0 ≤ u) (hm : δ ≤ m) :
    splitGap t u ≤ 2/δ*(t-m)^2+2/δ*(t-u)^2 := by
  have hc : 0 < 2/δ := by positivity
  by_cases h : t+u < δ/2
  · have h1 :=
      (splitGap_mem_Icc_zero ht hu).2.trans
        (show |t-u| ≤ t+u from abs_le.mpr ⟨by linarith,by linarith⟩)
    have h2 : (δ/2)^2 ≤ (t-m)^2 := by
      rw [← neg_sub m t,neg_sq]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h3 : δ/2 = 2/δ*(δ/2)^2 := by field_simp
    have h4 := mul_le_mul_of_nonneg_left h2 hc.le
    have h5 := mul_nonneg hc.le (sq_nonneg (t-u))
    linarith
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  have h0 : 0 < t+u := by linarith
  unfold splitGap
  rw [div_le_iff₀ h0]
  have h1 : 1 ≤ 2/δ*(t+u) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hd]
    linarith
  nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (t-u))]

theorem binaryGap_le {δ t u m : ℝ} (hd : 0 < δ) (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1)
    (hm : m ∈ Icc δ (1-δ)) :
    binaryGap t u ≤ 4/δ*(t-m)^2+4/δ*(t-u)^2 := by
  have h1 := splitGap_base_le hd ht.1 hu.1 hm.1
  have h2 :=
      splitGap_base_le (m := 1-m) hd (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hu.2)
        (by linarith [hm.2])
  have h3 : 4/δ = 2/δ+2/δ := by ring
  unfold binaryGap
  rw [show 1-t-(1-m) = -(t-m) by ring,show 1-t-(1-u) = -(t-u) by ring,neg_sq,neg_sq] at h2
  rw [h3]
  linarith

variable {Ω : Type*} [MeasurableSpace Ω]

theorem meanGap_base_le {ν : Measure Ω} [IsProbabilityMeasure ν] {δ t m : ℝ} {u : Ω → ℝ}
    (hd : 0 < δ)
    (ht : t ∈ Icc (0:ℝ) 1) (hm : m ∈ Icc δ (1-δ)) (hu : Measurable u) (hu' : ∀ᵐ x ∂ν, u x ∈ Icc (0:ℝ) 1) :
    meanGap ν t u ≤ 4/δ*(t-m)^2+4/δ*splitRisk ν t u := by
  obtain ⟨h1,h2⟩ := split_integrable ht hu hu'
  have h := integral_mono_ae h1 ((integrable_const (4/δ*(t-m)^2)).add (h2.const_mul (4/δ)))
    (hu'.mono fun _ hx => binaryGap_le hd ht hx hm)
  simp only [Pi.add_apply] at h
  rw [integral_add (integrable_const _) (h2.const_mul _),integral_const,probReal_univ,one_smul,
    integral_const_mul] at h
  exact h

variable {V : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (V n)] {u : Ω → List Bool → ℝ}

theorem base_cost_tendsto (hp : BinaryFlow p t) {δ : ℝ} (hd : 0 < δ) (hδ : ∀ l, m l ∈ Icc δ (1-δ))
    (hm : ∀ l, Measurable (fun x => u x l))
    (hu : ∀ n, ∀ᵐ x ∂V n, ∀ l, u x l ∈ Icc (0:ℝ) 1)
    (hl : ∀ l, 0 < p l → Tendsto (fun n => splitRisk (V n) (t l) (fun x => u x l)) atTop (𝓝 0))
    {C : ℝ} {e : List Bool → ℝ}
    (hb : ∀ n l, 0 < p l → splitRisk (V n) (t l) (fun x => u x l) ≤ C*(t l-m l)^2+e l)
    (G : Set (List Bool)) (hs : Summable (levelCharge G p (fun l => (t l-m l)^2)))
    (he : Summable (levelCharge G p e)) :
    Tendsto (fun n => ∫⁻ x, splitCost G p t (u x) ∂V n) atTop (𝓝 0) := by
  let a := fun n k => levelCharge G p (fun l => meanGap (V n) (t l) (fun x => u x l)) k
  let b := fun k => (4/δ+4/δ*C)*levelCharge G p (fun l => (t l-m l)^2) k+4/δ*levelCharge G p e k
  have hc : 0 < 4/δ := by positivity
  have hB : Summable b := (hs.mul_left _).add (he.mul_left _)
  have ha (n k) : a n k ≤ b k := by
    unfold a b
    simp only [levelCharge_eq_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    by_cases hg : l ∈ G
    · rw [indicator_of_mem hg]
      rcases (hp.2 l).1.eq_or_lt with h|h
      · simp [← h]
      have hj :=
          (meanGap_base_le hd (hp.2 l).2.1 (hδ l) (hm l) ((hu n).mono fun _ hx => hx l)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hb n l h) hc.le))
      exact (mul_le_mul_of_nonneg_left hj h.le).trans_eq (by ring)
    simp [hg]
  have ht (k) : Tendsto (fun n => a n k) atTop (𝓝 0) := by
    unfold a
    simp only [levelCharge_eq_sum]
    suffices hh : ∀ l, Tendsto (fun n => G.indicator p l*
        meanGap (V n) (t l) (fun x => u x l)) atTop (𝓝 0) by
      simpa using tendsto_finsetSum (binaryLevel k) (fun l _ => hh l)
    intro l
    by_cases hg : l ∈ G
    · rw [indicator_of_mem hg]
      rcases (hp.2 l).1.eq_or_lt with h|h
      · simp [← h]
      simpa using (meanGap_tendsto (hp.2 l).2.1 (hm l)
        (fun n => (hu n).mono fun _ hx => hx l) (hl l h)).const_mul (p l)
    simp [hg]
  have hin := tendsto_lintegral_of_dominated_convergence (μ := Measure.count)
    (F := fun n k => ENNReal.ofReal (a n k)) (f := fun _ => 0) (fun k => ENNReal.ofReal (b k))
    (fun _ => measurable_of_countable _) (fun n => .of_forall fun k => ENNReal.ofReal_le_ofReal (ha n k))
    (by rw [lintegral_count];exact hB.tsum_ofReal_lt_top.ne)
    (.of_forall fun k => by simpa using ENNReal.tendsto_ofReal (ht k))
  simp only [lintegral_count,tsum_zero] at hin
  simpa only [lintegral_splitCost_eq hp hm (hu _),a] using hin

/-- Convergence in total variation from nodewise risks around an arbitrary base law. -/
theorem tv_consistency_base (hp : P ≪ B) (hB : BinaryFlow (binaryMass B) m)
    {δ : ℝ} (hd : 0 < δ) (hδ : ∀ l, m l ∈ Icc δ (1-δ))
    (Q : Ω → Measure (ℕ → Bool)) [∀ x, IsProbabilityMeasure (Q x)]
    (hm : ∀ l, Measurable (fun x => u x l))
    (hu : ∀ n, ∀ᵐ x ∂V n, BinaryFlow (binaryMass (Q x)) (u x))
    (hl : ∀ l, 0 < binaryMass P l →
      Tendsto (fun n => splitRisk (V n) (binaryTransition P l) (fun x => u x l)) atTop (𝓝 0))
    {C : ℝ} {e : List Bool → ℝ}
    (hb : ∀ n l, 0 < binaryMass P l →
      splitRisk (V n) (binaryTransition P l) (fun x => u x l) ≤ C*(binaryTransition P l-m l)^2+e l)
    (he : ∀ l, 0 ≤ e l) (hs : Summable (levelCharge univ (binaryMass P) e)) :
    ∀ ε > 0, Tendsto (fun n => V n {x | ε ≤ tvDist P (Q x)}) atTop (𝓝 0) := by
  intro ε hε
  obtain ⟨G,hG,ht⟩ := base_split_criterion hp hB hε
  have hsum : Summable (levelCharge G (binaryMass P) e) := by
    refine Summable.of_nonneg_of_le ?_ ?_ hs
    · intro n
      refine Finset.sum_nonneg fun l _ => ?_
      by_cases h : l ∈ G
      · rw [indicator_of_mem h];exact mul_nonneg measureReal_nonneg (he l)
      simp [h]
    intro n
    refine Finset.sum_le_sum fun l _ => ?_
    rw [indicator_of_mem (mem_univ _)]
    by_cases h : l ∈ G
    · rw [indicator_of_mem h]
    rw [indicator_of_notMem h]
    exact mul_nonneg measureReal_nonneg (he l)
  let b := ENNReal.ofReal (ε^2/64)
  have hpos : b ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hz := base_cost_tendsto (binaryFlow_binaryMass P) hd hδ hm
    (fun n => (hu n).mono fun _ hx l => (hx.2 l).2.1) hl hb G hG hsum
  have hlim := ENNReal.Tendsto.mul hz (Or.inr (ENNReal.inv_ne_top.mpr hpos))
    (tendsto_const_nhds (x := b⁻¹)) (Or.inr ENNReal.zero_ne_top)
  rw [zero_mul] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) ?_
  intro n
  change V n {x | ε ≤ tvDist P (Q x)} ≤ (∫⁻ x, splitCost G (binaryMass P) (binaryTransition P) (u x) ∂V n)*b⁻¹
  rw [← div_eq_mul_inv]
  refine le_trans (measure_mono_ae ?_)
    (meas_ge_le_lintegral_div (measurable_splitCost G (binaryMass P) (binaryTransition P) hm).aemeasurable
      hpos ENNReal.ofReal_ne_top)
  filter_upwards [hu n] with x hx using fun hd => ht (Q x) (u x) hx hd

end NonparametricBayes
end
