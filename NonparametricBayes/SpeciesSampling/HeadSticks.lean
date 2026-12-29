/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.GammaRatio
public import NonparametricBayes.Dirichlet.GammaTilt

/-! # The Dirichlet law in stick-breaking form
GV (2017), Corollary G.5, p. 564, in one direction, Propositions G.2(i) and G.3, p. 563, and the proof of Theorem 14.37, pp. 469–470. Independent beta breaks with the shapes of a Dirichlet law give the normalized gamma vector, and the part of the first cells is a beta multiple of an independent Dirichlet vector.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
namespace NonparametricBayes.HeadSticks

/-- The first sticks and the length that is left. -/
def headSticks {K : ℕ} (u : Fin K → ℝ) : (Fin K → ℝ) × ℝ := (fun j => (∏ i ∈ Finset.Iio j, (1-u i))*u j,∏ i, (1-u i))

/-- Add one stick in front of the others. -/
def prependStick {K : ℕ} (p : ℝ × (Fin K → ℝ) × ℝ) : (Fin (K+1) → ℝ) × ℝ := (Fin.cons p.1 fun j => (1-p.1)*p.2.1 j,(1-p.1)*p.2.2)

theorem headSticks_cons {K : ℕ} (x : ℝ) (u : Fin K → ℝ) : headSticks (Fin.cons x u) = prependStick (x,headSticks u) := by
  refine Prod.ext (funext fun j => ?_) ?_
  · refine Fin.cases ?_ (fun j => ?_) j
    · have h : Finset.Iio (0 : Fin (K+1)) = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => absurd (Finset.mem_Iio.mp hi) (Fin.not_lt_zero i)
      simp [headSticks,prependStick,h]
    · have h : ∏ i ∈ Finset.Iio j.succ, (1-(Fin.cons x u : Fin (K+1) → ℝ) i) = (1-x)*∏ i ∈ Finset.Iio j, (1-u i) := by
        have h₁ : Finset.Iio j.succ = insert 0 ((Finset.Iio j).map (Fin.succEmb K)) := by
          ext i
          refine Fin.cases ?_ (fun i => ?_) i
          · simp
          · simp
        rw [h₁,Finset.prod_insert (by simp),Finset.prod_map]
        simp
      simp only [headSticks,prependStick,Fin.cons_succ,h,mul_assoc]
  · simp [headSticks,prependStick,Fin.prod_univ_succ]

/-- A vector and one more entry, divided by the total. -/
def shares {K : ℕ} (p : (Fin K → ℝ) × ℝ) : (Fin K → ℝ) × ℝ := (fun j => p.1 j/(∑ i, p.1 i+p.2),p.2/(∑ i, p.1 i+p.2))

/-- The total of a vector and one more entry. -/
def total {K : ℕ} (p : (Fin K → ℝ) × ℝ) : ℝ := ∑ i, p.1 i+p.2

theorem measurable_total {K : ℕ} : Measurable (total (K := K)) := by unfold total; fun_prop

theorem measurable_shares {K : ℕ} : Measurable (shares (K := K)) := by
  have h : Measurable fun (p : (Fin K → ℝ) × ℝ) j => p.1 j/(∑ i, p.1 i+p.2) := Measurable.of_eval fun j => by fun_prop
  exact h.prodMk (by fun_prop)

theorem measurable_headSticks {K : ℕ} : Measurable (headSticks (K := K)) := by
  have h : Measurable fun (u : Fin K → ℝ) j => (∏ i ∈ Finset.Iio j, (1-u i))*u j := Measurable.of_eval fun j => by fun_prop
  exact h.prodMk (by fun_prop)

theorem measurable_prependStick {K : ℕ} : Measurable (prependStick (K := K)) := by
  have h : Measurable fun p : ℝ × (Fin K → ℝ) × ℝ => (Fin.cons p.1 fun j => (1-p.1)*p.2.1 j : Fin (K+1) → ℝ) := by
    refine Measurable.of_eval fun j => ?_
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa using measurable_fst
    · simp only [Fin.cons_succ]
      fun_prop
  exact h.prodMk (by fun_prop)

theorem measurable_cons {K : ℕ} : Measurable fun p : ℝ × (Fin K → ℝ) => (Fin.cons p.1 p.2 : Fin (K+1) → ℝ) := by
  refine Measurable.of_eval fun j => ?_
  refine Fin.cases ?_ (fun j => ?_) j
  · simpa using measurable_fst
  · simp only [Fin.cons_succ]
    exact (measurable_pi_apply j).comp measurable_snd

/-- A product measure, with the first coordinate taken apart. -/
theorem map_cons_fst_eq_pi {K : ℕ} (μ : Fin (K+1) → Measure ℝ) [∀ i, SigmaFinite (μ i)] :
    ((μ 0).prod (Measure.pi fun i : Fin K => μ i.succ)).map (fun p => (Fin.cons p.1 p.2 : Fin (K+1) → ℝ)) = Measure.pi μ := by
  have h := (measurePreserving_piFinSuccAbove μ 0).symm.map_eq
  have h₁ : ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K+1) => ℝ) 0).symm = fun p => (Fin.cons p.1 p.2 : Fin (K+1) → ℝ) := by
    funext p
    refine (MeasurableEquiv.symm_apply_eq _).mpr (Prod.ext rfl (funext fun j => ?_))
    change p.2 j = (Fin.cons p.1 p.2 : Fin (K+1) → ℝ) (Fin.succAbove 0 j)
    rw [Fin.succAbove_zero,Fin.cons_succ]
  rw [h₁] at h
  simpa only [Fin.succAbove_zero] using h

variable {K : ℕ} (a : Fin K → ℝ≥0) (b : ℝ≥0)

/-- Independent gamma variables. -/
def gammaBlock : Measure ((Fin K → ℝ) × ℝ) := (Measure.pi fun i => gammaCell (a i)).prod (gammaCell b)

instance isProbabilityMeasure_gammaBlock :
    IsProbabilityMeasure (gammaBlock a b) := by unfold gammaBlock; infer_instance

theorem gammaBlock_nonneg : ∀ᵐ p ∂gammaBlock a b, ∀ i, 0 ≤ p.1 i :=
  Measure.quasiMeasurePreserving_fst.ae (ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval (fun i => gammaCell (a i)) i).ae ((gammaCell_support _).mono fun _ h => h.1))

variable {b} in
theorem gammaBlock_pos (hb : 0 < b) : ∀ᵐ p ∂gammaBlock a b, 0 < p.2 :=
  Measure.quasiMeasurePreserving_snd.ae ((gammaCell_support b).mono fun _ h => h.2.mpr hb)

/-- The coordinates of a vector, with the last one apart. -/
def splitLast {K : ℕ} (y : Fin (K+1) → ℝ) : (Fin K → ℝ) × ℝ := (fun i => y i.castSucc,y (Fin.last K))

theorem measurable_splitLast {K : ℕ} : Measurable (splitLast (K := K)) := (Measurable.of_eval fun _ => measurable_pi_apply _).prodMk (measurable_pi_apply _)

theorem total_eq_sum {K : ℕ} (y : Fin (K+1) → ℝ) : total (splitLast y) = ∑ i, y i :=
    (Fin.sum_univ_castSucc y).symm

theorem shares_eq_splitLast {K : ℕ} (y : Fin (K+1) → ℝ) : shares (splitLast y) =
    splitLast (proportions y) := by
  have h := total_eq_sum y
  unfold total at h
  unfold shares
  rw [h]
  rfl

theorem map_splitLast_eq_gammaBlock :
    (Measure.pi fun i => gammaCell ((Fin.snoc a b : Fin (K+1) → ℝ≥0) i)).map splitLast =
      gammaBlock a b := by
  let c : Fin (K+1) → ℝ≥0 := Fin.snoc a b
  have h := (measurePreserving_piFinSuccAbove (fun i => gammaCell (c i)) (Fin.last K)).map_eq
  have h₁ : splitLast (K := K) = Prod.swap ∘ MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last K) := by
    funext y
    refine Prod.ext (funext fun i => ?_) rfl
    simp only [splitLast,MeasurableEquiv.piFinSuccAbove]
    exact congrArg y (Fin.succAbove_last_apply i).symm
  change (Measure.pi fun i => gammaCell (c i)).map splitLast = _
  rw [h₁,← Measure.map_map measurable_swap (MeasurableEquiv.measurable _),h,Measure.prod_swap]
  unfold gammaBlock
  simp [c]

/-- The shares of independent gamma variables have a Dirichlet law. -/
theorem map_shares_eq_map_splitLast : (gammaBlock a b).map shares =
    (dirichletLaw (Fin.snoc a b : Fin (K+1) → ℝ≥0)).map splitLast := by
  unfold dirichletLaw
  rw [← map_splitLast_eq_gammaBlock,Measure.map_map measurable_shares measurable_splitLast,
      Measure.map_map measurable_splitLast measurable_proportions]
  exact congrArg (fun f => Measure.map f _) (funext shares_eq_splitLast)

/-- The shares are independent of the total. -/
theorem map_shares_eq : (gammaBlock a b).map (fun p => (shares p,total p)) =
    ((gammaBlock a b).map shares).prod (gammaCell (∑ i, a i+b)) := by
  let c : Fin (K+1) → ℝ≥0 := Fin.snoc a b
  let P := Measure.pi fun i => gammaCell (c i)
  have hc : ∑ i, c i = ∑ i, a i+b := by rw [Fin.sum_univ_castSucc]; simp [c]
  have hsum : Measurable fun y : Fin (K+1) → ℝ => ∑ i, y i := by fun_prop
  have hi :=
      (indepFun_proportions c).map_prod_eq_prod_map_map measurable_proportions.aemeasurable
        hsum.aemeasurable
  rw [map_sum_eq_gammaCell,hc] at hi
  have h₁ : P.map ((fun p => (shares p,total p)) ∘ splitLast) = (P.map fun y => (proportions y,∑ i, y i)).map (Prod.map splitLast id) := by
    rw [Measure.map_map (measurable_splitLast.prodMap measurable_id) (measurable_proportions.prodMk hsum)]
    exact congrArg (fun f => P.map f)
        (funext fun y => Prod.ext (shares_eq_splitLast y) (total_eq_sum y))
  rw [map_shares_eq_map_splitLast]
  conv_lhs => rw [← map_splitLast_eq_gammaBlock]
  rw [Measure.map_map (measurable_shares.prodMk measurable_total) measurable_splitLast]
  refine h₁.trans ?_
  rw [hi,← Measure.map_prod_map _ _ measurable_splitLast measurable_id,Measure.map_id]
  rfl

/-- A gamma vector with a new first entry has the shares of a new first stick. -/
theorem shares_cons {y₀ : ℝ} {p : (Fin K → ℝ) × ℝ} (h₀ : 0 ≤ y₀) (h : 0 < total p) :
    shares (Fin.cons y₀ p.1,p.2) = prependStick (gammaShare (total p,y₀),shares p) := by
  have h₁ : ∑ i, (Fin.cons y₀ p.1 : Fin (K+1) → ℝ) i+p.2 = total p+y₀ := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,total]
    ring
  have h₂ : total p+y₀ ≠ 0 := by positivity
  have h₃ : 1-y₀/(total p+y₀) = total p/(total p+y₀) := by field_simp; ring
  have h₄ (z : ℝ) : z/(total p+y₀) = (1-y₀/(total p+y₀))*(z/total p) := by
    rw [h₃]
    field_simp
  unfold shares prependStick gammaShare
  simp only [h₁]
  refine Prod.ext (funext fun j => ?_) (h₄ _)
  refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  · simp only [Fin.cons_succ]
    exact h₄ _

theorem shares_succ {a : Fin (K+1) → ℝ≥0} {b : ℝ≥0} (h₀ : 0 < a 0) (hb : 0 < b) :
    (gammaBlock a b).map shares = ((betaMeasure (a 0) (∑ i : Fin K, a i.succ+b : ℝ≥0)).prod ((gammaBlock (fun i => a i.succ) b).map shares)).map prependStick := by
  let a' : Fin K → ℝ≥0 := fun i => a i.succ
  let ν := gammaBlock a' b
  have hβ : 0 < ∑ i, a' i+b := by positivity
  let e (p : ℝ × (Fin K → ℝ) × ℝ) : (Fin (K+1) → ℝ) × ℝ := (Fin.cons p.1 p.2.1,p.2.2)
  have hcons := measurable_cons (K := K)
  have he : Measurable e := (hcons.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd
  have hP : ((gammaCell (a 0)).prod ν).map e = gammaBlock a b := by
    have h₁ :
        (((gammaCell (a 0)).prod (Measure.pi fun i => gammaCell (a' i))).map fun p =>
          (Fin.cons p.1 p.2 : Fin (K+1) → ℝ)) = Measure.pi fun i => gammaCell (a i) :=
            map_cons_fst_eq_pi fun i => gammaCell (a i)
    unfold gammaBlock
    rw [← h₁]
    have h₂ := Measure.map_prod_map ((gammaCell (a 0)).prod (Measure.pi fun i => gammaCell (a' i))) (gammaCell b) hcons measurable_id
    rw [Measure.map_id] at h₂
    change ((gammaCell (a 0)).prod ((Measure.pi fun i => gammaCell (a' i)).prod (gammaCell b))).map e = _
    rw [h₂,← Measure.prodAssoc_prod,Measure.map_map he (MeasurableEquiv.measurable _)]
    rfl
  have hsp : Measurable fun p : ℝ × (Fin K → ℝ) × ℝ => (gammaShare (total p.2,p.1),shares p.2) :=
    (measurable_gammaShare.comp ((measurable_total.comp measurable_snd).prodMk measurable_fst)).prodMk (measurable_shares.comp measurable_snd)
  have h₁ : ((gammaCell (a 0)).prod ν).map (fun p => (gammaShare (total p.2,p.1),shares p.2)) = (betaMeasure (a 0) (∑ i, a' i+b : ℝ≥0)).prod (ν.map shares) := by
    have hpb := isProbabilityMeasureBeta (NNReal.coe_pos.mpr h₀) (NNReal.coe_pos.mpr hβ)
    have hps : IsProbabilityMeasure (ν.map shares) := (Measure.isProbabilityMeasure_map_iff measurable_shares.aemeasurable).mpr inferInstance
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have hfs : Measurable fun q : ℝ × ((Fin K → ℝ) × ℝ) × ℝ => f (gammaShare (q.2.2,q.1),q.2.1) :=
      hf.comp ((measurable_gammaShare.comp (measurable_snd.snd.prodMk measurable_fst)).prodMk measurable_snd.fst)
    have h₂ (y : ℝ) : ∫⁻ p, f (gammaShare (total p,y),shares p) ∂ν = ∫⁻ q, f (gammaShare (q.2,y),q.1) ∂(ν.map shares).prod (gammaCell (∑ i, a' i+b)) := by
      have h₃ : Measurable fun q : ((Fin K → ℝ) × ℝ) × ℝ => f (gammaShare (q.2,y),q.1) := hfs.comp measurable_prodMk_left
      rw [← map_shares_eq a' b,lintegral_map h₃ (measurable_shares.prodMk measurable_total)]
    have hfsp : Measurable fun p : ℝ × (Fin K → ℝ) × ℝ => f (gammaShare (total p.2,p.1),shares p.2) := hf.comp hsp
    rw [lintegral_map hf hsp,lintegral_prod _ hfsp.aemeasurable]
    simp only [h₂]
    rw [lintegral_lintegral_swap hfs.aemeasurable]
    have h₃ : Measurable fun q : ((Fin K → ℝ) × ℝ) × ℝ => ∫⁻ y, f (gammaShare (q.2,y),q.1) ∂gammaCell (a 0) := by
      have h : Measurable fun q : (((Fin K → ℝ) × ℝ) × ℝ) × ℝ => f (gammaShare (q.1.2,q.2),q.1.1) := hfs.comp measurable_swap
      exact h.lintegral_prod_right'
    rw [lintegral_prod _ h₃.aemeasurable,lintegral_prod_symm _ hf.aemeasurable]
    refine lintegral_congr fun q => ?_
    have h₄ : Measurable fun v : ℝ => f (v,q) := hf.comp measurable_prodMk_right
    have h₅ : Measurable fun z : ℝ × ℝ => f (gammaShare z,q) := h₄.comp measurable_gammaShare
    rw [← map_gammaShare_eq_betaMeasure hβ h₀,lintegral_map h₄ measurable_gammaShare,
        lintegral_prod _ h₅.aemeasurable]
  change _ = ((betaMeasure (a 0) (∑ i, a' i+b : ℝ≥0)).prod (ν.map shares)).map prependStick
  rw [← h₁,Measure.map_map measurable_prependStick hsp,← hP,Measure.map_map measurable_shares he]
  refine Measure.map_congr ?_
  have hn := Measure.quasiMeasurePreserving_snd (μ := gammaCell (a 0)) (ν := ν) |>.ae (gammaBlock_nonneg a' b)
  have hz := Measure.quasiMeasurePreserving_snd (μ := gammaCell (a 0)) (ν := ν) |>.ae (gammaBlock_pos a' hb)
  have hy := Measure.quasiMeasurePreserving_fst (μ := gammaCell (a 0)) (ν := ν) |>.ae (gammaCell_support (a 0))
  filter_upwards [hn,hz,hy] with p hn hz hy
  exact shares_cons hy.1 (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => hn i) hz)

/-- Corollary G.5, p. 564, the direction from the breaks to the vector. Independent beta breaks give
the shares of independent gamma variables, which have a Dirichlet law by
`map_shares_eq_map_splitLast`. The converse is not stated. -/
theorem map_headSticks_eq_map_shares {K : ℕ} {a : Fin K → ℝ≥0} {b : ℝ≥0} (ha : ∀ i, 0 < a i)
    (hb : 0 < b) :
    (Measure.pi fun j => betaMeasure (a j) (∑ i ∈ Finset.Ioi j, a i+b : ℝ≥0)).map headSticks = (gammaBlock a b).map shares := by
  induction K with
  | zero =>
    have h₁ : ∀ᵐ p ∂gammaBlock a b, shares p = headSticks (K := 0) p.1 := by
      filter_upwards [gammaBlock_pos a hb] with p hp
      refine Prod.ext (Subsingleton.elim _ _) ?_
      simp [shares,headSticks,hp.ne']
    have h₂ : (gammaBlock a b).map Prod.fst = Measure.pi fun i => gammaCell (a i) := by
      unfold gammaBlock
      rw [Measure.map_fst_prod,measure_univ,one_smul]
    rw [Measure.map_congr h₁]
    change _ = (gammaBlock a b).map (headSticks ∘ Prod.fst)
    rw [← Measure.map_map measurable_headSticks measurable_fst,h₂]
    congr 1
    rw [Measure.pi_of_empty,Measure.pi_of_empty]
  | succ K ih =>
    have hp (j : Fin (K+1)) : IsProbabilityMeasure (betaMeasure (a j) (∑ i ∈ Finset.Ioi j, a i+b : ℝ≥0)) :=
      isProbabilityMeasureBeta (NNReal.coe_pos.mpr (ha j)) (NNReal.coe_pos.mpr (by positivity))
    have hcons := measurable_cons (K := K)
    have h₁ : (((betaMeasure (a 0) (∑ i ∈ Finset.Ioi (0 : Fin (K+1)), a i+b : ℝ≥0)).prod (Measure.pi fun j : Fin K => betaMeasure (a j.succ) (∑ i ∈ Finset.Ioi j.succ, a i+b : ℝ≥0))).map
        fun p => (Fin.cons p.1 p.2 : Fin (K+1) → ℝ)) = Measure.pi fun j => betaMeasure (a j) (∑ i ∈ Finset.Ioi j, a i+b : ℝ≥0) :=
      map_cons_fst_eq_pi fun j => betaMeasure (a j) (∑ i ∈ Finset.Ioi j, a i+b : ℝ≥0)
    have h₂ : ∑ i ∈ Finset.Ioi (0 : Fin (K+1)), a i = ∑ i : Fin K, a i.succ := by
      rw [Fin.Ioi_zero_eq_map,Finset.sum_map]
      rfl
    have h₃ (j : Fin K) : ∑ i ∈ Finset.Ioi j.succ, a i = ∑ i ∈ Finset.Ioi j, a i.succ := by
      rw [← Fin.map_succEmb_Ioi,Finset.sum_map]
      rfl
    have hp' (j : Fin K) : IsProbabilityMeasure (betaMeasure (a j.succ) (∑ i ∈ Finset.Ioi j, a i.succ+b : ℝ≥0)) := h₃ j ▸ hp j.succ
    have hp₀ : IsProbabilityMeasure (betaMeasure (a 0) (∑ i : Fin K, a i.succ+b : ℝ≥0)) := h₂ ▸ hp 0
    simp only [h₂,h₃] at h₁
    rw [← h₁,shares_succ (ha 0) hb,← ih fun i => ha i.succ,Measure.map_map measurable_headSticks hcons]
    have h₄ := Measure.map_prod_map (betaMeasure (a 0) (∑ i : Fin K, a i.succ+b : ℝ≥0)) (Measure.pi fun j : Fin K => betaMeasure (a j.succ) (∑ i ∈ Finset.Ioi j, a i.succ+b : ℝ≥0)) measurable_id measurable_headSticks
    rw [Measure.map_id] at h₄
    rw [h₄,Measure.map_map measurable_prependStick (measurable_id.prodMap measurable_headSticks)]
    exact congrArg (fun f => Measure.map f _) (funext fun p => headSticks_cons p.1 p.2)

/-- Proposition G.3, p. 563, for the first cells and the last cell. The first shares are a beta multiple of an independent Dirichlet vector, and the last share is one minus the beta variable. -/
theorem map_shares_eq_map_snd {a : Fin K → ℝ≥0} {b : ℝ≥0} (ha : 0 < ∑ i, a i) (hb : 0 < b) :
    (gammaBlock a b).map shares = ((dirichletLaw a).prod (betaMeasure (∑ i, a i : ℝ≥0) b)).map fun p => (fun j => p.2*p.1 j,1-p.2) := by
  let P := Measure.pi fun i => gammaCell (a i)
  have hsum : Measurable fun y : Fin K → ℝ => ∑ i, y i := by fun_prop
  have hi :=
      (indepFun_proportions a).map_prod_eq_prod_map_map measurable_proportions.aemeasurable
        hsum.aemeasurable
  rw [map_sum_eq_gammaCell] at hi
  have hg : Measurable fun q : ℝ × ℝ => gammaShare (q.2,q.1) := measurable_gammaShare.comp (measurable_snd.prodMk measurable_fst)
  have hβ : ((gammaCell (∑ i, a i)).prod (gammaCell b)).map (fun q => gammaShare (q.2,q.1)) = betaMeasure (∑ i, a i : ℝ≥0) b := by
    rw [← map_gammaShare_eq_betaMeasure hb ha,← Measure.prod_swap,
        Measure.map_map hg measurable_swap]
    rfl
  have hm : Measurable fun p : (Fin K → ℝ) × ℝ => ((fun j => p.2*p.1 j,1-p.2) : (Fin K → ℝ) × ℝ) :=
    (Measurable.of_eval fun j => by fun_prop).prodMk (by fun_prop)
  have hf : Measurable fun p : (Fin K → ℝ) × ℝ => (proportions p.1,∑ i, p.1 i) := (measurable_proportions.prodMk hsum).comp measurable_fst
  have hq : Measurable fun p : (Fin K → ℝ) × ℝ => (proportions p.1,gammaShare (p.2,∑ i, p.1 i)) :=
    hf.fst.prodMk (measurable_gammaShare.comp (measurable_snd.prodMk (hsum.comp measurable_fst)))
  have h₁ : (gammaBlock a b).map (fun p => (proportions p.1,gammaShare (p.2,∑ i, p.1 i))) = (dirichletLaw a).prod (betaMeasure (∑ i, a i : ℝ≥0) b) := by
    have h₂ : (gammaBlock a b).map (Prod.map (fun y => (proportions y,∑ i, y i)) id) = ((dirichletLaw a).prod (gammaCell (∑ i, a i))).prod (gammaCell b) := by
      unfold gammaBlock
      rw [← Measure.map_prod_map _ _ (measurable_proportions.prodMk hsum) measurable_id,hi,Measure.map_id]
      rfl
    have h₃ := Measure.map_prod_map (dirichletLaw a) ((gammaCell (∑ i, a i)).prod (gammaCell b)) measurable_id hg
    rw [Measure.map_id,hβ] at h₃
    rw [h₃,← Measure.prodAssoc_prod,← h₂,Measure.map_map (MeasurableEquiv.measurable _) ((measurable_proportions.prodMk hsum).prodMap measurable_id),
      Measure.map_map (measurable_id.prodMap hg) ((MeasurableEquiv.measurable _).comp ((measurable_proportions.prodMk hsum).prodMap measurable_id))]
    rfl
  rw [← h₁,Measure.map_map hm hq]
  refine Measure.map_congr ?_
  have hs : ∀ᵐ p ∂gammaBlock a b, 0 < ∑ i, p.1 i := by
    refine Measure.quasiMeasurePreserving_fst.ae (p := fun y : Fin K → ℝ => 0 < ∑ i, y i) ?_
    have h : ∀ᵐ t ∂P.map (fun y => ∑ i, y i), 0 < t := by
      rw [map_sum_eq_gammaCell]
      exact (gammaCell_support _).mono fun _ h => h.2.mpr ha
    exact ae_of_ae_map hsum.aemeasurable h
  filter_upwards [hs,gammaBlock_pos a hb] with p hp hz
  have h₂ : p.2+∑ i, p.1 i ≠ 0 := by positivity
  refine Prod.ext (funext fun j => ?_) ?_
  · simp only [shares,Function.comp_apply,gammaShare,proportions]
    rw [add_comm (∑ i, p.1 i)]
    field_simp
  · simp only [shares,Function.comp_apply,gammaShare]
    rw [add_comm (∑ i, p.1 i)]
    field_simp
    ring

end NonparametricBayes.HeadSticks
