/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ArgmaxCurrentStatusRate
import NonparametricBayes.Survival.CoxMoments
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # The averages over the risk sets of the Cox model
The averages over the risk sets with a bounded weight differ from their means by a term of the order 1/√n, uniformly in time. The constant does not depend on the law of the data. Hence the averages of the data are close to M₀, M₁, and M₂ in Ning and Castillo, arXiv:2205.12489v3, (3)–(5), pp. 7 and 8 of the PDF, uniformly in the time and the directions.
-/
open MeasureTheory Set EmpiricalProcess EmpiricalProcess.MonotoneDensity EmpiricalProcess.CurrentStatus
open scoped ENNReal
noncomputable section
namespace NonparametricBayes.CoxRisk

section weights
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {T w : Ω → ℝ} {a b B : ℝ} {n : ℕ}

/-- The class of weighted indicators of the events at risk, in the form of the bound for half-lines. -/
def weightClass (T w : Ω → ℝ) (a b : ℝ) : Set (Ω → ℝ) := (fun s z => w z*(halfLine s (-T z)-halfLine (-b-1) (-T z))) '' Icc (-b-1-(b-a+1)) (-b-1+(b-a+1))

/-- The constant of the bound. -/
def weightConstant : ℝ := 195*(∫⁻ u in Ioc (0 : ℝ) 1, entropyIntegrand ((((⌊8/u^2⌋₊+1)^2 : ℕ) : ℕ∞))).toReal

theorem weightConstant_nonneg : 0 ≤ weightConstant := mul_nonneg (by norm_num) ENNReal.toReal_nonneg

theorem halfLine_neg (x y : ℝ) : halfLine (-x) (-y) = if x ≤ y then 1 else 0 := by
  by_cases h : x ≤ y
  · simp [halfLine,h]
  · simp [halfLine,h]

theorem outerLIntegral_pi_le_ofReal_weightConstant (hT : Measurable T) (hw : Measurable w)
    (hB : 0 < B) (hwB : ∀ z, |w z| ≤ B) (hab : a ≤ b) (hn : 0 < n) :
      outerLIntegral (Measure.pi fun _ : Fin n => P) (empProcSup P (weightClass T w a b)) ≤
        ENNReal.ofReal (B*weightConstant) := by
  have hv : 0 < b-a+1 := by linarith
  have h := outerLIntegral_empProcSup_weight_halfLine_le (Q := P) (T := fun z => -T z) hT.neg hw hB hwB (t := -b-1) (C := (b-a+1)⁻¹) (v := b-a+1) (inv_pos.mpr hv) hv (by
    rw [inv_mul_cancel₀ hv.ne']
    exact measureReal_le_one) hn (S := weightClass T w a b) subset_rfl
  refine h.trans_eq (congrArg ENNReal.ofReal ?_)
  rw [weightConstant]
  have e : √(b-a+1)⁻¹*√(b-a+1) = 1 := by rw [Real.sqrt_inv,inv_mul_cancel₀ (Real.sqrt_pos.mpr hv).ne']
  linear_combination 195*B*(∫⁻ u in Ioc (0 : ℝ) 1, entropyIntegrand ((((⌊8/u^2⌋₊+1)^2 : ℕ) : ℕ∞))).toReal*e

/-- The error of the weighted average over the observations at risk. -/
def riskError (P : Measure Ω) (T w : Ω → ℝ) (d : Fin n → Ω) (x : ℝ) : ℝ := (∑ i, if x ≤ T (d i) then w (d i) else 0)/n-∫ z, (if x ≤ T z then w z else 0) ∂P

omit [IsProbabilityMeasure P] in
/-- For data with all times in [a,b], the error is a value of the empirical process. -/
theorem error_le (hP : ∀ᵐ z ∂P, T z ∈ Icc a b) {d : Fin n → Ω} (hd : ∀ i, T (d i) ∈ Icc a b) {x : ℝ} (hx : x ∈ Icc a b) : ENNReal.ofReal (√(n : ℝ)*|riskError P T w d x|) ≤ empProcSup P (weightClass T w a b) d := by
  obtain ⟨ha,hb⟩ := hx
  let f : Ω → ℝ := fun z => w z*(halfLine (-x) (-T z)-halfLine (-b-1) (-T z))
  have hf : f ∈ weightClass T w a b := ⟨-x,⟨by linarith,by linarith⟩,rfl⟩
  have e {z : Ω} (hz : T z ∈ Icc a b) : f z = if x ≤ T z then w z else 0 := by
    have h₁ : -b-1 = -(b+1) := by ring
    change w z*(halfLine (-x) (-T z)-halfLine (-b-1) (-T z)) = _
    rw [h₁,halfLine_neg,halfLine_neg,ite_eq_right (c := b+1 ≤ T z) (by linarith [hz.2]),sub_zero,mul_ite,mul_one,mul_zero]
  have h₁ : ∫ z, f z ∂P = ∫ z, (if x ≤ T z then w z else 0) ∂P := integral_congr_ae (hP.mono fun z hz => e hz)
  have h₂ : empProc P f d = √(n : ℝ)*riskError P T w d x := by
    rw [empProc_eq_sqrt_mul,h₁]
    simp only [e (hd _),riskError]
    ring
  have h₃ : √(n : ℝ)*|riskError P T w d x| = |empProc P f d| := by rw [h₂,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [h₃]
  exact le_iSup₂ (f := fun g (_ : g ∈ weightClass T w a b) => ENNReal.ofReal |empProc P g d|) f hf

/-- The largest error is of the order 1/√n in probability. The left side is an outer probability. -/
theorem weight_le (hT : Measurable T) (hw : Measurable w) (hB : 0 < B) (hwB : ∀ z, |w z| ≤ B)
    (hab : a ≤ b) (hP : ∀ᵐ z ∂P, T z ∈ Icc a b) (hn : 0 < n) {r : ℝ} (hr : 0 < r) :
    (Measure.pi fun _ : Fin n => P) {d | ∃ x ∈ Icc a b, r < √(n : ℝ)*|riskError P T w d x|} ≤ ENNReal.ofReal (B*weightConstant/r) := by
  let μ : Measure (Fin n → Ω) := Measure.pi fun _ : Fin n => P
  let U := measurableCover μ (empProcSup P (weightClass T w a b))
  have hU : Measurable U := measurable_measurableCover _ _
  have h₁ : ∀ᵐ d ∂μ, ∀ i, T (d i) ∈ Icc a b := ae_all_iff.mpr fun i => (measurePreserving_eval (fun _ : Fin n => P) i).quasiMeasurePreserving.ae hP
  have h₂ : μ {d | ∃ x ∈ Icc a b, r < √(n : ℝ)*|riskError P T w d x|} ≤ μ {d | ENNReal.ofReal r ≤ U d} := by
    refine measure_mono_ae (h₁.mono fun d hd => ?_)
    rintro ⟨x,hx,hx'⟩
    exact (ENNReal.ofReal_le_ofReal hx'.le).trans ((error_le hP hd hx).trans (le_measurableCover μ _ d))
  have h₃ : ∫⁻ d, U d ∂μ ≤ ENNReal.ofReal (B*weightConstant) := by
    rw [← outerLIntegral_eq_lintegral_measurableCover]
    exact outerLIntegral_pi_le_ofReal_weightConstant hT hw hB hwB hab hn
  refine h₂.trans ((meas_ge_le_lintegral_div hU.aemeasurable (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top).trans ?_)
  rw [ENNReal.ofReal_div_of_pos hr]
  exact ENNReal.div_le_div_right h₃ _

end weights
section close
open CoxExpansion CoxPairing CoxScore CoxMoments
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {n : ℕ} {P : Measure (ℝ × Bool × V)} [IsProbabilityMeasure P] {θ₀ : V} {c D ρ : ℝ}

/-- The error of the average with a weight. -/
def gapRisk (P : Measure (ℝ × Bool × V)) (q : V → ℝ) (d : Fin n → ℝ × Bool × V) (x : ℝ) : ℝ := weightedRisk d q x-meanRisk P q x

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
theorem gapRisk_sum {ι : Type*} [Fintype ι] {q : ι → V → ℝ} (hq : ∀ i, Measurable (q i)) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ i, ∀ᵐ z ∂P, |q i z.2.2| ≤ C) (r : ι → ℝ) (d : Fin n → ℝ × Bool × V) (x : ℝ) :
    gapRisk P (fun z => ∑ i, r i*q i z) d x = ∑ i, r i*gapRisk P (q i) d x := by
  have e₁ : weightedRisk d (fun z => ∑ i, r i*q i z) x = ∑ i, r i*weightedRisk d (q i) x := by
    simp only [weightedRisk,mul_div_assoc']
    rw [← Finset.sum_div]
    congr 1
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  have e₂ : meanRisk P (fun z => ∑ i, r i*q i z) x = ∑ i, r i*meanRisk P (q i) x := by
    simp only [meanRisk,← integral_const_mul]
    rw [← integral_finsetSum _ fun i _ => (integrable_atRisk (hq i) hC (hb i) x).const_mul (r i)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    change (if x ≤ z.1 then ∑ i, r i*q i z.2.2 else 0) = ∑ i, r i*(if x ≤ z.1 then q i z.2.2 else 0)
    split_ifs <;> simp
  rw [gapRisk,e₁,e₂,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => (mul_sub _ _ _).symm

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- The error of the average with a weight at all times, for typical data. -/
theorem gap_le (h : Design P c D ρ) (hn : 0 < n) {q : V → ℝ} (hq : Measurable q) {B : ℝ}
    (hB : 0 < B) (hb : ∀ z, ‖z‖ ≤ c → |q z| ≤ B) {r : ℝ} (hr : 0 < r) :
    (Measure.pi fun _ : Fin n => P) {d | ∃ x, r < √(n : ℝ)*|gapRisk P q d x|} ≤ ENNReal.ofReal (B*weightConstant/r) := by
  let w : ℝ × Bool × V → ℝ := fun z => if ‖z.2.2‖ ≤ c then q z.2.2 else 0
  have mz : Measurable fun z : ℝ × Bool × V => z.2.2 := measurable_snd.comp measurable_snd
  have mw : Measurable w := Measurable.ite (measurableSet_le mz.norm measurable_const) (hq.comp mz) measurable_const
  have bw (z : ℝ × Bool × V) : |w z| ≤ B := by
    by_cases hz : ‖z.2.2‖ ≤ c
    · rw [show w z = q z.2.2 from ite_eq_left hz]
      exact hb _ hz
    · rw [show w z = 0 from ite_eq_right hz,abs_zero]
      exact hB.le
  have k :=
      weight_le (P := P) (T := fun z => z.1) (w := w) (n := n) measurable_fst mw hB bw zero_le_one
        h.support hn hr
  refine le_trans (measure_mono_ae ?_) k
  have g₁ : ∀ᵐ d ∂Measure.pi (fun _ : Fin n => P), ∀ i, (d i).1 ∈ Icc (0 : ℝ) 1 ∧ ‖(d i).2.2‖ ≤ c := ae_all_iff.mpr fun i => (measurePreserving_eval (fun _ : Fin n => P) i).quasiMeasurePreserving.ae (h.support.and h.covariate)
  filter_upwards [g₁] with d hd
  rintro ⟨x,hx⟩
  -- the error with the truncated weight
  have e (y : ℝ) : riskError P (fun z => z.1) w d y = gapRisk P q d y := by
    have e₁ : ∀ i, (if y ≤ (d i).1 then w (d i) else 0) = if y ≤ (d i).1 then q (d i).2.2 else 0 := fun i => by rw [show w (d i) = q (d i).2.2 from ite_eq_left (hd i).2]
    have e₂ : ∫ z, (if y ≤ z.1 then w z else 0) ∂P = meanRisk P q y := integral_congr_ae (h.covariate.mono fun z hz => by
      change (if y ≤ z.1 then w z else 0) = if y ≤ z.1 then q z.2.2 else 0
      rw [show w z = q z.2.2 from ite_eq_left hz])
    rw [riskError,e₂,gapRisk,weightedRisk]
    simp only [e₁]
  rcases lt_or_ge x 0 with h₀ | h₀
  · refine ⟨0,⟨le_rfl,zero_le_one⟩,?_⟩
    have e₁ : gapRisk P q d x = gapRisk P q d 0 := by
      have a₁ : weightedRisk d q x = weightedRisk d q 0 := by
        rw [weightedRisk,weightedRisk]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by rw [ite_eq_left (hd i).1.1,ite_eq_left (h₀.le.trans (hd i).1.1)]
      have a₂ : meanRisk P q x = meanRisk P q 0 := integral_congr_ae (h.support.mono fun z hz => by
        change (if x ≤ z.1 then q z.2.2 else 0) = if 0 ≤ z.1 then q z.2.2 else 0
        rw [ite_eq_left hz.1,ite_eq_left (h₀.le.trans hz.1)])
      rw [gapRisk,gapRisk,a₁,a₂]
    rw [e,← e₁]
    exact hx
  rcases lt_or_ge 1 x with h₁ | h₁
  · exfalso
    have a₁ : weightedRisk d q x = 0 := by
      rw [weightedRisk,Finset.sum_eq_zero fun i _ => ite_eq_right (not_le.mpr ((hd i).1.2.trans_lt h₁)),zero_div]
    have a₂ : meanRisk P q x = 0 := by
      refine (integral_congr_ae (h.support.mono fun z hz => ?_)).trans (integral_zero _ _)
      change (if x ≤ z.1 then q z.2.2 else 0) = 0
      exact ite_eq_right (not_le.mpr (hz.2.trans_lt h₁))
    rw [gapRisk,a₁,a₂,sub_zero,abs_zero,mul_zero] at hx
    exact absurd hx (not_lt.mpr hr.le)
  · refine ⟨x,⟨h₀,h₁⟩,?_⟩
    rw [e]
    exact hx

/-- The coordinates of a covariate, and the constant one. -/
def coordinate (o : Option (Fin (Module.finrank ℝ V))) (z : V) : ℝ := o.elim 1 fun i => inner ℝ (stdOrthonormalBasis ℝ V i) z

/-- The weights for the averages. -/
def weightAt (θ₀ : V) (o : Option (Fin (Module.finrank ℝ V)) × Option (Fin (Module.finrank ℝ V))) (z : V) : ℝ := link θ₀ z*(coordinate o.1 z*coordinate o.2 z)

omit [MeasurableSpace V] [BorelSpace V] in
theorem coordinate_le (hc : 0 ≤ c) (o : Option (Fin (Module.finrank ℝ V))) {z : V} (hz : ‖z‖ ≤ c) : |coordinate o z| ≤ 1+c := by
  cases o with
  | none =>
    change |(1 : ℝ)| ≤ 1+c
    rw [abs_one]
    linarith
  | some i =>
    refine (abs_real_inner_le_norm (stdOrthonormalBasis ℝ V i) z).trans ?_
    rw [(stdOrthonormalBasis ℝ V).orthonormal.1 i,one_mul]
    linarith

theorem measurable_coordinate (o : Option (Fin (Module.finrank ℝ V))) : Measurable (coordinate (V := V) o) := by
  cases o with
  | none => exact measurable_const
  | some i => exact measurable_covariate _

theorem measurable_weightAt (o : Option (Fin (Module.finrank ℝ V)) × Option (Fin (Module.finrank ℝ V))) : Measurable (weightAt θ₀ o) := (measurable_link θ₀).mul ((measurable_coordinate o.1).mul (measurable_coordinate o.2))

omit [MeasurableSpace V] [BorelSpace V] in
theorem weightAt_le (hc : 0 ≤ c) (o : Option (Fin (Module.finrank ℝ V)) × Option (Fin (Module.finrank ℝ V))) {z : V} (hz : ‖z‖ ≤ c) : |weightAt θ₀ o z| ≤ momentBound θ₀ c := by
  rw [weightAt,abs_mul,abs_of_pos (link_pos _ _),abs_mul,momentBound,sq]
  exact mul_le_mul (link_le hz θ₀) (mul_le_mul (coordinate_le hc o.1 hz) (coordinate_le hc o.2 hz) (abs_nonneg _) (by linarith)) (by positivity) (Real.exp_nonneg _)

/-- The bound for the averages of all directions from the bounds for the weights. -/
theorem close_of_weights (h : Design P c D ρ) {d : Fin n → ℝ × Bool × V} {r : ℝ} (hr : 0 ≤ r) (hd : ∀ o x, √(n : ℝ)*|gapRisk P (weightAt θ₀ o) d x| ≤ r) : Close θ₀ d (population θ₀ P) ((1+Module.finrank ℝ V : ℝ)^2*r) := by
  let b := stdOrthonormalBasis ℝ V
  have hc := h.bound_nonneg
  have hp : (0 : ℝ) ≤ Module.finrank ℝ V := Nat.cast_nonneg _
  have hs := Real.sqrt_nonneg (n : ℝ)
  have hK := (momentBound_le (θ₀ := θ₀) hc).1
  have wb (o : Option (Fin (Module.finrank ℝ V)) × Option (Fin (Module.finrank ℝ V))) : ∀ᵐ z ∂P, |weightAt θ₀ o z.2.2| ≤ momentBound θ₀ c := h.covariate.mono fun z hz => weightAt_le hc o hz
  have hv (v : V) (i : Fin (Module.finrank ℝ V)) : |inner ℝ v (b i)| ≤ ‖v‖ := by
    have := abs_real_inner_le_norm v (b i)
    rwa [b.orthonormal.1 i,mul_one] at this
  have expand (v z : V) : inner ℝ v z = ∑ i, inner ℝ v (b i)*inner ℝ (b i) z := (b.sum_inner_mul_inner v z).symm
  -- a bound for sums of the errors
  have total {ι : Type} [Fintype ι] (s : ι → ℝ) {C : ℝ} (hs₁ : ∀ i, |s i| ≤ C) (o : ι → Option (Fin (Module.finrank ℝ V)) × Option (Fin (Module.finrank ℝ V))) (x : ℝ) : √(n : ℝ)*|∑ i, s i*gapRisk P (weightAt θ₀ (o i)) d x| ≤ Fintype.card ι*(C*r) := by
    have h₁ : √(n : ℝ)*|∑ i, s i*gapRisk P (weightAt θ₀ (o i)) d x| ≤ ∑ i, abs (s i)*(√(n : ℝ)*abs (gapRisk P (weightAt θ₀ (o i)) d x)) := by
      refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hs).trans (le_of_eq ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [abs_mul]
      ring
    refine h₁.trans ((Finset.sum_le_sum fun i _ => mul_le_mul (hs₁ i) (hd (o i) x) (mul_nonneg hs (abs_nonneg _)) ((abs_nonneg _).trans (hs₁ i))).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  refine ⟨fun x => ?_,fun v x => ?_,fun u v x => ?_⟩
  · have e : gapRisk P (weightAt θ₀ (none,none)) d x = (sample θ₀ d).zero x-(population θ₀ P).zero x := by
      have : weightAt θ₀ ((none,none) : Option (Fin (Module.finrank ℝ V)) × Option (Fin (Module.finrank ℝ V))) = link θ₀ := by
        funext z
        change link θ₀ z*((1 : ℝ)*1) = link θ₀ z
        rw [one_mul,mul_one]
      rw [this]
      rfl
    rw [← e]
    exact (hd _ x).trans (le_mul_of_one_le_left hr (one_le_pow₀ (by linarith)))
  · have e : (sample θ₀ d).one v x-(population θ₀ P).one v x = ∑ i, inner ℝ v (b i)*gapRisk P (weightAt θ₀ (some i,none)) d x := by
      rw [← gapRisk_sum (fun i => measurable_weightAt _) hK (fun i => wb _)]
      change gapRisk P (fun z => link θ₀ z*inner ℝ v z) d x = _
      congr 1
      funext z
      rw [expand v z,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change link θ₀ z*(inner ℝ v (b i)*inner ℝ (b i) z) = inner ℝ v (b i)*(link θ₀ z*(inner ℝ (b i) z*1))
      ring
    rw [e]
    refine (total (fun i => inner ℝ v (b i)) (hv v) (fun i => (some i,none)) x).trans ?_
    rw [Fintype.card_fin]
    have : 0 ≤ ‖v‖*r := mul_nonneg (norm_nonneg v) hr
    nlinarith [mul_nonneg hp this,mul_nonneg (sq_nonneg (Module.finrank ℝ V : ℝ)) this]
  · have e : (sample θ₀ d).two u v x-(population θ₀ P).two u v x = ∑ i : Fin (Module.finrank ℝ V) × Fin (Module.finrank ℝ V), (inner ℝ u (b i.1)*inner ℝ v (b i.2))*gapRisk P (weightAt θ₀ (some i.1,some i.2)) d x := by
      rw [← gapRisk_sum (fun i => measurable_weightAt _) hK (fun i => wb _)]
      change gapRisk P (fun z => link θ₀ z*(inner ℝ u z*inner ℝ v z)) d x = _
      congr 1
      funext z
      rw [expand u z,expand v z,Finset.sum_mul_sum,← Fintype.sum_prod_type',Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change link θ₀ z*(inner ℝ u (b i.1)*inner ℝ (b i.1) z*(inner ℝ v (b i.2)*inner ℝ (b i.2) z)) = inner ℝ u (b i.1)*inner ℝ v (b i.2)*(link θ₀ z*(inner ℝ (b i.1) z*inner ℝ (b i.2) z))
      ring
    rw [e]
    refine (total (fun i : Fin (Module.finrank ℝ V) × Fin (Module.finrank ℝ V) => inner ℝ u (b i.1)*inner ℝ v (b i.2)) (C := ‖u‖*‖v‖) (fun i => ?_) (fun i => (some i.1,some i.2)) x).trans ?_
    · rw [abs_mul]
      exact mul_le_mul (hv u _) (hv v _) (abs_nonneg _) (norm_nonneg u)
    · rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
      have : 0 ≤ ‖u‖*‖v‖*r := by positivity
      nlinarith [mul_nonneg hp this]

/-- The averages of the data are close to their means, with a probability bound that does not depend on n. -/
theorem close_le (h : Design P c D ρ) (θ₀ : V) (hn : 0 < n) {r : ℝ} (hr : 0 < r) :
    (Measure.pi fun _ : Fin n => P) {d | ¬ Close θ₀ d (population θ₀ P) ((1+Module.finrank ℝ V : ℝ)^2*r)} ≤ Fintype.card (Option (Fin (Module.finrank ℝ V)) × Option (Fin (Module.finrank ℝ V)))*ENNReal.ofReal (momentBound θ₀ c*weightConstant/r) := by
  have hc := h.bound_nonneg
  have hK : 0 < momentBound θ₀ c := by
    unfold momentBound
    positivity
  refine (measure_mono (t := ⋃ o, {d | ∃ x, r < √(n : ℝ)*|gapRisk P (weightAt θ₀ o) d x|}) fun d hd => ?_).trans ((measure_iUnion_le _).trans ?_)
  · by_contra h'
    refine hd (close_of_weights h hr.le fun o x => ?_)
    by_contra h''
    exact h' (mem_iUnion.mpr ⟨o,x,not_le.mp h''⟩)
  · rw [tsum_fintype]
    refine (Finset.sum_le_sum fun o _ => gap_le h hn (measurable_weightAt o) hK
        (fun z hz => weightAt_le hc o hz) hr).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

end close
end NonparametricBayes.CoxRisk
