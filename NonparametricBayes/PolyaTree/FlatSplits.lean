/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.HaarLevelError

/-! # Splits with weight one, and empirical Haar coefficients
Castillo and Mismer, arXiv:1911.12106v2, Theorem 5 and proof of Theorem 3, pp. 21–24 of the PDF. At a level with weight one the posterior of a split is a beta law. Its deviations from the true split have Gaussian tails without a factor that grows with the sample size. The same holds for the empirical Haar coefficients.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal unitInterval Topology
namespace NonparametricBayes

variable {P : Measure (ℕ → Bool)} [IsProbabilityMeasure P] {α c C : ℝ} {n : ℕ}

theorem event_count_measurable {E : Set (ℕ → Bool)} (hE : MeasurableSet E) :
    Measurable (eventCount (n := n) E) :=
  Finset.measurable_sum _ fun i _ => (measurable_one.indicator hE).comp (measurable_pi_apply i)

/-- The count of a cell is close to its mean. -/
theorem RegularPathTruth.visits_tail_le (h : RegularPathTruth P α c C) (hC : 0 < C) (hn : 0 < n)
    (l : List Bool) {k : ℕ}
    (hk : k ≤ l.length) {x H : ℝ} (hx : 0 < x) (hH : 0 < H) (h₁ : H*√(2^k*x/n) ≤ 1) :
    (sampleLaw P n).real {y | C*n/2^k*(H*√(2^k*x/n)) ≤ |visits y l-n*binaryMass P l|} ≤ 2*exp (-(C*H^2*x/8)) := by
  have hn₀ : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have h2 : (0:ℝ) < 2^k := by positivity
  let e := √(2^k*x/n)
  have he : 0 < e := sqrt_pos.mpr (by positivity)
  have hA : C*n/2^k*(H*e)^2/8 = C*H^2*x/8 := by
    rw [mul_pow,show e^2 = 2^k*x/n from sq_sqrt (by positivity)]
    field_simp
  rw [← hA,← neg_div]
  refine event_count_deviation_le (measurableSet_binaryCell l) ?_ (mul_pos hH he) h₁
  have h₂ : binaryMass P l*2^k ≤ C :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hk) measureReal_nonneg).trans (h l).1.2
  have h₃ := (le_div_iff₀ h2).mpr h₂
  calc n*binaryMass P l ≤ n*(C/2^k) := mul_le_mul_of_nonneg_left h₃ hn₀.le
    _ = _ := by ring

/-- The empirical Haar coefficients have Gaussian tails when scaled by the square root of the sample size. -/
theorem RegularPathTruth.empirical_tail_le (h : RegularPathTruth P α c C) (hC : 0 < C) (hn : 0 < n)
    (l : List Bool)
    {x H : ℝ} (hx : 0 < x) (hH : 0 < H) (h₁ : H*√(2^l.length*x/n) ≤ 1) :
    (sampleLaw P n).real {y | 2*C*H*√x < √n*|empiricalHaar y l-haarMass (binaryMass P) l|} ≤ 4*exp (-(C*H^2*x/8)) := by
  have hn₀ : (0:ℝ) < n := Nat.cast_pos.mpr hn
  let k := l.length
  let e := √(2^k*x/n)
  let B := fun b : Bool => {y : TreeData n | C*n/2^k*(H*e) ≤ |visits y (b::l)-n*binaryMass P (b::l)|}
  have hB (b : Bool) : (sampleLaw P n).real (B b) ≤ 2*exp (-(C*H^2*x/8)) :=
    h.visits_tail_le hC hn (b::l) (by simp [k]) hx hH h₁
  refine (measureReal_mono (s₂ := B false ∪ B true) ?_ (by finiteness)).trans ((measureReal_union_le _ _).trans ?_)
  · intro y hy
    by_contra hh
    rw [Set.mem_union,not_or] at hh
    have hh₁ (b : Bool) (hb : y ∉ B b) : |visits y (b::l)-n*binaryMass P (b::l)| ≤ C*n/2^k*(H*e) := (not_le.mp hb).le
    have h₂ := hh₁ false hh.1
    have h₃ := hh₁ true hh.2
    have hy₁ : 2*C*H*√x < √n*|empiricalHaar y l-haarMass (binaryMass P) l| := hy
    refine absurd hy₁ (not_lt.mpr ?_)
    have h₄ : empiricalHaar y l-haarMass (binaryMass P) l = (√2)^k/n*
        ((visits y (false::l)-n*binaryMass P (false::l))-(visits y (true::l)-n*binaryMass P (true::l))) := by
      simp only [empiricalHaar,haarMass,k]
      field_simp
      ring
    have h₅ := (abs_sub (visits y (false::l)-n*binaryMass P (false::l)) (visits y (true::l)-n*binaryMass P (true::l))).trans
      (add_le_add h₂ h₃)
    rw [h₄,abs_mul,abs_of_pos (by positivity : 0 < (√2:ℝ)^k/n)]
    have hs : (√2)^k*(√2)^k = 2^k := by rw [← mul_pow,mul_self_sqrt two_pos.le]
    have hs₀ : 0 < (√2:ℝ)^k := by positivity
    have hr : √(n:ℝ)*√n = n := mul_self_sqrt hn₀.le
    have hr₀ : 0 < √(n:ℝ) := sqrt_pos.mpr hn₀
    have he : e = (√2)^k*√x/√n := by
      simp only [e]
      rw [sqrt_div (by positivity),sqrt_mul (by positivity)]
      congr 2
      rw [← hs,sqrt_mul_self hs₀.le]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₅ (by positivity)) hr₀.le).trans_eq ?_
    rw [he,← hs]
    field_simp
    ring
  · linarith [hB false,hB true]

/-- Outside a small event, the empirical split at a cell is accurate and the cell is not empty. -/
theorem RegularPathTruth.exists_count_event (h : RegularPathTruth P α c C) (hc : 0 < c) (hn : 0 < n)
    (l : List Bool)
    {x H : ℝ} (hx : 0 < x) (hH : 0 < H) (h₁ : H*√(2^l.length*x/n) ≤ 1) (h₂ : 4*C*H/c*√(2^l.length*x/n) ≤ 1/2) :
    ∃ B : Set (TreeData n), MeasurableSet B ∧ (sampleLaw P n).real B ≤ 4*exp (-(C*H^2*x/8)) ∧ ∀ y ∉ B,
      c/2*(n/2^l.length) ≤ visits y l ∧
        |visits y (false::l)/visits y l-binaryTransition P l| ≤ 4*C*H/c*√(2^l.length*x/n) := by
  obtain ⟨⟨h₃,h₄⟩,_⟩ := h l
  obtain ⟨_,ht,h₅,_⟩ := (binaryFlow_binaryMass P).2 l
  have hC : 0 < C := hc.trans_le (h₃.trans h₄)
  have hn₀ : (0:ℝ) < n := Nat.cast_pos.mpr hn
  let k := l.length
  have h2 : (0:ℝ) < 2^k := by positivity
  let e := √(2^k*x/n)
  let d := C*n/2^k*(H*e)
  let B := fun j : List Bool => {y : TreeData n | d ≤ |visits y j-n*binaryMass P j|}
  have hm (j : List Bool) : MeasurableSet (B j) :=
    measurableSet_le measurable_const ((event_count_measurable (measurableSet_binaryCell j)).sub_const _).norm
  refine ⟨B l ∪ B (false::l),(hm _).union (hm _),?_,fun y hy => ?_⟩
  · have h₆ := h.visits_tail_le hC hn l le_rfl hx hH h₁
    have h₇ := h.visits_tail_le hC hn (false::l) (by simp : l.length ≤ (false::l).length) hx hH h₁
    exact (measureReal_union_le _ _).trans (by linarith)
  rw [Set.mem_union,not_or] at hy
  let p := binaryMass P l
  let t := binaryTransition P l
  let m := visits y l
  have h₆ : |m-n*p| < d := not_le.mp hy.1
  have h₇ : |visits y (false::l)-n*(p*t)| < d := by
    rw [← h₅]
    exact not_le.mp hy.2
  have hd : d = n/2^k*(C*(H*e)) := by simp only [d]; ring
  have h₈ : C*(H*e) ≤ c/2 := by
    have h₉ : 4*C*H/c*e = 4*(C*(H*e))/c := by ring
    have h₁₀ : 4*(C*(H*e))/c ≤ 1/2 := by rw [← h₉]; exact h₂
    rw [div_le_iff₀ hc] at h₁₀
    linarith [mul_pos hC (mul_pos hH (sqrt_pos.mpr (by positivity : 0 < 2^k*x/n)))]
  have hm₁ : c/2*(n/2^k) ≤ m := by
    have h₉ : n/2^k*(C*(H*e)) ≤ n/2^k*(c/2) := mul_le_mul_of_nonneg_left h₈ (by positivity)
    have h₁₀ : n*(c/2^k) ≤ n*p := mul_le_mul_of_nonneg_left ((div_le_iff₀ h2).mpr h₃) hn₀.le
    have h₁₁ : n*(c/2^k) = n/2^k*c := by ring
    linarith [(abs_lt.mp h₆).1]
  refine ⟨hm₁,?_⟩
  have hm₀ : 0 < m := lt_of_lt_of_le (by positivity) hm₁
  have h₉ : visits y (false::l)/m-t = ((visits y (false::l)-n*(p*t))-t*(m-n*p))/m := by field_simp; ring
  change |visits y (false::l)/m-t| ≤ 4*C*H/c*e
  rw [h₉,abs_div,abs_of_pos hm₀,div_le_iff₀ hm₀]
  have h₁₀ : |t*(m-n*p)| ≤ d := by
    rw [abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans h₆.le
  refine ((abs_sub _ _).trans (add_le_add h₇.le h₁₀)).trans ?_
  calc _ = 4*C*H/c*e*(c/2*(n/2^k)) := by rw [hd]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm₁ (by positivity)

theorem spikeSlab_one (ν : Measure (Bool → ℝ)) : spikeSlab 1 ν = ν := by
  rw [spikeSlab,sub_self,ENNReal.ofReal_zero,zero_smul,zero_add,ENNReal.ofReal_one,one_smul]

theorem splitUpdate_eq_dirichletLaw {a : Bool → ℝ≥0} (ha : ∀ i, 0 < a i) (y : List Bool) :
    splitUpdate (dirichletLaw a) y = dirichletLaw fun i => a i+y.count i := weightedUpdate_dirichlet a y (fun i _ => ha i) _

/-- The averaged deviation of a split with weight one. -/
theorem RegularPathTruth.flat_split_le (h : RegularPathTruth P α c C) (hc : 0 < c) {a : Bool → ℝ≥0}
    (ha : ∀ i, 0 < a i)
    {w : ℕ → I} (hn : 0 < n) (l : List Bool) (hw : w l.length = 1) {x H D : ℝ} (hx : 1 ≤ x) (hH : 0 < H) (hD : 0 < D)
    (h₀ : 2^l.length*x/n ≤ 1) (h₁ : H*√(2^l.length*x/n) ≤ 1) (h₂ : 4*C*H/c*√(2^l.length*x/n) ≤ 1/2) :
    (nodePosterior (spikeTree w (dirichletLaw a)) n ∘ₘ sampleLaw P n)
      {u | (4*C*H/c+2*(a false+a true)/c+D)*√(2^l.length*x/n) < |u l false-binaryTransition P l|} ≤
      ENNReal.ofReal (4*exp (-(C*H^2*x/8))+4*exp (-(c*D^2*x/256))) := by
  have hn₀ : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hx₀ : 0 < x := one_pos.trans_le hx
  obtain ⟨B,hB,hB₁,hB₂⟩ := h.exists_count_event hc hn l hx₀ hH h₁ h₂
  let k := l.length
  let e := √(2^k*x/n)
  let t := binaryTransition P l
  let A := (a false+a true:ℝ)
  have hf : (0:ℝ) < a false := ha false
  have hg : (0:ℝ) < a true := ha true
  have hA : 0 < A := by positivity
  have he : 0 < e := sqrt_pos.mpr (by positivity)
  have he₂ : e^2 = 2^k*x/n := sq_sqrt (by positivity)
  have he₃ : 2^k/n ≤ e := by
    have h₃ : (2:ℝ)^k/n ≤ e^2 := by
      rw [he₂]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hx) hn₀.le
    have h₄ : e ≤ 1 := sqrt_le_one.mpr h₀
    nlinarith
  let U := {q : Bool → ℝ | (4*C*H/c+2*A/c+D)*e < |q false-t|}
  have hU : MeasurableSet U := measurableSet_lt measurable_const (by fun_prop)
  let E := 4*exp (-(c*D^2*x/256))
  have key (y : TreeData n) (hy : y ∉ B) : splitUpdate (spikeTree w (dirichletLaw a) l) (routedLabels y l) U ≤ ENNReal.ofReal E := by
    obtain ⟨hm,hd⟩ := hB₂ y hy
    let m := visits y l
    let j := visits y (false::l)
    have hm₀ : 0 < m := lt_of_lt_of_le (by positivity) hm
    have hj : 0 ≤ j := visits_nonneg y _
    have hj₁ : j ≤ m := by linarith [visits_add y l,visits_nonneg y (true::l)]
    let b := fun i => a i+((routedLabels y l).count i:ℝ≥0)
    have hb : ((∑ i, b i : ℝ≥0):ℝ) = A+m := by
      have h₃ := count_routedLabels_eq_visits y l false
      have h₄ := count_routedLabels_eq_visits y l true
      have h₅ := visits_add y l
      simp only [b,Fintype.sum_bool]
      push_cast
      rw [h₃,h₄]
      simp only [A,m]
      linarith
    have hbf : (b false:ℝ) = a false+j := by
      simp only [b]
      push_cast
      rw [count_routedLabels_eq_visits y l false]
    have hs : 0 < ∑ i, b i := by
      have : (0:ℝ) < ((∑ i, b i : ℝ≥0):ℝ) := by rw [hb]; positivity
      exact_mod_cast this
    have hr : splitUpdate (spikeTree w (dirichletLaw a) l) (routedLabels y l) = dirichletLaw b := by
      rw [spikeTree,hw,Icc.coe_one,spikeSlab_one]
      exact splitUpdate_eq_dirichletLaw ha _
    rw [hr]
    have h₃ := measureReal_dirichletLaw_le_exp b false hs (mul_pos hD he)
    rw [hb,hbf] at h₃
    have h₄ : |(a false+j)/(A+m)-j/m| ≤ 2*A/c*e := by
      have h₅ : (a false+j)/(A+m)-j/m = (a false*m-j*A)/((A+m)*m) := by field_simp; ring
      have h₆ : |a false*m-j*A| ≤ A*m := by
        have h₇ := mul_nonneg hj hA.le
        have h₈ := mul_le_mul_of_nonneg_right hj₁ hA.le
        have h₉ := mul_pos hg hm₀
        have h₁₀ := mul_pos hf hm₀
        have h₁₁ : A*m = a false*m+a true*m := by simp only [A]; ring
        exact abs_le.mpr ⟨by linarith,by linarith⟩
      rw [h₅,abs_div,abs_of_pos (by positivity : 0 < (A+m)*m),div_le_iff₀ (by positivity)]
      refine h₆.trans ?_
      have h₇ : 1 ≤ 2/c*e*m := by
        calc (1:ℝ) = 2/c*(2^k/n)*(c/2*(n/2^k)) := by field_simp
          _ ≤ _ := by gcongr
      calc A*m = A*m*1 := (mul_one _).symm
        _ ≤ A*m*(2/c*e*m) := mul_le_mul_of_nonneg_left h₇ (by positivity)
        _ ≤ A*(A+m)*(2/c*e*m) := by gcongr; linarith
        _ = _ := by ring
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ((measureReal_mono (fun q hq => ?_) (by finiteness)).trans (h₃.trans ?_))
    · change D*e < |q false-(a false+j)/(A+m)|
      have h₅ : (4*C*H/c+2*A/c+D)*e < |q false-t| := hq
      have h₆ := abs_sub_le (q false) ((a false+j)/(A+m)) t
      have h₇ := abs_sub_le ((a false+j)/(A+m)) (j/m) t
      have h₈ : |j/m-t| ≤ 4*C*H/c*e := hd
      linarith
    · refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)
      have h₅ : c*D^2*x/256 = c/2*(n/2^k)*(D*e)^2/128 := by
        rw [mul_pow,he₂]
        field_simp
        norm_num
      have h₆ : c/2*(n/2^k)*(D*e)^2 ≤ (A+m)*(D*e)^2 := by
        refine mul_le_mul_of_nonneg_right (hm.trans ?_) (sq_nonneg _)
        linarith
      rw [h₅,neg_mul,neg_div]
      linarith
  change (nodePosterior (spikeTree w (dirichletLaw a)) n ∘ₘ sampleLaw P n) {u : SplitArray | u l ∈ U} ≤ _
  rw [measure_bind_nodePosterior_eq (sampleLaw P n) l hU]
  calc _ ≤ ∫⁻ y, B.indicator 1 y+ENNReal.ofReal E ∂sampleLaw P n := by
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ B
        · rw [indicator_of_mem hy]
          exact prob_le_one.trans le_self_add
        · rw [indicator_of_notMem hy,zero_add]
          exact key y hy
    _ = sampleLaw P n B+ENNReal.ofReal E := by
        rw [lintegral_add_right _ measurable_const,lintegral_indicator_one hB,lintegral_const,measure_univ,mul_one]
    _ ≤ ENNReal.ofReal (4*exp (-(C*H^2*x/8)))+ENNReal.ofReal E := by
        refine add_le_add_left ?_ _
        rw [← ofReal_measureReal]
        exact ENNReal.ofReal_le_ofReal hB₁
    _ = _ := (ENNReal.ofReal_add (by positivity) (by positivity)).symm

end NonparametricBayes
