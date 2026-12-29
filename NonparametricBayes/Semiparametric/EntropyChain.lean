/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Entropy bounds for processes with exponential moments
Monard, Nickl, and Paternain, Annals of Statistics, DOI 10.1214/21-AOS2082, Lemmas 4.3 and 4.4, journal pp. 3273–3274 (PDF pp. 19–20). The proof is direct chaining over minimal covers. The starting points can have exponential moments at one argument only, and the links have Gaussian exponential moments at every argument. The bound is an integrable random variable that dominates the whole process, so no measurability of the supremum is needed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Metric
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.Chain

variable {Ω J D : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The exponential moment as an extended number. -/
def expMoment (P : Measure Ω) (Z : Ω → ℝ) (t : ℝ) : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (exp (t*Z ω)) ∂P

omit [IsProbabilityMeasure P] in
theorem measurable_sup (T : Finset J) {f : J → Ω → ℝ≥0∞} (h : ∀ j ∈ T, Measurable (f j)) :
    Measurable fun ω => T.sup fun j => f j ω := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert j T hj ih =>
    simp only [Finset.sup_insert]
    exact (h j (Finset.mem_insert_self _ _)).sup (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem lintegral_sup_eNorm_le {Z : J → Ω → ℝ} (T : Finset J) (hZ : ∀ j ∈ T, Measurable (Z j))
    {a c M : ℝ} (ha : 0 < a)
    (hc : 0 ≤ c) (hM : 1 ≤ M) (hT : (T.card:ℝ) ≤ M)
    (h : ∀ j ∈ T, expMoment P (Z j) a ≤ ENNReal.ofReal (exp c) ∧ expMoment P (Z j) (-a) ≤ ENNReal.ofReal (exp c)) :
    ∫⁻ ω, T.sup (fun j => ‖Z j ω‖ₑ) ∂P ≤ ENNReal.ofReal ((log (2*M)+c+1)/a) := by
  let b := log (2*M)+c
  have hl : 0 ≤ log (2*M) := log_nonneg (by linarith)
  have hb : 0 ≤ b := add_nonneg hl hc
  let u := ENNReal.ofReal (exp (-b)/a)
  have hp (ω : Ω) : T.sup (fun j => ‖Z j ω‖ₑ) ≤ ENNReal.ofReal (b/a)+
      ∑ j ∈ T, u*(ENNReal.ofReal (exp (a*Z j ω))+ENNReal.ofReal (exp (-a*Z j ω))) := by
    refine Finset.sup_le fun j hj => le_trans ?_ (add_le_add_right (Finset.single_le_sum
      (f := fun j => u*(ENNReal.ofReal (exp (a*Z j ω))+ENNReal.ofReal (exp (-a*Z j ω))))
      (fun _ _ => bot_le) hj) _)
    have h₁ := exp_pos (a*Z j ω)
    have h₂ := exp_pos (-a*Z j ω)
    rw [← ENNReal.ofReal_add h₁.le h₂.le,← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₃ : b/a+exp (-b)/a*(exp (a*Z j ω)+exp (-a*Z j ω)) =
        (b+(exp (a*Z j ω-b)+exp (-a*Z j ω-b)))/a := by
      rw [sub_eq_add_neg,sub_eq_add_neg,exp_add,exp_add]
      ring
    rw [h₃,le_div_iff₀ ha]
    have h₄ := add_one_le_exp (a*Z j ω-b)
    have h₅ := add_one_le_exp (-a*Z j ω-b)
    have h₆ := exp_pos (a*Z j ω-b)
    have h₇ := exp_pos (-a*Z j ω-b)
    rcases abs_cases (Z j ω) with ⟨h,_⟩|⟨h,_⟩ <;> rw [h] <;> nlinarith
  refine (lintegral_mono hp).trans ?_
  have hm (t : ℝ) {j : J} (hj : j ∈ T) : Measurable fun ω => ENNReal.ofReal (exp (t*Z j ω)) := by
    have := hZ j hj
    fun_prop
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
    lintegral_finsetSum' T (f := fun j ω => u*(ENNReal.ofReal (exp (a*Z j ω))+ENNReal.ofReal (exp (-a*Z j ω))))
      fun j hj => (((hm a hj).add (hm (-a) hj)).const_mul u).aemeasurable]
  have h₁ : ∑ j ∈ T, ∫⁻ ω, u*(ENNReal.ofReal (exp (a*Z j ω))+ENNReal.ofReal (exp (-a*Z j ω))) ∂P ≤
      ENNReal.ofReal (1/a) := by
    refine (Finset.sum_le_card_nsmul T _ (u*(ENNReal.ofReal (exp c)+ENNReal.ofReal (exp c))) fun j hj => ?_).trans ?_
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left (hm a hj)]
      exact mul_le_mul_right (add_le_add (h j hj).1 (h j hj).2) _
    rw [nsmul_eq_mul,← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le,← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₂ : exp (-b) = (2*M)⁻¹*exp (-c) := by
      rw [neg_add,exp_add,exp_neg,exp_log (by linarith)]
    have h₃ : exp (-c)*exp c = 1 := by rw [← exp_add,neg_add_cancel,exp_zero]
    calc (T.card:ℝ)*(exp (-b)/a*(exp c+exp c)) = T.card/M*(exp (-c)*exp c)/a := by
          rw [h₂]
          field_simp
          ring
      _ ≤ 1/a := by
          rw [h₃,mul_one]
          exact div_le_div_of_nonneg_right ((div_le_one (by linarith)).mpr hT) ha.le
  refine (add_le_add_right h₁ _).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  simp only [b]
  ring

/-- Gaussian exponential moments with scale `s`. -/
def Gaussian (P : Measure Ω) (Z : Ω → ℝ) (s : ℝ) : Prop :=
  ∀ t, expMoment P Z t ≤ ENNReal.ofReal (exp (t^2*s^2/2))

theorem Gaussian.lintegral_sup_eNorm_le {Z : J → Ω → ℝ} (T : Finset J)
    (hZ : ∀ j ∈ T, Measurable (Z j)) {s M : ℝ} (hs : 0 ≤ s)
    (hM : 1 ≤ M) (hT : (T.card:ℝ) ≤ M) (h : ∀ j ∈ T, Gaussian P (Z j) s) :
    ∫⁻ ω, T.sup (fun j => ‖Z j ω‖ₑ) ∂P ≤ ENNReal.ofReal (3*s*√(log (2*M))) := by
  have hl : 2/3 ≤ log (2*M) := by
    have h₁ := log_two_gt_d9
    have h₂ := log_le_log two_pos (by linarith : (2:ℝ) ≤ 2*M)
    linarith
  let q := √(log (2*M))
  have hq : 0 < q := sqrt_pos.mpr (by linarith)
  have hq' : q^2 = log (2*M) := sq_sqrt (by linarith)
  have key (r : ℝ) (hr : 0 < r) (hs' : s ≤ r) :
      ∫⁻ ω, T.sup (fun j => ‖Z j ω‖ₑ) ∂P ≤ ENNReal.ofReal (3*r*q) := by
    have h₁ : (q/r)^2*s^2/2 ≤ q^2/2 := by
      rw [div_pow]
      have : s^2 ≤ r^2 := pow_le_pow_left₀ hs hs' 2
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ two_pos.le
      rw [div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left this (sq_nonneg _)
    refine (Chain.lintegral_sup_eNorm_le T hZ (div_pos hq hr) (c := q^2/2) (by positivity) hM hT
        fun j hj => ⟨?_,?_⟩).trans ?_
    · exact (h j hj _).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr h₁))
    · exact (h j hj _).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by rwa [neg_sq])))
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← hq',div_div_eq_mul_div,div_le_iff₀ hq]
    rw [← hq'] at hl
    nlinarith
  have hc : Tendsto (fun r => ENNReal.ofReal (3*r*q)) (𝓝[>] s) (𝓝 (ENNReal.ofReal (3*s*q))) :=
    (ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun r : ℝ => 3*r*q)).continuousWithinAt
  refine ge_of_tendsto hc ?_
  filter_upwards [self_mem_nhdsWithin] with r hr using key r (hs.trans_lt hr) (le_of_lt hr)

variable [PseudoMetricSpace D] {S : Set D}

/-- The square root of the metric entropy, with the covering number doubled inside the logarithm. The centers of the covering balls are in the set. -/
def entropyRoot (S : Set D) (e : ℝ) : ℝ≥0∞ :=
  if coveringNumber e.toNNReal S = ⊤ then ∞ else ENNReal.ofReal √(log (2*(coveringNumber e.toNNReal S).toNat))

/-- The entropy integral over radii up to `r`. -/
def entropyIntegral (S : Set D) (r : ℝ) : ℝ≥0∞ := ∫⁻ e in Ioc 0 r, entropyRoot S e

theorem entropyRoot_anti (hS : S.Nonempty) : Antitone (entropyRoot S) := fun a b hab => by
  have h := coveringNumber_anti (A := S) (Real.toNNReal_le_toNNReal hab)
  unfold entropyRoot
  by_cases ha : coveringNumber a.toNNReal S = ⊤
  · rw [ite_eq_left ha]
    exact le_top
  have hb : coveringNumber b.toNNReal S ≠ ⊤ := ne_top_of_le_ne_top ha h
  rw [ite_eq_right ha,ite_eq_right hb]
  have h₁ : 0 < (coveringNumber b.toNNReal S).toNat := by
    refine Nat.pos_of_ne_zero fun h₀ => ?_
    rcases (ENat.toNat_eq_zero).mp h₀ with h₂|h₂
    · exact hS.ne_empty (coveringNumber_eq_zero.mp h₂)
    · exact hb h₂
  have h₂ : ((coveringNumber b.toNNReal S).toNat:ℝ) ≤ (coveringNumber a.toNNReal S).toNat := by
    exact_mod_cast ENat.toNat_le_toNat h ha
  have h₃ : (0:ℝ) < (coveringNumber b.toNNReal S).toNat := by exact_mod_cast h₁
  exact ENNReal.ofReal_le_ofReal (sqrt_le_sqrt (log_le_log (by positivity) (by linarith)))

/-- The dyadic entropy sum is at most twice the entropy integral. -/
theorem entropy_sum_le (hS : S.Nonempty) {r : ℝ} (hr : 0 < r) :
    ∑' k : ℕ, ENNReal.ofReal (r/2^k)*entropyRoot S (r/2^k) ≤ 2*entropyIntegral S r := by
  let A (k : ℕ) := Ioc (r/2^(k+1)) (r/2^k)
  have hs (k : ℕ) : r/2^(k+1) = r/2^k/2 := by rw [pow_succ,div_div]
  have hd : Pairwise (Function.onFun Disjoint A) := by
    have h₁ : Antitone fun k : ℕ => r/2^k := antitone_nat_of_succ_le fun k => by
      rw [hs]
      exact half_le_self (by positivity)
    intro i j hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact Set.disjoint_left.mpr fun x hx hy => (hx.1.trans_le hy.2).not_ge (h₁ h)
    · exact Set.disjoint_left.mpr fun x hx hy => (hy.1.trans_le hx.2).not_ge (h₁ h)
  have h₁ (k : ℕ) : ENNReal.ofReal (r/2^k)*entropyRoot S (r/2^k) ≤ 2*∫⁻ e in A k, entropyRoot S e := by
    have h₂ : ENNReal.ofReal (r/2^k/2)*entropyRoot S (r/2^k) ≤ ∫⁻ e in A k, entropyRoot S e := by
      calc ENNReal.ofReal (r/2^k/2)*entropyRoot S (r/2^k)
          = ∫⁻ _ in A k, entropyRoot S (r/2^k) := by
            rw [setLIntegral_const,Real.volume_Ioc,hs,sub_half,mul_comm]
        _ ≤ _ := setLIntegral_mono' measurableSet_Ioc fun e he => entropyRoot_anti hS he.2
    refine le_trans (le_of_eq ?_) (mul_le_mul_right h₂ 2)
    rw [← mul_assoc]
    congr 1
    rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp,← ENNReal.ofReal_mul two_pos.le]
    congr 1
    ring
  refine (tsum_le_tsum h₁).trans ?_
  rw [ENNReal.tsum_mul_left,← lintegral_iUnion (fun k => measurableSet_Ioc) hd]
  refine mul_le_mul_right (lintegral_mono' (Measure.restrict_mono_set _ (iUnion_subset fun k x hx => ?_)) le_rfl) _
  refine ⟨lt_trans (by positivity) hx.1,hx.2.trans (div_le_self hr.le ?_)⟩
  exact one_le_pow₀ one_le_two

theorem coveringNumber_two_pow_ne_top (hS : S.Nonempty) {r : ℝ} (hr : 0 < r)
    (h : entropyIntegral S r ≠ ∞) (k : ℕ) :
    coveringNumber (r/2^k).toNNReal S ≠ ⊤ := fun hn => by
  have h₁ := (le_tsum _ k).trans (entropy_sum_le hS hr)
  rw [entropyRoot,ite_eq_left hn,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at h₁
  exact ENNReal.mul_ne_top (by simp) h (top_le_iff.mp h₁)

/-- Chaining over a set with a finite entropy integral. The starting points need exponential moments
at one argument, and the increments need Gaussian moments relative to the distance. -/
theorem exists_chain (hS : S.Nonempty) {Z : D → Ω → ℝ} (hZ : ∀ x ∈ S, Measurable (Z x))
    {r a c s : ℝ}
    (hr : 0 < r) (ha : 0 < a) (hc : 0 ≤ c) (hs : 0 ≤ s) (hJ : entropyIntegral S r ≠ ∞)
    (h₀ : ∀ x ∈ S, expMoment P (Z x) a ≤ ENNReal.ofReal (exp c) ∧ expMoment P (Z x) (-a) ≤ ENNReal.ofReal (exp c))
    (h₁ : ∀ x ∈ S, ∀ y ∈ S, Gaussian P (fun ω => Z x ω-Z y ω) (s*dist x y))
    (hp : ∀ᵐ ω ∂P, ContinuousOn (fun x => Z x ω) S) :
    ∃ F : Ω → ℝ≥0∞, Measurable F ∧ (∀ᵐ ω ∂P, ∀ x ∈ S, ‖Z x ω‖ₑ ≤ F ω) ∧
      ∫⁻ ω, F ω ∂P ≤ ENNReal.ofReal ((log (2*(coveringNumber r.toNNReal S).toNat)+c+1)/a)+
        12*ENNReal.ofReal s*entropyIntegral S r := by
  classical
  have hf := coveringNumber_two_pow_ne_top hS hr hJ
  let e (k : ℕ) := r/2^k
  have he (k : ℕ) : 0 < e k := by positivity
  let T (k : ℕ) : Finset D := (finite_minimalCover (ε := (e k).toNNReal) (A := S)).toFinset
  have hT {k : ℕ} {x : D} (hx : x ∈ T k) : x ∈ S := minimalCover_subset ((Set.Finite.mem_toFinset _).mp hx)
  have hcard (k : ℕ) : (T k).card = (coveringNumber (e k).toNNReal S).toNat := by
    rw [← encard_minimalCover (hf k),Set.Finite.encard_eq_coe_toFinset_card finite_minimalCover]
    rfl
  have hnear (k : ℕ) {x : D} (hx : x ∈ S) : ∃ y ∈ T k, dist x y ≤ e k := by
    obtain ⟨y,hy,h⟩ := isCover_minimalCover (hf k) hx
    refine ⟨y,(Set.Finite.mem_toFinset _).mpr hy,?_⟩
    have h' : edist x y ≤ (e k).toNNReal := h
    rw [edist_dist] at h'
    exact (ENNReal.ofReal_le_ofReal_iff (he k).le).mp h'
  have hone (k : ℕ) : (1:ℝ) ≤ (T k).card := by
    obtain ⟨x,hx⟩ := hS
    obtain ⟨y,hy,_⟩ := hnear k hx
    exact_mod_cast Finset.card_pos.mpr ⟨y,hy⟩
  let p (k : ℕ) (x : D) : D := if h : x ∈ S then (hnear k h).choose else x
  have hpT (k : ℕ) {x : D} (hx : x ∈ S) : p k x ∈ T k := by
    simp only [p,dite_eq_left hx]
    exact (hnear k hx).choose_spec.1
  have hpd (k : ℕ) {x : D} (hx : x ∈ S) : dist x (p k x) ≤ e k := by
    simp only [p,dite_eq_left hx]
    exact (hnear k hx).choose_spec.2
  let G₀ (ω : Ω) := (T 0).sup fun x => ‖Z x ω‖ₑ
  let G (k : ℕ) (ω : Ω) := (T (k+1)).sup fun x => ‖Z x ω-Z (p k x) ω‖ₑ
  have hG₀ : Measurable G₀ := measurable_sup _ fun x hx => (hZ x (hT hx)).eNorm
  have hG (k : ℕ) : Measurable (G k) := measurable_sup _ fun x hx =>
    ((hZ x (hT hx)).sub (hZ _ (hT (hpT k (hT hx))))).eNorm
  refine ⟨fun ω => G₀ ω+∑' k, G k ω,hG₀.add (Measurable.tsum hG),?_,?_⟩
  · filter_upwards [hp] with ω hω x hx
    have h₂ (K : ℕ) : ∀ y ∈ T K, ‖Z y ω‖ₑ ≤ G₀ ω+∑ k ∈ Finset.range K, G k ω := by
      induction K with
      | zero =>
        intro y hy
        simpa using Finset.le_sup (f := fun x => ‖Z x ω‖ₑ) hy
      | succ K ih =>
        intro y hy
        have h₃ := ih _ (hpT K (hT hy))
        have h₄ : ‖Z y ω-Z (p K y) ω‖ₑ ≤ G K ω := Finset.le_sup (f := fun x => ‖Z x ω-Z (p K x) ω‖ₑ) hy
        rw [Finset.sum_range_succ,← add_assoc]
        calc ‖Z y ω‖ₑ = ‖Z (p K y) ω+(Z y ω-Z (p K y) ω)‖ₑ := by congr 1;ring
          _ ≤ _ := (eNorm_add_le _ _).trans (add_le_add h₃ h₄)
    have h₃ : Tendsto (fun k => p k x) atTop (𝓝[S] x) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall fun k => hT (hpT k hx)⟩
      refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
        (fun k => (dist_comm _ _).trans_le (hpd k hx)) ?_)
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul r
      rw [mul_zero] at this
      refine this.congr fun k => ?_
      simp only [e]
      rw [one_div,inv_pow]
      rfl
    refine le_of_tendsto (((hω x hx).tendsto.comp h₃).eNorm) (.of_forall fun K => ?_)
    exact (h₂ K _ (hpT K hx)).trans (add_le_add_right (sum_le_tsum _) _)
  rw [lintegral_add_left hG₀,lintegral_tsum fun k => (hG k).aemeasurable]
  refine add_le_add ?_ ?_
  · have h₂ :=
      lintegral_sup_eNorm_le (T 0) (fun x hx => hZ x (hT hx)) ha hc (hone 0) le_rfl fun x hx => h₀ x
        (hT hx)
    have h₃ : e 0 = r := by simp [e]
    rwa [hcard 0,h₃] at h₂
  have h₂ (k : ℕ) : ∫⁻ ω, G k ω ∂P ≤ 6*ENNReal.ofReal s*(ENNReal.ofReal (e (k+1))*entropyRoot S (e (k+1))) := by
    have h₃ :=
        Gaussian.lintegral_sup_eNorm_le (P := P) (Z := fun x ω => Z x ω-Z (p k x) ω)
          (s := 2*s*e (k+1)) (T (k+1))
      (fun x hx => (hZ x (hT hx)).sub (hZ _ (hT (hpT k (hT hx)))))
      (by have := he (k+1);positivity) (hone (k+1)) le_rfl fun x hx t => by
        refine (h₁ x (hT hx) _ (hT (hpT k (hT hx))) t).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_))
        have h₄ : s*dist x (p k x) ≤ 2*s*e (k+1) := by
          have h₅ : e k = 2*e (k+1) := by simp only [e];rw [pow_succ];field_simp
          have := mul_le_mul_of_nonneg_left (hpd k (hT hx)) hs
          rw [h₅] at this
          linarith
        have h₅ := pow_le_pow_left₀ (mul_nonneg hs dist_nonneg) h₄ 2
        nlinarith [mul_le_mul_of_nonneg_left h₅ (sq_nonneg t)]
    refine h₃.trans (le_of_eq ?_)
    rw [entropyRoot,ite_eq_right (hf (k+1)),hcard (k+1),← ENNReal.ofReal_mul (he _).le,
      show (6:ℝ≥0∞) = ENNReal.ofReal 6 by simp,← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  refine (tsum_le_tsum h₂).trans ?_
  rw [ENNReal.tsum_mul_left]
  have h₃ : ∑' k, ENNReal.ofReal (e (k+1))*entropyRoot S (e (k+1)) ≤ 2*entropyIntegral S r :=
    (tsum_comp_le_tsum_of_injective (add_left_injective 1)
      fun k => ENNReal.ofReal (e k)*entropyRoot S (e k)).trans (entropy_sum_le hS hr)
  refine (mul_le_mul_right h₃ _).trans (le_of_eq ?_)
  rw [show (12:ℝ≥0∞) = 6*2 by norm_num]
  ring

end NonparametricBayes.Chain
