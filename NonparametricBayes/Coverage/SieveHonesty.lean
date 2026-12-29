/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SieveInflation

/-! # Coverage and diameter bounds with a leakage gap
Rousseau and Szabó, arXiv:1609.05067v4, Theorems 1 and 2 and Corollary 1, PDF pp. 11–14. The printed hypotheses allow total prior leakage larger than the oracle evidence. These are bounds in a fixed row at a fixed truth. The bounds are useful only when the leakage exponent exceeds the evidence exponent plus the cost of the labels: the search size for empirical Bayes, and the oracle weight with a matching tail bound for hierarchical Bayes. The inputs are modeled on the assumptions of the paper, such as one global test, small mass in the bad models, and a band of good labels. Some are stronger: the leakage exponent, the hyperprior tail, and the reference mass inside the sieve. None is derived here. The center and the steep likelihood ratios enter through their probabilities.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

universe u₁ u₂

variable {X : Type u₁} {Y : Type u₂} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Y} [IsProbabilityMeasure P] {ρ : ℕ → Measure X}
    [∀ i, IsProbabilityMeasure (ρ i)] {S W : ℕ → Set X} {I G : Finset ℕ}
    {d : X → X → ℝ} {x : X} {c : Y → X} {φ : Y → ℝ≥0∞} {t : ℕ → ℝ} {j : ℕ}
    {κ v α q r a A C n e K p c₃ c₄ c₅ D H s T b : ℝ} {u : ℝ≥0∞}

/-- The part of the assumptions that locates the posterior: oracle evidence, one test, prior
leakage, and small prior mass in the bad models. As in A1, `c₃` bounds the loss, `c₄` the prior
mass. Here `c₅` bounds the variance; it is not the test constant of A2. -/
structure GlobalRow (c₃ c₄ c₅ D s : ℝ) (P : Measure Y) (ρ : ℕ → Measure X)
    (w : ℕ → Y → X → ℝ≥0∞) (S : ℕ → Set X) (I G : Finset ℕ) (j : ℕ) (d : X → X → ℝ) (x : X)
    (φ : Y → ℝ≥0∞) (u : ℝ≥0∞) (t : ℕ → ℝ) : Prop where
  scale_pos : 0 < s
  oracle_mem : j ∈ I
  good_subset : G ⊆ I
  oracle : ∃ V, MeasurableSet V ∧ ENNReal.ofReal (exp (-(c₄*s))) ≤ ρ j V ∧
    ∀ z ∈ V, LogWeightBudget P (fun y => w j y z) (c₃*s) (ENNReal.ofReal (c₅*s))
  test_measurable : Measurable φ
  test_size : (∫⁻ y, φ y ∂P) ≤ u
  test_miss : ∀ i ∈ I, i ∉ G → ∀ z ∈ S i, t i < d z x →
    (∫⁻ y, (1-φ y)*w i y z ∂P) ≤ ENNReal.ofReal (exp (-(D*s)))
  leakage : ∀ i ∈ I, ρ i (S i)ᶜ ≤ ENNReal.ofReal (exp (-(D*s)))
  bad_mass : ∀ i ∈ I, i ∉ G → ρ i {z | z ∈ S i ∧ d z x ≤ t i} ≤ ENNReal.ofReal (exp (-(D*s)))

/-- The tests also separate the good models beyond the oracle order. Only the diameter needs it. -/
structure GoodRow (D s T e : ℝ) (P : Measure Y) (w : ℕ → Y → X → ℝ≥0∞) (S : ℕ → Set X)
    (G : Finset ℕ) (d : X → X → ℝ) (x : X) (φ : Y → ℝ≥0∞) (t : ℕ → ℝ) : Prop where
  good_miss : ∀ i ∈ G, ∀ z ∈ S i, t i < d z x →
    (∫⁻ y, (1-φ y)*w i y z ∂P) ≤ ENNReal.ofReal (exp (-(D*s)))
  good_radius : ∀ i ∈ G, t i ≤ T*e

theorem oracle_evidence_le {f : Y → X → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) (hs : 0 < s)
    (h : ∃ V, MeasurableSet V ∧ ENNReal.ofReal (exp (-(c₄*s))) ≤ ρ j V ∧
      ∀ z ∈ V, LogWeightBudget P (fun y => f y z) (c₃*s) (ENNReal.ofReal (c₅*s))) :
    P {y | evidence (ρ j) f y < ENNReal.ofReal (exp (-((c₃+c₄+1)*s)))} ≤ ENNReal.ofReal (c₅/s) := by
  obtain ⟨V,hV,hm,hb⟩ := h
  have hp : ρ j V ≠ 0 := ((ENNReal.ofReal_pos.mpr (exp_pos _)).trans_le hm).ne'
  refine (measure_mono fun y hy => ?_).trans ((log_weight_evidence_le hf hV hp hs hb).trans_eq ?_)
  · refine hy.le.trans (le_trans ?_ (mul_le_mul' le_rfl hm))
    rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith))
  rw [← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  field_simp

omit [IsProbabilityMeasure P] [∀ i, IsProbabilityMeasure (ρ i)] in
theorem budget_le {w : ℕ → Y → X → ℝ≥0∞}
    (h : GlobalRow c₃ c₄ c₅ D s P ρ w S I G j d x φ u t) {i : ℕ} (hi : i ∈ I) :
    labelBudget ρ S G d x t (fun _ => ENNReal.ofReal (exp (-(D*s)))) i ≤
      ENNReal.ofReal (3*exp (-(D*s))) := by
  have he := (exp_pos (-(D*s))).le
  rw [show 3*exp (-(D*s)) = exp (-(D*s))+(exp (-(D*s))+exp (-(D*s))) by ring,
    ENNReal.ofReal_add he (by positivity),ENNReal.ofReal_add he he]
  refine add_le_add (h.leakage i hi) (add_le_add ?_ le_rfl)
  split
  · exact bot_le
  rename_i hg
  exact h.bad_mass i hi (by simpa using hg)

theorem search_price_le {r : ℝ} (hr : 0 < r) {V : ℕ → ℝ≥0∞} (hI : (I.card:ℝ) ≤ exp (H*s))
    (hV : ∀ i ∈ I, V i ≤ ENNReal.ofReal (3*exp (-(D*s)))) :
    (∑ i ∈ I, V i)/((1/2)*ENNReal.ofReal r*ENNReal.ofReal (exp (-(b*s)))) ≤
      ENNReal.ofReal (6/r*exp (-((D-H-b)*s))) := by
  have ht : (1/2:ℝ≥0∞)*ENNReal.ofReal r*ENNReal.ofReal (exp (-(b*s))) =
      ENNReal.ofReal (1/2*r*exp (-(b*s))) := by
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [ENNReal.ofReal_div_of_pos zero_lt_two];simp
  rw [ht]
  refine ENNReal.div_le_of_le_mul ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine (Finset.sum_le_sum hV).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hI (by positivity)).trans_eq ?_)
  have he : exp (-((D-H-b)*s))*exp (-(b*s)) = exp (H*s)*exp (-(D*s)) := by
    rw [← exp_add,← exp_add]
    congr 1
    ring
  have hx (y z : ℝ) : 6/r*y*(1/2*r*z) = 3*(y*z) := by field_simp;ring
  rw [hx,he]
  ring

theorem tsum_le {r : ℝ} (hr : 0 < r) {ω V : ℕ → ℝ≥0∞} (hω : ∑' i, ω i = 1)
    (hI : (∑' i, if i ∈ I then 0 else ω i) ≤ ENNReal.ofReal (exp (-(D*s))))
    (hV : ∀ i ∈ I, V i ≤ ENNReal.ofReal (3*exp (-(D*s)))) (hV' : ∀ i, i ∉ I → V i ≤ 1) :
    (∑' i, ω i*V i)/((1/2)*ENNReal.ofReal r*ENNReal.ofReal (exp (-(b*s)))) ≤
      ENNReal.ofReal (8/r*exp (-((D-b)*s))) := by
  have ht : (1/2:ℝ≥0∞)*ENNReal.ofReal r*ENNReal.ofReal (exp (-(b*s))) =
      ENNReal.ofReal (1/2*r*exp (-(b*s))) := by
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [ENNReal.ofReal_div_of_pos zero_lt_two];simp
  rw [ht]
  refine ENNReal.div_le_of_le_mul ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  have hh (i) : ω i*V i ≤ ω i*ENNReal.ofReal (3*exp (-(D*s)))+(if i ∈ I then 0 else ω i) := by
    by_cases hi : i ∈ I
    · rw [ite_eq_left hi,add_zero]
      exact mul_le_mul' le_rfl (hV i hi)
    rw [ite_eq_right hi]
    exact (mul_le_of_le_one_right bot_le (hV' i hi)).trans le_add_self
  refine (tsum_le_tsum hh).trans ?_
  rw [tsum_add,ENNReal.tsum_mul_right,hω,one_mul]
  refine (add_le_add le_rfl hI).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have he : exp (-((D-b)*s))*exp (-(b*s)) = exp (-(D*s)) := by
    rw [← exp_add]
    congr 1
    ring
  have hx (y z : ℝ) : 8/r*y*(1/2*r*z) = 4*(y*z) := by field_simp;ring
  rw [hx,he]
  ring

omit [IsProbabilityMeasure P] [∀ i, IsProbabilityMeasure (ρ i)] in
theorem remainder_miss_le {w : ℕ → Y → X → ℝ≥0∞}
    (h : GlobalRow c₃ c₄ c₅ D s P ρ w S I G j d x φ u t) {i : ℕ} (hi : i ∈ I)
    (hn : (remainderSet (G : Set ℕ) S i ∩ S i).Nonempty) : ∀ z ∈ S i, t i < d z x →
      (∫⁻ y, (1-φ y)*w i y z ∂P) ≤ ENNReal.ofReal (exp (-(D*s))) := by
  refine h.test_miss i hi fun hg => ?_
  obtain ⟨z,hz,hs⟩ := hn
  rw [remainderSet,ite_eq_left (Finset.mem_coe.mpr hg)] at hz
  exact hz hs

omit [IsProbabilityMeasure P] [∀ i, IsProbabilityMeasure (ρ i)] in
theorem every_miss_le {w : ℕ → Y → X → ℝ≥0∞}
    (h : GlobalRow c₃ c₄ c₅ D s P ρ w S I G j d x φ u t) (h' : GoodRow D s T e P w S G d x φ t)
    {i : ℕ} (hi : i ∈ I) : ∀ z ∈ S i, t i < d z x →
      (∫⁻ y, (1-φ y)*w i y z ∂P) ≤ ENNReal.ofReal (exp (-(D*s))) := by
  by_cases hg : i ∈ G
  · exact h'.good_miss i hg
  exact h.test_miss i hi hg

omit [MeasurableSpace X] in
theorem remainder_far_lt (i : ℕ) (hi : i ∈ (G : Set ℕ)) :
    ∀ z ∈ remainderSet G S i, z ∈ S i → t i < d z x := by
  intro z hz hs
  rw [remainderSet,ite_eq_left hi] at hz
  exact (hz hs).elim

/-- Honest inflated balls for every maximizing empirical Bayes rule. -/
theorem exists_empirical_honesty {β : ℝ} (hv : 0 ≤ v) (hα : 0 < α) (hq : 0 < q)
    (hr : 0 < r) (ha : 0 < a) (hA : 0 ≤ A) (hC : 0 ≤ C) (hp : p ∈ Ioo (0:ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ∈ Ioc (0:ℝ) 1, ∀ {X : Type u₁} {Y : Type u₂} [MeasurableSpace X] [MeasurableSpace Y]
      {n e K s : ℝ} {P : Measure Y} [IsProbabilityMeasure P]
      {ρ : ℕ → Measure X} [∀ i, IsProbabilityMeasure (ρ i)] {w l : ℕ → Y → X → ℝ≥0∞}
      {S W : ℕ → Set X} {I G : Finset ℕ} {j : ℕ} {d : X → X → ℝ} {x : X}
      {φ : Y → ℝ≥0∞} {u : ℝ≥0∞} {t : ℕ → ℝ} (c : Y → X),
      BaseRow P w S d → LocalRow κ v α q r a A C n e K P ρ w l S W G d x →
      GlobalRow c₃ c₄ c₅ D s P ρ w S I G j d x φ u t → (I.card:ℝ) ≤ exp (H*s) →
      P {y | ∃ k, best ρ w I y k ∧
          x ∉ region (weightedUpdate (ρ k) (w k y) (ρ k)) d (c y) p (C/δ*√(log n))} ≤
        P {y | C*e < d x (c y)} +
          (ENNReal.ofReal ε + P (steep l S G d x ((C+1)*e) fun i => β*i)) +
          (ENNReal.ofReal (c₅/s) +
            (u/(1/2) + ENNReal.ofReal (6/(p/2)*exp (-((D-H-(c₃+c₄+1))*s))))) := by
  obtain ⟨δ,hδ,hh⟩ := exists_local_inflation (κ := κ) (C := C) (β := β) hv hα hq hr ha hA hp.1 hε
  refine ⟨δ,hδ,fun {X Y} _ _ {n e K s P} _ {ρ} _ {w l S W I G j d x φ u t} c h h₁ g hI => ?_⟩
  have hf := ae_evidence_lt (ρ := ρ) h.weight_measurable h.weight_mean
  have hδ' := hδ.1
  refine (empirical_failure_le (s := δ*e/√(log n)) (G := (G : Set ℕ)) (S := S)
    (b := ENNReal.ofReal (exp (-((c₃+c₄+1)*s)))) g.oracle_mem
    ⟨ENNReal.ofReal_pos.mpr (exp_pos _),ENNReal.ofReal_lt_top⟩
    (fun i _ => h.weight_measurable i) h.sieve_measurable (hf.mono fun y hy i _ => hy i)
    h.distance_measurable hp (by positivity) g.test_measurable g.test_size
    (fun i hi => lintegral_restrict_le_labelBudget (G := (G : Set ℕ)) (t := t)
      (β := fun _ => ENNReal.ofReal (exp (-(D*s)))) (h.sieve_measurable i) (h.distance_measurable x)
      (h.weight_mean i) (remainder_miss_le g hi) (remainder_far_lt i))).trans ?_
  exact add_le_add (hh c h h₁) (add_le_add
    (oracle_evidence_le (h.weight_measurable j) g.scale_pos g.oracle)
    (add_le_add le_rfl (search_price_le (half_pos hp.1) hI fun i hi => budget_le g hi)))

omit [IsProbabilityMeasure P] in
theorem trivial_budget_le {f : Y → X → ℝ≥0∞} (hu : ∀ z, (∫⁻ y, f y z ∂P) ≤ 1) (A : Set X) (i : ℕ) :
    (∫⁻ z in A, ∫⁻ y, (1-φ y)*f y z ∂P ∂ρ i) ≤ 1 :=
  (setLIntegral_le_lintegral _ _).trans ((lintegral_mono fun z => (lintegral_mono fun y =>
    mul_le_of_le_one_left bot_le tsub_le_self).trans (hu z)).trans_eq (by simp))

omit [∀ i, IsProbabilityMeasure (ρ i)] [IsProbabilityMeasure P] in
theorem mixture_evidence_le {f : Y → X → ℝ≥0∞} {ω : ℕ → ℝ≥0∞} {c₂ : ℝ}
    (hj : ENNReal.ofReal (exp (-(c₂*s))) ≤ ω j) :
    P {y | evidence (mix ω ρ) f y < ENNReal.ofReal (exp (-((c₂+b)*s)))} ≤
      P {y | evidence (ρ j) f y < ENNReal.ofReal (exp (-(b*s)))} := by
  refine measure_mono fun y hy => ?_
  change evidence (mix ω ρ) f y < ENNReal.ofReal (exp (-((c₂+b)*s))) at hy
  change evidence (ρ j) f y < ENNReal.ofReal (exp (-(b*s)))
  refine lt_of_not_ge fun h => hy.not_ge ?_
  refine le_trans ?_ ((mul_le_mul' hj h).trans (lintegral_le_lintegral_mix ρ ω (f y) j))
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith))

/-- The price of every label for the hierarchical posterior. -/
def mixtureBudget (ρ : ℕ → Measure X) (S : ℕ → Set X) (I G : Finset ℕ) (d : X → X → ℝ) (x : X)
    (t : ℕ → ℝ) (g : ℝ≥0∞) (i : ℕ) :=
  if i ∈ I then labelBudget ρ S G d x t (fun _ => g) i else 1

/-- Honest inflated balls for the hierarchical posterior, with any fallback. -/
theorem exists_hierarchical_honesty {β c₂ : ℝ} (hv : 0 ≤ v) (hα : 0 < α) (hq : 0 < q)
    (hr : 0 < r) (ha : 0 < a) (hA : 0 ≤ A) (hC : 0 ≤ C) (hp : p ∈ Ioo (0:ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ∈ Ioc (0:ℝ) 1, ∀ {X : Type u₁} {Y : Type u₂} [MeasurableSpace X] [MeasurableSpace Y]
      {n e K s : ℝ} {P : Measure Y} [IsProbabilityMeasure P]
      {ρ : ℕ → Measure X} [∀ i, IsProbabilityMeasure (ρ i)] {f : Y → X → ℝ≥0∞}
      {l : ℕ → Y → X → ℝ≥0∞} {S W : ℕ → Set X} {I G : Finset ℕ} {j : ℕ} {d : X → X → ℝ} {x : X}
      {φ : Y → ℝ≥0∞} {u : ℝ≥0∞} {t : ℕ → ℝ} {ω : ℕ → ℝ≥0∞} (c : Y → X)
      (F : Y → Measure X) [∀ y, IsProbabilityMeasure (F y)],
      BaseRow P (fun _ => f) S d → LocalRow κ v α q r a A C n e K P ρ (fun _ => f) l S W G d x →
      GlobalRow c₃ c₄ c₅ D s P ρ (fun _ => f) S I G j d x φ u t → ∑' i, ω i = 1 →
      ENNReal.ofReal (exp (-(c₂*s))) ≤ ω j →
      (∑' i, if i ∈ I then 0 else ω i) ≤ ENNReal.ofReal (exp (-(D*s))) →
      P {y | x ∉ region (weightedUpdate (mix ω ρ) (f y) (F y)) d (c y) p (C/δ*√(log n))} ≤
        P {y | C*e < d x (c y)} +
          (ENNReal.ofReal ε + P (steep l S G d x ((C+1)*e) fun i => β*i)) +
          (ENNReal.ofReal (c₅/s) +
            (u/(1/2) + ENNReal.ofReal (8/(p/2)*exp (-((D-(c₂+(c₃+c₄+1)))*s))))) := by
  obtain ⟨δ,hδ,hh⟩ := exists_local_inflation (κ := κ) (C := C) (β := β) hv hα hq hr ha hA hp.1 hε
  refine ⟨δ,hδ,fun {X Y} _ _ {n e K s P} _ {ρ} _ {f l S W I G j d x φ u t ω} c F _ h h₁ g hω hj hI => ?_⟩
  have hδ' := hδ.1
  have := isProbabilityMeasure_mix_weights (Q := ρ) hω
  have hn := ae_evidence_lt (P := P) (ρ := fun _ => mix ω ρ) h.weight_measurable h.weight_mean
  refine (hierarchical_failure_le (s := δ*e/√(log n)) (G := (G : Set ℕ)) (S := S)
    (b := ENNReal.ofReal (exp (-((c₂+(c₃+c₄+1))*s)))) F
    ⟨ENNReal.ofReal_pos.mpr (exp_pos _),ENNReal.ofReal_lt_top⟩
    (h.weight_measurable 0) h.sieve_measurable
    (ae_evidence_lt (ρ := ρ) h.weight_measurable h.weight_mean) (hn.mono fun y hy => hy 0)
    h.distance_measurable hp (by positivity) g.test_measurable g.test_size
    (v := mixtureBudget ρ S I G d x t (ENNReal.ofReal (exp (-(D*s))))) fun i => ?_).trans ?_
  · unfold mixtureBudget
    split
    · rename_i hi
      exact lintegral_restrict_le_labelBudget (w := fun _ => f) (G := (G : Set ℕ)) (t := t)
        (β := fun _ => ENNReal.ofReal (exp (-(D*s)))) (h.sieve_measurable i)
        (h.distance_measurable x) (h.weight_mean i) (remainder_miss_le g hi) (remainder_far_lt i)
    exact trivial_budget_le (h.weight_mean i) _ i
  exact add_le_add (hh c h h₁) (add_le_add ((mixture_evidence_le hj).trans
    (oracle_evidence_le (h.weight_measurable j) g.scale_pos g.oracle))
    (add_le_add le_rfl (tsum_le (half_pos hp.1) hω hI
      (fun i hi => by rw [mixtureBudget,ite_eq_left hi];exact budget_le g hi)
      fun i hi => by rw [mixtureBudget,ite_eq_right hi])))

theorem small_diameter_le {Q : Measure X} [IsProbabilityMeasure Q] {m : X} {r : ℝ}
    (hd : ∀ y, Measurable (fun z => d z y)) (ht : ∀ y z w, d y w ≤ d y z+d z w)
    (hs : ∀ y z, d y z = d z y) (hp : p ∈ Ioo (0:ℝ) 1) (hm : d x m ≤ b)
    (hq : Q {z | r < d z x} < ENNReal.ofReal (1-p)) :
    ∀ y ∈ region Q d m p 1, ∀ z ∈ region Q d m p 1, d y z ≤ 2*(r+b) := by
  refine diameter_control_le (hd m) hp ht (hs m) hm ?_
  have he := measureReal_compl (μ := Q) (measurableSet_le (hd x) (measurable_const (a := r)))
  rw [probReal_univ] at he
  have hu : Q.real {z | d z x ≤ r}ᶜ < 1-p := by
    rw [compl_ofPred]
    simp only [not_le]
    exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp hq
  linarith

/-- The uninflated empirical Bayes ball has diameter of order `e`, which is the oracle order when `e` is the oracle rate. -/
theorem empirical_diameter_le {w : ℕ → Y → X → ℝ≥0∞} (hp : p ∈ Ioo (0:ℝ) 1)
    (h : BaseRow P w S d) (g' : GoodRow D s T e P w S G d x φ t)
    (g : GlobalRow c₃ c₄ c₅ D s P ρ w S I G j d x φ u t) (hI : (I.card:ℝ) ≤ exp (H*s)) :
    P {y | ∃ k, best ρ w I y k ∧ ∃ z₁ ∈ region (weightedUpdate (ρ k) (w k y) (ρ k)) d (c y) p 1,
        ∃ z₂ ∈ region (weightedUpdate (ρ k) (w k y) (ρ k)) d (c y) p 1, 2*(T*e+C*e) < d z₁ z₂} ≤
      P {y | C*e < d x (c y)} + (ENNReal.ofReal (c₅/s) +
        (u/(1/2) + ENNReal.ofReal (6/(1-p)*exp (-((D-H-(c₃+c₄+1))*s))))) := by
  have hq : 0 < 1-p := sub_pos.mpr hp.2
  have hf := ae_evidence_lt (P := P) (ρ := ρ) h.weight_measurable h.weight_mean
  have ht := tested_search_le (P := P) (ρ := ρ) (w := w) (A := fun _ => {z | T*e < d z x})
    (b := ENNReal.ofReal (exp (-((c₃+c₄+1)*s)))) (p := ENNReal.ofReal (1-p)) g.oracle_mem
    ⟨ENNReal.ofReal_pos.mpr (exp_pos _),ENNReal.ofReal_lt_top⟩
    ⟨ENNReal.ofReal_pos.mpr hq,ENNReal.ofReal_lt_top⟩ (fun i _ => h.weight_measurable i)
    (fun _ _ => measurableSet_lt measurable_const (h.distance_measurable x))
    (hf.mono fun y hy i _ => hy i) g.test_measurable g.test_size
    (fun i hi => lintegral_restrict_le_labelBudget (G := (G : Set ℕ)) (t := t)
      (β := fun _ => ENNReal.ofReal (exp (-(D*s)))) (h.sieve_measurable i)
      (h.distance_measurable x) (h.weight_mean i) (fun _ => every_miss_le g g' hi)
      fun hg z hz _ => (g'.good_radius i hg).trans_lt hz)
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add le_rfl
    (ht.trans (add_le_add (oracle_evidence_le (h.weight_measurable j) g.scale_pos g.oracle)
      (add_le_add le_rfl (search_price_le hq hI fun i hi => budget_le g hi))))))
  rintro y ⟨k,hk,z₁,h₁,z₂,h₂,hz⟩
  by_cases hc : C*e < d x (c y)
  · exact Or.inl hc
  refine Or.inr ⟨k,hk,le_of_not_gt fun hu => hz.not_ge ?_⟩
  exact small_diameter_le h.distance_measurable h.triangle h.symm hp (le_of_not_gt hc) hu z₁ h₁ z₂
      h₂

/-- The uninflated hierarchical ball has diameter of order `e`, which is the oracle order when `e` is the oracle rate. -/
theorem hierarchical_diameter_le {f : Y → X → ℝ≥0∞} {ω : ℕ → ℝ≥0∞} {c₂ : ℝ}
    (F : Y → Measure X) [∀ y, IsProbabilityMeasure (F y)] (hp : p ∈ Ioo (0:ℝ) 1)
    (h : BaseRow P (fun _ => f) S d) (g' : GoodRow D s T e P (fun _ => f) S G d x φ t)
    (g : GlobalRow c₃ c₄ c₅ D s P ρ (fun _ => f) S I G j d x φ u t) (hω : ∑' i, ω i = 1)
    (hj : ENNReal.ofReal (exp (-(c₂*s))) ≤ ω j)
    (hI : (∑' i, if i ∈ I then 0 else ω i) ≤ ENNReal.ofReal (exp (-(D*s)))) :
    P {y | ∃ z₁ ∈ region (weightedUpdate (mix ω ρ) (f y) (F y)) d (c y) p 1,
        ∃ z₂ ∈ region (weightedUpdate (mix ω ρ) (f y) (F y)) d (c y) p 1, 2*(T*e+C*e) < d z₁ z₂} ≤
      P {y | C*e < d x (c y)} + (ENNReal.ofReal (c₅/s) +
        (u/(1/2) + ENNReal.ofReal (8/(1-p)*exp (-((D-(c₂+(c₃+c₄+1)))*s))))) := by
  have hq : 0 < 1-p := sub_pos.mpr hp.2
  have := isProbabilityMeasure_mix_weights (Q := ρ) hω
  have hf := ae_evidence_lt (P := P) (ρ := ρ) h.weight_measurable h.weight_mean
  have hn := ae_evidence_lt (P := P) (ρ := fun _ => mix ω ρ) h.weight_measurable h.weight_mean
  have hA : MeasurableSet {z | T*e < d z x} := measurableSet_lt measurable_const (h.distance_measurable x)
  have ht := weighted_test_le (P := P) (ρ := ρ) (f := f) (w := ω) (A := fun _ => {z | T*e < d z x})
    (b := ENNReal.ofReal (exp (-((c₂+(c₃+c₄+1))*s)))) (q := ENNReal.ofReal (1-p))
    ⟨ENNReal.ofReal_pos.mpr hq,ENNReal.ofReal_lt_top⟩
    ⟨ENNReal.ofReal_pos.mpr (exp_pos _),ENNReal.ofReal_lt_top⟩ (h.weight_measurable 0)
    (fun _ => hA) hf (hn.mono fun y hy => hy 0) g.test_measurable g.test_size
    (v := mixtureBudget ρ S I G d x t (ENNReal.ofReal (exp (-(D*s))))) (fun i => by
      unfold mixtureBudget
      split
      · rename_i hi
        exact lintegral_restrict_le_labelBudget (w := fun _ => f) (G := (G : Set ℕ)) (t := t)
          (β := fun _ => ENNReal.ofReal (exp (-(D*s)))) (h.sieve_measurable i)
          (h.distance_measurable x) (h.weight_mean i) (fun _ => every_miss_le g g' hi)
          fun hg z hz _ => (g'.good_radius i hg).trans_lt hz
      exact trivial_budget_le (h.weight_mean i) _ i)
  refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans (add_le_add le_rfl
    (ht.trans (add_le_add ((mixture_evidence_le hj).trans
      (oracle_evidence_le (h.weight_measurable j) g.scale_pos g.oracle))
      (add_le_add le_rfl (tsum_le hq hω hI
        (fun i hi => by rw [mixtureBudget,ite_eq_left hi];exact budget_le g hi)
        fun i hi => by rw [mixtureBudget,ite_eq_right hi]))))))
  filter_upwards [hf,hn] with y hy hny hx
  obtain ⟨z₁,h₁,z₂,h₂,hz⟩ := hx
  by_cases hc : C*e < d x (c y)
  · exact Or.inl hc
  right
  by_contra hh
  obtain ⟨h₀,hr⟩ := not_or.mp hh
  refine hz.not_ge (small_diameter_le h.distance_measurable h.triangle h.symm hp
    (le_of_not_gt hc) ?_ z₁ h₁ z₂ h₂)
  refine lt_of_eq_of_lt ?_ (lt_of_not_ge hr)
  rw [weightedUpdate_eq_mix ⟨(ENNReal.ofReal_pos.mpr (exp_pos _)).trans_le (le_of_not_gt h₀),hny 0⟩
      hy,
    mix,Measure.sum_apply _ hA]
  rfl

end NonparametricBayes.SieveCoverage
