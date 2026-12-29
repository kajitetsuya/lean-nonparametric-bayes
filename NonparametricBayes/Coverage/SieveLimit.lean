/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SieveModels

/-! # Asymptotic honesty of inflated sieve balls
Rousseau and Szabó, arXiv:1609.05067v4, (6), (7), (9), H, and A0–A4, PDF pp. 6–9, and Theorems 1 and 2 and Corollary 1, pp. 11–14. Rows are indexed by an arbitrary filter. With pairs of a sample size and a truth, the filter of large sample sizes and truths in the class gives bounds uniform over the class. For the hierarchical posterior the printed leakage exponent suffices, but the hyperprior tail may need to be smaller than at the printed cutoff. For the empirical posterior the leakage exponent must exceed the evidence exponent plus the search exponent, which the printed exponent gives only for a small search.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical Topology
namespace NonparametricBayes.SieveCoverage

universe u₀ u₁ u₂

/-- One experiment at one truth, with its label priors, sieves, and center. -/
structure SieveRow where
  Param : Type u₁
  Data : Type u₂
  [paramSpace : MeasurableSpace Param]
  [dataSpace : MeasurableSpace Data]
  P : Measure Data
  [law : IsProbabilityMeasure P]
  ρ : ℕ → Measure Param
  [prior : ∀ i, IsProbabilityMeasure (ρ i)]
  w : ℕ → Data → Param → ℝ≥0∞
  S : ℕ → Set Param
  I : Finset ℕ
  b : ℕ → ℝ
  d : Param → Param → ℝ
  x : Param
  c : Data → Param
  n : ℝ
  e : ℝ
  K : ℕ

attribute [instance] SieveRow.paramSpace SieveRow.dataSpace SieveRow.law SieveRow.prior

/-- The exponent of the oracle row. -/
def SieveRow.scale (r : SieveRow.{u₁,u₂}) := r.n*r.e^2

/-- The part of A4 for the good labels, with the reference weights and sets given. It is stronger
than A4 in one respect: the loss budget holds on all of the reference set `W i`, and the same set
is the denominator of the ratio. A4 has the budget only on the part of the reference ball inside
the sieve, and divides by the mass of the full ball. -/
structure SieveRow.Near (r : SieveRow.{u₁,u₂}) (κ v α q δ₀ C M : ℝ) (l : ℕ → r.Data → r.Param → ℝ≥0∞)
    (W : ℕ → Set r.Param) : Prop where
  relative_measurable : ∀ i ∈ goodLabels r.I r.b (log r.n/r.n) M r.K, Measurable (Function.uncurry (l i))
  relative : ∀ i ∈ goodLabels r.I r.b (log r.n/r.n) M r.K,
    ∀ᵐ y ∂r.P, ∃ b ∈ Ioo (0:ℝ≥0∞) ∞, ∀ z, r.w i y z = b*l i y z
  reference_measurable : ∀ i, MeasurableSet (W i)
  reference_ne : ∀ i ∈ goodLabels r.I r.b (log r.n/r.n) M r.K, r.ρ i (W i) ≠ 0
  reference_budget : ∀ i ∈ goodLabels r.I r.b (log r.n/r.n) M r.K, ∀ z ∈ W i,
    LogWeightBudget r.P (fun y => l i y z) (κ*i) (ENNReal.ofReal (v*i))
  ratio : ∀ i ∈ goodLabels r.I r.b (log r.n/r.n) M r.K, ∀ z ∈ r.S i, r.d r.x z ≤ (C+1)*r.e →
    ∀ δ ∈ Ioc (0:ℝ) δ₀, r.ρ i (inside r.d z (δ*√(i/r.n)) (r.S i)) ≤
      ENNReal.ofReal (q*exp (α*i*log δ))*r.ρ i (W i)

/-- Assumptions A0–A3 on a family of rows, with constants common to all rows. `B` is the label
threshold of A3, `D` the exponent of the leakage and of the small mass, and `H` the exponent of the
number of labels. In A0 the printed supremum over the truths is read as an infimum. -/
structure Family {ι : Type u₀} (l : Filter ι) (r : ι → SieveRow.{u₁,u₂})
    (c c₃ c₄ c₅ c₆ J₀ J₁ B D H : ℝ) : Prop where
  test_pos : 0 < c
  neighbor_pos : 0 < c₆
  penalty_pos : 0 < J₁
  exponent_pos : 0 < D
  large : ∀ᶠ i in l, 1 ≤ log (r i).n
  scale : Tendsto (fun i => (r i).scale) l atTop
  base : ∀ᶠ i in l, BaseRow (r i).P (r i).w (r i).S (r i).d
  model : ∀ᶠ i in l, ModelRow c c₃ c₄ c₅ c₆ J₀ J₁ B D (r i).n (log (r i).n/(r i).n) (r i).e
    (r i).K (r i).P (r i).ρ (r i).w (r i).S (r i).I (r i).b (r i).d (r i).x
  labels : ∀ᶠ i in l, ((r i).I.card:ℝ) ≤ exp (H*(r i).scale)
  center : ∀ ε : ℝ, 0 < ε → ∃ C, 0 ≤ C ∧ ∀ᶠ i in l,
    (r i).P {y | C*(r i).e < (r i).d (r i).x ((r i).c y)} ≤ ENNReal.ofReal ε

/-- The general polished tail condition (7) with (9) along a family. `J` is the product of the two
constants in (9). -/
structure Polished {ι : Type u₀} (l : Filter ι) (r : ι → SieveRow.{u₁,u₂}) (τ : ℝ)
    (R k₀ J : ℕ) : Prop where
  dilation : 1 < R
  decay : τ ∈ Ioo (0:ℝ) 1
  first_pos : 0 < k₀
  first_le : k₀ ≤ J
  tail : ∀ᶠ i in l, geometric (r i).b R k₀ (r i).K τ
  initial : ∀ᶠ i in l, ∀ j, 0 < j → j < k₀ → ∃ m ∈ Icc k₀ J, (r i).b m ≤ (r i).b j

/-- Assumption A4 along a family, with the reference sets of `SieveRow.Near`. The constants can
depend on the neighborhood, the band, and the error level. A4 needs only the neighborhoods that
arise from A0. -/
def Regular {ι : Type u₀} (l : Filter ι) (r : ι → SieveRow.{u₁,u₂}) : Prop :=
  ∀ C M ε : ℝ, 0 ≤ C → 0 < ε → ∃ κ v α q δ₀ β : ℝ, 0 ≤ v ∧ 0 < α ∧ 0 < q ∧ 0 < δ₀ ∧
    ∀ᶠ i in l, ∃ g W, (r i).Near κ v α q δ₀ C M g W ∧
      (r i).P (steep g (r i).S (goodLabels (r i).I (r i).b (log (r i).n/(r i).n) M (r i).K)
        (r i).d (r i).x ((C+1)*(r i).e) fun k => β*k) ≤ ENNReal.ofReal ε

theorem ModelRow.mono {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Y} {ρ : ℕ → Measure X} {w : ℕ → Y → X → ℝ≥0∞} {S : ℕ → Set X} {I : Finset ℕ}
    {b : ℕ → ℝ} {d : X → X → ℝ} {x : X} {c c₃ c₄ c₅ c₆ J₀ J₁ M₀ M₁ D n v e : ℝ} {K : ℕ}
    (h : ModelRow c c₃ c₄ c₅ c₆ J₀ J₁ M₀ D n v e K P ρ w S I b d x) (hm : M₀ ≤ M₁) :
    ModelRow c c₃ c₄ c₅ c₆ J₀ J₁ M₁ D n v e K P ρ w S I b d x :=
  have hs : ∀ i ∈ I, M₁*K ≤ i → ρ i {z | z ∈ S i ∧ d z x ≤ J₁*√(i*v)} ≤
      ENNReal.ofReal (exp (-(D*(n*e^2)))) := fun i hi hk =>
    h.small i hi ((mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _)).trans hk)
  { h with small := hs }

variable {ι : Type u₀} {l : Filter ι} {r : ι → SieveRow.{u₁,u₂}}
    {c c₃ c₄ c₅ c₆ J₀ J₁ B D H τ : ℝ} {R k₀ J : ℕ}

theorem tendsto_exp {s : ι → ℝ} (hs : Tendsto s l atTop) {a : ℝ} (ha : 0 < a) (C : ℝ) :
    Tendsto (fun i => ENNReal.ofReal (C*exp (-(a*s i)))) l (𝓝 0) := by
  have h : Tendsto (fun i => C*exp (-(a*s i))) l (𝓝 (C*0)) :=
    (tendsto_exp_neg_atTop_nhds_zero.comp (hs.const_mul_atTop ha)).const_mul C
  simpa using ENNReal.tendsto_ofReal h

theorem tendsto_card_test (h : Family l r c c₃ c₄ c₅ c₆ J₀ J₁ B D H) (hH : H < D) :
    Tendsto (fun i => ((r i).I.card*ENNReal.ofReal (2*exp (-(D*(r i).scale))))/(1/2)) l (𝓝 0) := by
  have ht := tendsto_exp h.scale (sub_pos.mpr hH) 4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => bot_le) (h.labels.mono fun i hi => ?_)
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.div_le_of_le_mul ?_
  rw [show (1/2:ℝ≥0∞) = ENNReal.ofReal (1/2) by
    rw [ENNReal.ofReal_div_of_pos zero_lt_two];simp,← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hi (by positivity)).trans_eq ?_)
  have he : exp (H*(r i).scale)*exp (-(D*(r i).scale)) = exp (-((D-H)*(r i).scale)) := by
    rw [← exp_add];congr 1;ring
  linear_combination 2*he

/-- The good labels of a row at band constant `M`. -/
def SieveRow.good (r : SieveRow.{u₁,u₂}) (M : ℝ) := goodLabels r.I r.b (log r.n/r.n) M r.K

/-- Eventually the family has a global row, with constants that do not depend on the row. -/
theorem Family.exists_rows (h : Family l r c c₃ c₄ c₅ c₆ J₀ J₁ B D H) :
    ∃ T' M : ℝ, 0 ≤ T' ∧ ∀ᶠ i in l, ∃ φ t,
      GlobalRow c₃ c₄ c₅ D (r i).scale (r i).P (r i).ρ (r i).w (r i).S (r i).I ((r i).good M)
        (r i).K (r i).d (r i).x φ
        ((r i).I.card*ENNReal.ofReal (2*exp (-(D*(r i).scale)))) t ∧
      GoodRow D (r i).scale T' (r i).e (r i).P (r i).w (r i).S ((r i).good M) (r i).d (r i).x φ t := by
  obtain ⟨M₀,T,M,hB,_,hk⟩ := exists_cutoffs (J₀ := J₀) (D := D) h.test_pos h.penalty_pos B
  refine ⟨max T (2*J₁*M),M,hk.radius_pos.le.trans (le_max_left _ _),?_⟩
  filter_upwards [h.base,h.model,
    h.scale.eventually (eventually_ge_atTop (log 2/D))] with i h₁ h₂ h₅
  obtain ⟨φ,hg,hG⟩ := (h₂.mono hB).exists_global h₁ hk h.test_pos h.neighbor_pos h.penalty_pos
    ((div_le_iff₀' h.exponent_pos).mp h₅)
  exact ⟨φ,_,hg,hG⟩

theorem Family.exists_band (h : Family l r c c₃ c₄ c₅ c₆ J₀ J₁ B D H) (h' : Polished l r τ R k₀ J)
    (M : ℝ) : ∃ a : ℝ, 0 < a ∧ ∀ᶠ i in l,
      (∀ k ∈ (r i).good M, a*(r i).K ≤ k) ∧ (((r i).good M).card:ℝ) ≤ 2*M^2*(r i).K := by
  obtain ⟨m,hm⟩ := exists_band_size_lt R M h'.decay
  have hR := zero_lt_one.trans h'.dilation
  have hJ := h'.first_pos.trans_le h'.first_le
  refine ⟨((R^m*J : ℕ):ℝ)⁻¹,inv_pos.mpr (Nat.cast_pos.mpr (by positivity)),?_⟩
  filter_upwards [h.model,h'.tail,h'.initial] with i h₂ h₃ h₄
  exact h₂.label_band_le h₃ h'.dilation h'.decay h'.first_pos h'.first_le h₄ hm

theorem Family.local_row (h : Family l r c c₃ c₄ c₅ c₆ J₀ J₁ B D H)
    {κ v α q δ₀ a C M : ℝ} : ∀ᶠ i in l, ∀ g W, (r i).Near κ v α q δ₀ C M g W →
      (∀ k ∈ (r i).good M, a*(r i).K ≤ k) → (((r i).good M).card:ℝ) ≤ 2*M^2*(r i).K →
      LocalRow κ v α q δ₀ a (2*M^2) C (r i).n (r i).e (r i).K (r i).P (r i).ρ (r i).w g (r i).S W
        ((r i).good M) (r i).d (r i).x := by
  filter_upwards [h.model,h.large] with i h₁ hl g W hN ha hA
  have hn : 1 < (r i).n := (log_pos_iff h₁.size_pos.le).mp (zero_lt_one.trans_le hl)
  refine ⟨hN.relative_measurable,hN.relative,hN.reference_measurable,hn,hl,
    Nat.cast_pos.mpr h₁.cross.1,h₁.rate_pos.le,?_,ha,hA,hN.reference_ne,hN.reference_budget,hN.ratio⟩
  have := mul_le_mul_of_nonneg_left h₁.rate_bounds.2 h₁.size_pos.le
  refine this.trans_eq ?_
  have := h₁.size_pos.ne'
  field_simp

theorem quarter_le {η : ℝ} (hη : 0 < η) {a b t : ℝ≥0∞} (ha : a ≤ ENNReal.ofReal (η/4))
    (hb : b ≤ ENNReal.ofReal (η/4)) (ht : t ≤ ENNReal.ofReal (η/4)) :
    a+(ENNReal.ofReal (η/4)+b)+t ≤ ENNReal.ofReal η := by
  have hp : 0 ≤ η/4 := by positivity
  refine (add_le_add (add_le_add ha (add_le_add le_rfl hb)) ht).trans_eq ?_
  rw [← ENNReal.ofReal_add hp hp,← ENNReal.ofReal_add hp (by positivity),
    ← ENNReal.ofReal_add (by positivity) hp]
  congr 1
  ring

theorem tendsto_tail (h : Family l r c c₃ c₄ c₅ c₆ J₀ J₁ B D H) (hH : H < D) {a : ℝ} (ha : 0 < a)
    (C : ℝ) : Tendsto (fun i => ENNReal.ofReal (c₅/(r i).scale) +
      (((r i).I.card*ENNReal.ofReal (2*exp (-(D*(r i).scale))))/(1/2) +
        ENNReal.ofReal (C*exp (-(a*(r i).scale))))) l (𝓝 0) := by
  have h₁ : Tendsto (fun i => ENNReal.ofReal (c₅/(r i).scale)) l (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (h.scale.const_div_atTop c₅)
  simpa using h₁.add ((tendsto_card_test h hH).add (tendsto_exp h.scale ha C))

/-- The first claim of Theorem 2, when the leakage exponent pays for the search: empirical
Bayes balls, inflated by a constant multiple of `√(log n)`, cover with probability near one, for
every maximizing rule. -/
theorem empirical_coverage (h : Family l r c c₃ c₄ c₅ c₆ J₀ J₁ B D H)
    (h' : Polished l r τ R k₀ J) (hr : Regular l r) (hH : H < D) (hD : H+(c₃+c₄+1) < D)
    {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) {η : ℝ} (hη : 0 < η) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ i in l, (r i).P {y | ∃ k, best (r i).ρ (r i).w (r i).I y k ∧
      (r i).x ∉ region (weightedUpdate ((r i).ρ k) ((r i).w k y) ((r i).ρ k)) (r i).d ((r i).c y) p
        (L*√(log (r i).n))} ≤ ENNReal.ofReal η := by
  have hε : 0 < η/4 := by positivity
  obtain ⟨C,hC,hc⟩ := h.center _ hε
  obtain ⟨T',M,_,hR⟩ := h.exists_rows
  obtain ⟨a,ha,hb⟩ := h.exists_band h' M
  obtain ⟨κ,v,α,q,δ₀,β,hv,hα,hq,hδ,hN⟩ := hr C M _ hC hε
  obtain ⟨δ,hd,hh⟩ :=
      exists_empirical_honesty.{u₁,u₂} (κ := κ) (c₃ := c₃) (c₄ := c₄) (c₅ := c₅) (D := D)
    (H := H) (β := β) hv hα hq hδ ha (by positivity : 0 ≤ 2*M^2) hC hp hε
  refine ⟨C/δ,div_nonneg hC hd.1.le,?_⟩
  filter_upwards [hc,hR,hb,hN,h.base,h.labels,h.local_row (κ := κ) (v := v) (α := α) (q := q)
    (δ₀ := δ₀) (a := a) (C := C) (M := M),
    (tendsto_tail h hH (show 0 < D-H-(c₃+c₄+1) by linarith) (6/(p/2))).eventually_le_const
      (ENNReal.ofReal_pos.mpr hε)] with i h₁ ⟨φ,t,hg,_⟩ ⟨hl,hA⟩ ⟨g,W,h₂,h₃⟩ h₄ h₅ h₆ h₇
  exact (hh (r i).c h₄ (h₆ g W h₂ hl hA) hg h₅).trans (quarter_le hη h₁ h₃ h₇)

/-- Theorem 1 with a corrected hyperprior tail, for hierarchical Bayes balls. -/
theorem hierarchical_coverage_limit (h : Family l r c c₃ c₄ c₅ c₆ J₀ J₁ B D H)
    (h' : Polished l r τ R k₀ J) (hr : Regular l r) (hH : H < D)
    {f : ∀ i, (r i).Data → (r i).Param → ℝ≥0∞} (hf : ∀ i k, (r i).w k = f i)
    {ω : ι → ℕ → ℝ≥0∞} {c₂ : ℝ} (hω : ∀ᶠ i in l, ∑' k, ω i k = 1)
    (hK : ∀ᶠ i in l, ENNReal.ofReal (exp (-(c₂*(r i).scale))) ≤ ω i (r i).K)
    (hI : ∀ᶠ i in l, (∑' k, if k ∈ (r i).I then 0 else ω i k) ≤
      ENNReal.ofReal (exp (-(D*(r i).scale))))
    (F : ∀ i, (r i).Data → Measure (r i).Param) (hF : ∀ i y, IsProbabilityMeasure (F i y))
    (hD : c₂+(c₃+c₄+1) < D) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) {η : ℝ} (hη : 0 < η) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ i in l, (r i).P {y | (r i).x ∉
      region (weightedUpdate (mix (ω i) (r i).ρ) (f i y) (F i y)) (r i).d ((r i).c y) p
        (L*√(log (r i).n))} ≤ ENNReal.ofReal η := by
  have hw (i) : (r i).w = fun _ => f i := funext (hf i)
  have hε : 0 < η/4 := by positivity
  obtain ⟨C,hC,hc⟩ := h.center _ hε
  obtain ⟨T',M,_,hR⟩ := h.exists_rows
  obtain ⟨a,ha,hb⟩ := h.exists_band h' M
  obtain ⟨κ,v,α,q,δ₀,β,hv,hα,hq,hδ,hN⟩ := hr C M _ hC hε
  obtain ⟨δ,hd,hh⟩ := exists_hierarchical_honesty.{u₁,u₂} (κ := κ) (c₂ := c₂) (c₃ := c₃) (c₄ := c₄)
    (c₅ := c₅) (D := D) (β := β) hv hα hq hδ ha (by positivity : 0 ≤ 2*M^2) hC hp hε
  refine ⟨C/δ,div_nonneg hC hd.1.le,?_⟩
  filter_upwards [hc,hR,hb,hN,h.base,h.local_row (κ := κ) (v := v) (α := α) (q := q)
    (δ₀ := δ₀) (a := a) (C := C) (M := M),hω,hK,hI,
    (tendsto_tail h hH (show 0 < D-(c₂+(c₃+c₄+1)) by linarith) (8/(p/2))).eventually_le_const
      (ENNReal.ofReal_pos.mpr hε)] with i h₁ ⟨φ,t,hg,_⟩ ⟨hl,hA⟩ ⟨g,W,h₂,h₃⟩ h₄ h₆ hω hK hI h₇
  have h₅ := h₆ g W h₂ hl hA
  rw [hw i] at h₄ h₅ hg
  exact (hh (r i).c (F i) h₄ h₅ hg hω hK hI).trans (quarter_le hη h₁ h₃ h₇)

theorem half_budget_le {η : ℝ} (hη : 0 < η) {a t : ℝ≥0∞} (ha : a ≤ ENNReal.ofReal (η/2))
    (ht : t ≤ ENNReal.ofReal (η/2)) : a+t ≤ ENNReal.ofReal η := by
  refine (add_le_add ha ht).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_halves]

/-- The second claim of Theorem 2, when the leakage exponent pays for the search: the uninflated
balls have diameter of the oracle order. Neither A4 nor the polished tail is used. -/
theorem exists_empirical_size (h : Family l r c c₃ c₄ c₅ c₆ J₀ J₁ B D H) (hH : H < D)
    (hD : H+(c₃+c₄+1) < D) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) {η : ℝ} (hη : 0 < η) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ i in l, (r i).P {y | ∃ k, best (r i).ρ (r i).w (r i).I y k ∧
      ∃ z₁ ∈ region (weightedUpdate ((r i).ρ k) ((r i).w k y) ((r i).ρ k)) (r i).d ((r i).c y) p 1,
      ∃ z₂ ∈ region (weightedUpdate ((r i).ρ k) ((r i).w k y) ((r i).ρ k)) (r i).d ((r i).c y) p 1,
        L*(r i).e < (r i).d z₁ z₂} ≤ ENNReal.ofReal η := by
  have hε : 0 < η/2 := by positivity
  obtain ⟨C,hC,hc⟩ := h.center _ hε
  obtain ⟨T',M,hT,hR⟩ := h.exists_rows
  refine ⟨2*(T'+C),by positivity,?_⟩
  filter_upwards [hc,hR,h.base,h.labels,
    (tendsto_tail h hH (show 0 < D-H-(c₃+c₄+1) by linarith) (6/(1-p))).eventually_le_const
      (ENNReal.ofReal_pos.mpr hε)] with i h₁ ⟨φ,t,hg,hG⟩ h₂ h₃ h₄
  have hh := empirical_diameter_le (c := (r i).c) (C := C) hp h₂ hG hg h₃
  rw [show 2*(T'*(r i).e+C*(r i).e) = 2*(T'+C)*(r i).e by ring] at hh
  exact hh.trans (half_budget_le hη h₁ h₄)

/-- Corollary 1 with a corrected hyperprior tail. Neither A4 nor the polished tail is used. -/
theorem exists_hierarchical_size (h : Family l r c c₃ c₄ c₅ c₆ J₀ J₁ B D H) (hH : H < D)
    {f : ∀ i, (r i).Data → (r i).Param → ℝ≥0∞} (hf : ∀ i k, (r i).w k = f i)
    {ω : ι → ℕ → ℝ≥0∞} {c₂ : ℝ} (hω : ∀ᶠ i in l, ∑' k, ω i k = 1)
    (hK : ∀ᶠ i in l, ENNReal.ofReal (exp (-(c₂*(r i).scale))) ≤ ω i (r i).K)
    (hI : ∀ᶠ i in l, (∑' k, if k ∈ (r i).I then 0 else ω i k) ≤
      ENNReal.ofReal (exp (-(D*(r i).scale))))
    (F : ∀ i, (r i).Data → Measure (r i).Param) (hF : ∀ i y, IsProbabilityMeasure (F i y))
    (hD : c₂+(c₃+c₄+1) < D) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) {η : ℝ} (hη : 0 < η) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ i in l, (r i).P {y |
      ∃ z₁ ∈ region (weightedUpdate (mix (ω i) (r i).ρ) (f i y) (F i y)) (r i).d ((r i).c y) p 1,
      ∃ z₂ ∈ region (weightedUpdate (mix (ω i) (r i).ρ) (f i y) (F i y)) (r i).d ((r i).c y) p 1,
        L*(r i).e < (r i).d z₁ z₂} ≤ ENNReal.ofReal η := by
  have hw (i) : (r i).w = fun _ => f i := funext (hf i)
  have hε : 0 < η/2 := by positivity
  obtain ⟨C,hC,hc⟩ := h.center _ hε
  obtain ⟨T',M,hT,hR⟩ := h.exists_rows
  refine ⟨2*(T'+C),by positivity,?_⟩
  filter_upwards [hc,hR,h.base,hω,hK,hI,
    (tendsto_tail h hH (show 0 < D-(c₂+(c₃+c₄+1)) by linarith) (8/(1-p))).eventually_le_const
      (ENNReal.ofReal_pos.mpr hε)] with i h₁ ⟨φ,t,hg,hG⟩ h₂ hω hK hI h₄
  rw [hw i] at h₂ hG hg
  have hh := hierarchical_diameter_le (c := (r i).c) (C := C) (F i) hp h₂ hG hg hω hK hI
  rw [show 2*(T'*(r i).e+C*(r i).e) = 2*(T'+C)*(r i).e by ring] at hh
  exact hh.trans (half_budget_le hη h₁ h₄)

end NonparametricBayes.SieveCoverage
