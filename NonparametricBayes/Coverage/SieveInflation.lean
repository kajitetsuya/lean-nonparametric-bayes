/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SieveLocal

/-! # A single logarithmic inflation constant for the local event
Rousseau and Szabó, arXiv:1609.05067v4, Assumption A4 and Theorems 1 and 2, PDF pp. 9 and 11–14. The constant depends on the assumption constants and the error level alone. It serves every sample space, row, and truth. Losses near the truth are relative to a reference in each model, as in A4, so the bias of the model does not enter the budget. The band of good labels is an assumption here; the paper derives it from (7) and (9).
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

universe u₁ u₂

variable {X : Type u₁} {Y : Type u₂} [MeasurableSpace X] [MeasurableSpace Y]

/-- Regularity of the sieves, the semimetric, and the weights. For `best` to be the marginal
likelihood maximizer, `w` must use one normalization for all labels. -/
structure BaseRow (P : Measure Y) (w : ℕ → Y → X → ℝ≥0∞) (S : ℕ → Set X)
    (d : X → X → ℝ) : Prop where
  weight_measurable : ∀ i, Measurable (Function.uncurry (w i))
  weight_mean : ∀ i z, (∫⁻ y, w i y z ∂P) ≤ 1
  sieve_measurable : ∀ i, MeasurableSet (S i)
  distance_measurable : ∀ t, Measurable (fun z => d z t)
  triangle : ∀ t y z, d t z ≤ d t y+d y z
  symm : ∀ y z, d y z = d z y

/-- The assumptions used near the truth, in one row and at one truth. The weight `l i` is the
likelihood relative to a reference in model `i`. It differs from `w i` by a factor that depends
on the data and the label alone. The loss budget holds on all of `W i`. -/
structure LocalRow (κ v α q r a A C n e K : ℝ) (P : Measure Y) (ρ : ℕ → Measure X)
    (w l : ℕ → Y → X → ℝ≥0∞) (S W : ℕ → Set X) (G : Finset ℕ) (d : X → X → ℝ) (x : X) : Prop where
  relative_measurable : ∀ i ∈ G, Measurable (Function.uncurry (l i))
  relative : ∀ i ∈ G, ∀ᵐ y ∂P, ∃ b ∈ Ioo (0:ℝ≥0∞) ∞, ∀ z, w i y z = b*l i y z
  reference_measurable : ∀ i, MeasurableSet (W i)
  row_gt : 1 < n
  row_large : 1 ≤ log n
  oracle_pos : 0 < K
  rate_nonneg : 0 ≤ e
  rate_le : n*e^2 ≤ 2*K*log n
  good_lower : ∀ i ∈ G, a*K ≤ i
  good_card : (G.card:ℝ) ≤ A*K
  reference_ne : ∀ i ∈ G, ρ i (W i) ≠ 0
  reference_budget : ∀ i ∈ G, ∀ z ∈ W i,
    LogWeightBudget P (fun y => l i y z) (κ*i) (ENNReal.ofReal (v*i))
  ratio : ∀ i ∈ G, ∀ z ∈ S i, d x z ≤ (C+1)*e → ∀ δ ∈ Ioc (0:ℝ) r,
    ρ i (inside d z (δ*√(i/n)) (S i)) ≤ ENNReal.ofReal (q*exp (α*i*log δ))*ρ i (W i)

/-- A factor free of the parameter does not change the posterior. -/
theorem weightedUpdate_factor {μ F : Measure X} {f g : X → ℝ≥0∞} {b : ℝ≥0∞}
    (hb : b ∈ Ioo (0:ℝ≥0∞) ∞) (h : ∀ z, f z = b*g z) : weightedUpdate μ f F = weightedUpdate μ g F := by
  have hf : f = b • g := funext h
  have hi : (∫⁻ z, f z ∂μ) = b*∫⁻ z, g z ∂μ := by
    simp_rw [h]
    exact lintegral_const_mul' _ _ hb.2.ne
  have hm : ((∫⁻ z, f z ∂μ) ∈ Ioo 0 ∞) ↔ (∫⁻ z, g z ∂μ) ∈ Ioo 0 ∞ := by
    rw [hi]
    simp only [mem_Ioo,pos_iff_ne_zero,mul_ne_zero_iff,lt_top_iff_ne_top,ne_eq]
    constructor
    · rintro ⟨⟨_,h₁⟩,h₂⟩
      exact ⟨h₁,fun h => h₂ (by rw [h];exact ENNReal.mul_top hb.1.ne')⟩
    exact fun ⟨h₁,h₂⟩ => ⟨⟨hb.1.ne',h₁⟩,ENNReal.mul_ne_top hb.2.ne h₂⟩
  unfold weightedUpdate
  by_cases hg : (∫⁻ z, g z ∂μ) ∈ Ioo 0 ∞
  · rw [ite_eq_left hg,ite_eq_left (hm.mpr hg),hi,hf,withDensity_smul' _ _ hb.2.ne,smul_smul,
      ENNReal.mul_inv (Or.inl hb.1.ne') (Or.inl hb.2.ne),mul_right_comm,
      ENNReal.inv_mul_cancel hb.1.ne' hb.2.ne,one_mul]
  rw [ite_eq_right hg,ite_eq_right (mt hm.mp hg)]

theorem ae_evidence_lt {P : Measure Y} [IsProbabilityMeasure P] {ρ : ℕ → Measure X}
    [∀ i, IsProbabilityMeasure (ρ i)] {w : ℕ → Y → X → ℝ≥0∞}
    (hw : ∀ i, Measurable (Function.uncurry (w i)))
    (hu : ∀ i z, (∫⁻ y, w i y z ∂P) ≤ 1) : ∀ᵐ y ∂P, ∀ i, evidence (ρ i) (w i) y < ∞ := by
  rw [ae_all_iff]
  intro i
  refine ae_lt_top (hw i).lintegral_prod_right (ne_top_of_le_ne_top ENNReal.one_ne_top ?_)
  unfold evidence
  rw [lintegral_lintegral_swap (hw i).aemeasurable]
  exact (lintegral_mono (hu i)).trans_eq (by simp)

theorem exists_small_radius {β α q r a p : ℝ} (hα : 0 < α) (hq : 0 < q) (hr : 0 < r) (ha : 0 < a)
    (hp : 0 < p) : ∃ δ ∈ Ioc (0:ℝ) 1, ∃ t ∈ Ioc (0:ℝ) r, 2*δ*√(2/a) ≤ t ∧
      ∀ i : ℝ, 1 ≤ i → exp (β*i+(log q+α*i*log t)) ≤ p := by
  let M := β+|log (q/p)|
  let t := min r (exp (-(M+1)/α))
  have ht : 0 < t := lt_min hr (exp_pos _)
  have hs : 0 < 2*√(2/a) := by positivity
  refine ⟨min 1 (t/(2*√(2/a))),⟨lt_min one_pos (div_pos ht hs),min_le_left _ _⟩,t,
    ⟨ht,min_le_left _ _⟩,?_,fun i hi => ?_⟩
  · calc
      _ = min 1 (t/(2*√(2/a)))*(2*√(2/a)) := by ring
      _ ≤ _ := (le_div_iff₀ hs).mp (min_le_right _ _)
  have h := exp_le_exp.mp (factor_le (C := M) hα hi ht (min_le_right _ _))
  have hl := le_abs_self (log (q/p))
  rw [log_div hq.ne' hp.ne'] at hl
  refine (exp_le_exp.mpr ?_).trans_eq (exp_log hp)
  have hm := mul_le_mul_of_nonneg_left hi (abs_nonneg (log (q/p)))
  have he : M*i = β*i+|log (q/p)| * i := add_mul _ _ _
  rw [log_div hq.ne' hp.ne'] at hm he
  rw [he] at h
  linarith

theorem exists_local_inflation {κ v α q r a A C p β : ℝ} (hv : 0 ≤ v) (hα : 0 < α) (hq : 0 < q)
    (hr₀ : 0 < r) (ha : 0 < a) (hA : 0 ≤ A) (hp : 0 < p) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ∈ Ioc (0:ℝ) 1, ∀ {X : Type u₁} {Y : Type u₂} [MeasurableSpace X] [MeasurableSpace Y]
      {n e K : ℝ} {P : Measure Y} [IsProbabilityMeasure P]
      {ρ : ℕ → Measure X} [∀ i, IsProbabilityMeasure (ρ i)] {w l : ℕ → Y → X → ℝ≥0∞}
      {S W : ℕ → Set X} {G : Finset ℕ} {d : X → X → ℝ} {x : X} (c : Y → X),
      BaseRow P w S d → LocalRow κ v α q r a A C n e K P ρ w l S W G d x →
      P ({y | (C/δ*√(log n))*(δ*e/√(log n)) < d x (c y)} ∪
          localFailure ρ w S G d c (δ*e/√(log n)) p) ≤
        P {y | C*e < d x (c y)} +
          (ENNReal.ofReal ε + P (steep l S G d x ((C+1)*e) fun i => β*i)) := by
  let D := √(A*v/(a*ε))+1
  have hD : 0 < D := by positivity
  obtain ⟨δ,hδ,t,ht,hr,hh⟩ := exists_small_radius (β := β+κ+D) hα hq hr₀ ha (half_pos hp)
  refine ⟨δ,hδ,fun {X Y} _ _ {n e K P} _ {ρ} _ {w l S W G d x} c h₀ h => ?_⟩
  have hl := one_le_sqrt.mpr h.row_large
  have hl' := zero_lt_one.trans_le hl
  have hn := h.row_gt
  have hs : δ*e/√(log n) ≤ e :=
    div_le_of_le_mul₀ hl'.le h.rate_nonneg
      ((mul_le_of_le_one_left h.rate_nonneg hδ.2).trans (le_mul_of_one_le_right h.rate_nonneg hl))
  have he : (C/δ*√(log n))*(δ*e/√(log n)) = C*e := by
    have := hδ.1.ne'
    field_simp
  have hm : 0 < a*K := mul_pos ha h.oracle_pos
  have hi (i : ℕ) (hi : i ∈ G) : (1:ℝ) ≤ i := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp (hm.trans_le (h.good_lower i hi)))
  have hu : ∀ᵐ y ∂P, ∀ i ∈ G, ∃ b ∈ Ioo (0:ℝ≥0∞) ∞, ∀ z, w i y z = b*l i y z :=
    (ae_ball_iff G.countable_toSet).mpr h.relative
  have hf : ∀ᵐ y ∂P, ∀ i ∈ G, evidence (ρ i) (l i) y < ∞ := by
    filter_upwards [hu,ae_evidence_lt (ρ := ρ) h₀.weight_measurable h₀.weight_mean] with y hy he i
      hj
    obtain ⟨b,hb,ht⟩ := hy i hj
    refine lt_top_iff_ne_top.mpr fun hx => (he i).ne ?_
    unfold evidence at hx ⊢
    simp_rw [ht]
    rw [lintegral_const_mul' _ _ hb.2.ne,hx,ENNReal.mul_top hb.1.ne']
  have hk : P ({y | (C/δ*√(log n))*(δ*e/√(log n)) < d x (c y)} ∪
      localFailure ρ w S G d c (δ*e/√(log n)) p) ≤
      P ({y | (C/δ*√(log n))*(δ*e/√(log n)) < d x (c y)} ∪
        localFailure ρ l S G d c (δ*e/√(log n)) p) := by
    refine measure_mono_ae ?_
    filter_upwards [hu] with y hy hx
    refine hx.imp_right fun ⟨i,hj,hx⟩ => ⟨i,hj,?_⟩
    obtain ⟨b,hb,ht⟩ := hy i hj
    rwa [weightedUpdate_factor hb ht] at hx
  have hb := local_budget_le (P := P) (ρ := ρ) (w := l) (S := S) (W := W) (d := d) (x := x) (c := c)
    (L := C/δ*√(log n)) (R := C*e) (s := δ*e/√(log n)) (p := p) G (κ := κ) (v := v) (D := D)
    (m := a*K) (B := fun i => β*i) (V := fun i => log q+α*i*log t) (r := fun i => t*√(i/n))
    hm hv hD h.good_lower h.relative_measurable
    (fun i _ => h.reference_measurable i) h.reference_ne h.reference_budget
    hf h₀.sieve_measurable h₀.distance_measurable h₀.triangle h₀.symm he.ge
    (fun i hj => (relative_radius_le (zero_lt_one.trans_le (hi i hj)) hn ha hδ.1.le h.rate_nonneg
      h.rate_le (h.good_lower i hj)).trans (mul_le_mul_of_nonneg_right hr (sqrt_nonneg _)))
    (fun i hj z hz hd => by
      rw [exp_add,exp_log hq]
      exact h.ratio i hj z hz (hd.trans (by linarith)) t ht)
    (fun i hj => by
      have := hh i (hi i hj)
      refine le_of_eq_of_le (congrArg exp ?_) this
      ring)
  refine (hk.trans hb).trans (add_le_add le_rfl (add_le_add (ENNReal.ofReal_le_ofReal ?_) (measure_mono ?_)))
  · have hK := h.oracle_pos
    have hx : A*v/(a*ε) ≤ D^2 := by
      have := sq_sqrt (show 0 ≤ A*v/(a*ε) by positivity)
      nlinarith [sqrt_nonneg (A*v/(a*ε))]
    rw [div_le_iff₀ (by positivity)] at hx
    refine (mul_le_mul_of_nonneg_right h.good_card (by positivity)).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hx hK.le]
  rintro y ⟨i,hj,z,hz,hd,hu⟩
  exact ⟨i,hj,z,hz,hd.trans (by linarith),hu⟩

end NonparametricBayes.SieveCoverage
