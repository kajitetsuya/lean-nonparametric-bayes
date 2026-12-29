/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.GroupedPosterior
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Posterior contraction rates in the Wasserstein distance
Camerlenghi, Dolera, Favaro, and Mainini, arXiv:2201.12225v1, Theorem 3.1, in a corrected form. The sample space is totally bounded, and the posterior law is Lipschitz continuous in the empirical law. The expected distance between the posterior law and the point mass at the true law has a bound with three terms: the expected distance between the empirical law and the true law, a multiple of the size of the cells of a grid, and a term from the posterior means and variances of the masses of the cells given the grouped data.

There are two corrections. The paper uses the posterior law of the mass of one cell in a Bernoulli
model with the marginal prior law. In general, this is not the posterior law of the mass of the cell
given the counts of all cells. The means and variances here are those of the second law. The paper
also says that the last term can always be made to vanish. This is false: let the prior law be a
point mass at a law q that is not p₀ and dominates p₀. The posterior law does not change with the
data. See `fixed_posterior`, `risk_eq_cost`, and `WassersteinContraction.transport_le_wasserstein`.

There is one more assumption: the prior law charges the laws that charge all cells that p₀ charges. Without such an assumption the bound is false. The paper has a stronger assumption in Lemma A.1, p. 19, but not in the theorem.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Classical
namespace NonparametricBayes.WassersteinRates
open TransportDistance TransportGrid GroupedPosterior

section excess
variable {κ : Type*} [Fintype κ]

theorem abs_eq_excess {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) : ENNReal.ofReal |a.toReal-b.toReal| = (a-b)+(b-a) := by
  rcases le_total a b with h | h
  · rw [tsub_eq_zero_of_le h,zero_add,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono hb h)),ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,ENNReal.ofReal_toReal ha,ENNReal.ofReal_toReal hb]
  · rw [tsub_eq_zero_of_le h,add_zero,abs_of_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono ha h)),ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,ENNReal.ofReal_toReal ha,ENNReal.ofReal_toReal hb]

theorem weight_ne_top {u : κ → ℝ≥0∞} (hu : ∑ j, u j = 1) (j : κ) : u j ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top ((Finset.single_le_sum (f := u) (fun _ _ => zero_le) (Finset.mem_univ j)).trans_eq hu)

/-- The excess is one half of the sum of the absolute differences. -/
theorem excess_eq {u w : κ → ℝ≥0∞} (hu : ∑ j, u j = 1) (hw : ∑ j, w j = 1) : excess u w = 2⁻¹*∑ j, ENNReal.ofReal |(u j).toReal-(w j).toReal| := by
  have h : ∑ j, ENNReal.ofReal |(u j).toReal-(w j).toReal| = 2*excess u w := by
    rw [two_mul]
    nth_rw 2 [excess_comm hu hw]
    rw [excess,excess,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => abs_eq_excess (weight_ne_top hu j) (weight_ne_top hw j)
  rw [h,← mul_assoc,ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,one_mul]

/-- The mean absolute deviation from a point is bounded by the bias and the standard deviation. -/
theorem deviation_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f) (h₀ : ∀ ω, f ω ∈ Icc (0:ℝ) 1) (c : ℝ) :
    ∫⁻ ω, ENNReal.ofReal |f ω-c| ∂P ≤ ENNReal.ofReal |c-∫ ω, f ω ∂P|+ENNReal.ofReal √(∫ ω, (f ω-∫ ω, f ω ∂P)^2 ∂P) := by
  set m := ∫ ω, f ω ∂P
  have hi : Integrable f P := Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (h₀ ω).1]; exact (h₀ ω).2)
  have hL : MemLp (fun ω => |f ω-m|) 2 P := by
    refine MemLp.of_bound (continuous_abs.measurable.comp (hf.sub_const m)).aestronglyMeasurable (1+|m|) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_of_nonneg (h₀ ω).1]
    exact (h₀ ω).2
  have hj : Integrable (fun ω => |f ω-m|) P := hL.integrable one_le_two
  have h₂ : ∫ ω, |f ω-m| ∂P ≤ √(∫ ω, (f ω-m)^2 ∂P) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h₃ := ProbabilityTheory.variance_nonneg (fun ω => |f ω-m|) P
    rw [ProbabilityTheory.variance_eq_sub hL] at h₃
    have h₄ : ∫ ω, ((fun ω => |f ω-m|)^2) ω ∂P = ∫ ω, (f ω-m)^2 ∂P := integral_congr_ae (ae_of_all _ fun ω => sq_abs _)
    linarith
  calc _ ≤ ∫⁻ ω, (ENNReal.ofReal |c-m|+ENNReal.ofReal |f ω-m|) ∂P := lintegral_mono fun ω => by
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [abs_sub_comm c m,add_comm]
        exact abs_sub_le _ _ _
    _ = ENNReal.ofReal |c-m|+ENNReal.ofReal (∫ ω, |f ω-m| ∂P) := by
        rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,ofReal_integral_eq_lintegral_ofReal hj (ae_of_all _ fun ω => abs_nonneg _)]
    _ ≤ _ := add_le_add le_rfl (ENNReal.ofReal_le_ofReal h₂)

end excess

variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] {κ : Type*} [Fintype κ] {ι : Type*} [Fintype ι] {r : ℝ≥0∞} {p : ℝ}

/-- The relative frequencies of the cells. -/
def frequency (l : ι → κ) (j : κ) : ℝ≥0∞ := ∑ i, if l i = j then (Fintype.card ι : ℝ≥0∞)⁻¹ else 0

omit [Fintype κ] in
theorem cells_eq_frequency (G : Grid X κ r) (x : ι → X) : G.cells (empiricalLaw x) =
    frequency fun i => G.label (x i) := by
  funext j
  rw [Grid.cells,empiricalLaw,atoms,sum_apply,frequency]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_apply,Measure.dirac_apply' _ (G.measurable j),smul_eq_mul]
  by_cases h : G.label (x i) = j
  · rw [ite_eq_left h,indicator_of_mem (show x i ∈ G.label ⁻¹' {j} from h),Pi.one_apply,mul_one]
  · rw [ite_eq_right h,indicator_of_notMem (show x i ∉ G.label ⁻¹' {j} from h),mul_zero]

variable (G : Grid X κ r) (D : Measure (ProbabilityMeasure X))

/-- The posterior mean of the mass of a cell given the grouped data. -/
def cellMean (l : ι → κ) (j : κ) : ℝ := ∫ q, (G.cells (q : Measure X) j).toReal ∂grouped G D l

/-- The posterior variance of the mass of a cell given the grouped data. -/
def cellVariance (l : ι → κ) (j : κ) : ℝ := ∫ q, ((G.cells (q : Measure X) j).toReal-cellMean G D l j)^2 ∂grouped G D l

/-- The sum of the absolute differences between the relative frequencies and the posterior means. -/
def bias (l : ι → κ) : ℝ≥0∞ := ∑ j, ENNReal.ofReal |(frequency l j).toReal-cellMean G D l j|

/-- The sum of the posterior standard deviations. -/
def spread (l : ι → κ) : ℝ≥0∞ := ∑ j, ENNReal.ofReal √(cellVariance G D l j)

variable {G D}

omit [Fintype κ] in
theorem measurable_cell (j : κ) : Measurable fun q : ProbabilityMeasure X => G.cells (q : Measure X) j := (Measure.measurable_coe (G.measurable j)).comp measurable_subtypeVal

theorem lintegral_grouped_le [IsProbabilityMeasure D] {l : ι → κ} (hl : groupedEvidence G D l ≠ 0)
    (hf : ∑ j, frequency l j = 1) :
    ∫⁻ q, excess (G.cells (q : Measure X)) (frequency l) ∂grouped G D l ≤ 2⁻¹*(bias G D l+spread G D l) := by
  have := isProbabilityMeasure_grouped G D hl
  have m (j : κ) : Measurable fun q : ProbabilityMeasure X => (G.cells (q : Measure X) j).toReal := (measurable_cell j).ennreal_toReal
  have ma (j : κ) : Measurable fun q : ProbabilityMeasure X => ENNReal.ofReal |(G.cells (q : Measure X) j).toReal-(frequency l j).toReal| := (continuous_abs.measurable.comp ((m j).sub_const _)).ennreal_ofReal
  simp only [fun q : ProbabilityMeasure X => excess_eq (cells_sum G (q : Measure X)) hf]
  rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun j _ => ma j),lintegral_finsetSum _ fun j _ => ma j,bias,spread,← Finset.sum_add_distrib]
  refine mul_le_mul_right (Finset.sum_le_sum fun j _ => ?_) _
  refine deviation_le (m j) (fun q => ⟨ENNReal.toReal_nonneg,?_⟩) _
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)

variable [OpensMeasurableSpace X] [SecondCountableTopology X] [Nonempty ι]

/-- The second step. The risk of the posterior law given the grouped data. -/
theorem risk_grouped_le [IsProbabilityMeasure D] (ht : TotallyBounded (univ : Set X)) {C : ℝ≥0∞} (hC : ∀ x y : X, edist x y ≤ C) (hp : 1 ≤ p) (p₀ : ProbabilityMeasure X) (x : ι → X)
    (hx : groupedEvidence G D (fun i => G.label (x i)) ≠ 0) :
    risk p (grouped G D fun i => G.label (x i)) p₀ ≤ 2*r+wasserstein p (empiricalLaw x) (p₀ : Measure X)+C*(2⁻¹*(bias G D (fun i => G.label (x i))+spread G D fun i => G.label (x i)))^(1/p) := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  set l : ι → κ := fun i => G.label (x i)
  have hN := isProbabilityMeasure_grouped G D hx
  have hf : ∑ j, frequency l j = 1 := by rw [← cells_eq_frequency G x]; exact cells_sum G _
  let g (q : ProbabilityMeasure X) : ℝ≥0∞ := (C^p*excess (G.cells (q : Measure X)) (frequency l))^(1/p)
  have me : Measurable fun q : ProbabilityMeasure X => excess (G.cells (q : Measure X)) (frequency l) :=
    Finset.measurable_fun_sum _ fun j _ => (measurable_cell j).sub_const _
  have mg : Measurable g := (ENNReal.continuous_rpow_const (y := 1/p)).measurable.comp (me.const_mul (C^p))
  have h₁ (q : ProbabilityMeasure X) : cost p q p₀ ≤ (2*r+wasserstein p (empiricalLaw x) (p₀ : Measure X))+g q := by
    have i₁ : IsProbabilityMeasure ((q : Measure X).map G.round) := (Measure.isProbabilityMeasure_map_iff (measurable_round G).aemeasurable).mpr inferInstance
    have i₂ : IsProbabilityMeasure ((empiricalLaw x).map G.round) := (Measure.isProbabilityMeasure_map_iff (measurable_round G).aemeasurable).mpr inferInstance
    have h₂ := wasserstein_cells_le G hC hp₀ (q : Measure X) (empiricalLaw x)
    rw [cells_eq_frequency] at h₂
    have h₃ := wasserstein_round_le G hp₀ (empiricalLaw x)
    rw [wasserstein_comm] at h₃
    calc cost p q p₀ ≤ wasserstein p (q : Measure X) ((q : Measure X).map G.round)+(wasserstein p ((q : Measure X).map G.round) ((empiricalLaw x).map G.round)+(wasserstein p ((empiricalLaw x).map G.round) (empiricalLaw x)+wasserstein p (empiricalLaw x) (p₀ : Measure X))) :=
          (wasserstein_triangle ht hp _ _ _).trans (add_le_add le_rfl ((wasserstein_triangle ht hp _ _ _).trans (add_le_add le_rfl (wasserstein_triangle ht hp _ _ _))))
      _ ≤ r+(g q+(r+wasserstein p (empiricalLaw x) (p₀ : Measure X))) :=
        add_le_add (wasserstein_round_le G hp₀ _) (add_le_add h₂ (add_le_add h₃ le_rfl))
      _ = _ := by ring
  have h₄ (q : ProbabilityMeasure X) : g q^p = C^p*excess (G.cells (q : Measure X)) (frequency l) := by rw [← ENNReal.rpow_mul,one_div_mul_cancel hp₀.ne',ENNReal.rpow_one]
  calc _ ≤ (∫⁻ q, ((2*r+wasserstein p (empiricalLaw x) (p₀ : Measure X))+g q)^p ∂grouped G D l)^(1/p) :=
        ENNReal.rpow_le_rpow (lintegral_mono fun q => ENNReal.rpow_le_rpow (h₁ q) hp₀.le) (by positivity)
    _ ≤ (∫⁻ _, (2*r+wasserstein p (empiricalLaw x) (p₀ : Measure X))^p ∂grouped G D l)^(1/p)+(∫⁻ q, g q^p ∂grouped G D l)^(1/p) := ENNReal.lintegral_Lp_add_le measurable_const.aemeasurable mg.aemeasurable hp
    _ ≤ _ := by
      rw [root_const_eq hp₀]
      refine add_le_add le_rfl ?_
      simp only [h₄]
      rw [lintegral_const_mul _ me]
      calc _ ≤ (C^p*(2⁻¹*(bias G D l+spread G D l)))^(1/p) :=
             ENNReal.rpow_le_rpow (mul_le_mul_right (lintegral_grouped_le hx hf) _) (by positivity)
        _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),← ENNReal.rpow_mul,mul_one_div_cancel hp₀.ne',ENNReal.rpow_one]

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [Nonempty ι] in
/-- If the prior law charges the laws that charge all cells that the true law charges, then the grouped data have a positive marginal likelihood. -/
theorem evidence_ne_zero {p₀ : ProbabilityMeasure X} (hD : D {q | ∀ j, (p₀ : Measure X) (G.label ⁻¹' {j}) ≠ 0 → (q : Measure X) (G.label ⁻¹' {j}) ≠ 0} ≠ 0) :
    ∀ᵐ x ∂Measure.pi (fun _ : ι => (p₀ : Measure X)), groupedEvidence G D (fun i => G.label (x i)) ≠ 0 := by
  have h₁ : ∀ᵐ y ∂(p₀ : Measure X), (p₀ : Measure X) (G.label ⁻¹' {G.label y}) ≠ 0 := by
    rw [ae_iff]
    refine measure_mono_null (t := ⋃ j ∈ {j | (p₀ : Measure X) (G.label ⁻¹' {j}) = 0}, G.label ⁻¹' {j}) (fun y hy => ?_) ((measure_biUnion_null_iff (Set.toFinite _).countable).mpr fun j hj => hj)
    exact mem_iUnion₂.mpr ⟨G.label y,not_not.mp hy,rfl⟩
  have h₂ : ∀ᵐ x ∂Measure.pi (fun _ : ι => (p₀ : Measure X)), ∀ i, (p₀ : Measure X) (G.label ⁻¹' {G.label (x i)}) ≠ 0 :=
    ae_all_iff.mpr fun i => (measurePreserving_eval (fun _ : ι => (p₀ : Measure X)) i).quasiMeasurePreserving.ae h₁
  filter_upwards [h₂] with x hx h₀
  have h₃ := (lintegral_eq_zero_iff (measurable_groupedLikelihood G _)).mp h₀
  refine hD (measure_mono_null (fun q hq => ?_) (ae_iff.mp h₃))
  exact Finset.prod_ne_zero_iff.mpr fun i _ => hq _ (hx i)

variable {K : Kernel (ι → X) (ProbabilityMeasure X)} [IsMarkovKernel K] [IsProbabilityMeasure D]

/-- Theorem 3.1 of the paper in a corrected form. The risk is the Wasserstein distance on the space of laws between the posterior law and the point mass at the true law p₀. -/
theorem posterior_rate_le (ht : TotallyBounded (univ : Set X)) {C : ℝ≥0∞}
    (hC : ∀ x y : X, edist x y ≤ C) (hC' : C ≠ ⊤) (hp : 1 ≤ p) (hK : IsPosterior D (sampling ι X) K)
      {L : ℝ≥0∞}
    (hL : ∀ x y : ι → X, transport p (cost p) (K x) (K y) ≤ L*wasserstein p (empiricalLaw x) (empiricalLaw y)) (G : Grid X κ r) {p₀ : ProbabilityMeasure X}
    (hD : D {q | ∀ j, (p₀ : Measure X) (G.label ⁻¹' {j}) ≠ 0 → (q : Measure X) (G.label ⁻¹' {j}) ≠ 0} ≠ 0) :
    ∫⁻ x, risk p (K x) p₀ ∂Measure.pi (fun _ : ι => (p₀ : Measure X)) ≤ ∫⁻ x, wasserstein p (empiricalLaw x) (p₀ : Measure X) ∂Measure.pi (fun _ : ι => (p₀ : Measure X))+(2+L)*r
      +C*(2⁻¹*(∫⁻ x, bias G D (fun i => G.label (x i)) ∂Measure.pi (fun _ : ι => (p₀ : Measure X))+∫⁻ x, spread G D (fun i => G.label (x i)) ∂Measure.pi fun _ : ι => (p₀ : Measure X)))^(1/p) := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  set P := Measure.pi fun _ : ι => (p₀ : Measure X)
  let _ : MeasurableSpace κ := ⊤
  have ml : Measurable G.label := measurable_to_countable' G.measurable
  have mv : Measurable fun (x : ι → X) i => G.label (x i) := Measurable.of_eval fun i => ml.comp (measurable_pi_apply i)
  have md (f : (ι → κ) → ℝ≥0∞) : Measurable fun x : ι → X => f fun i => G.label (x i) := (Measurable.of_discrete (f := f)).comp mv
  let h (l : ι → κ) : ℝ≥0∞ := (2⁻¹*(bias G D l+spread G D l))^(1/p)
  have h₁ : ∀ᵐ x ∂P, risk p (K x) p₀ ≤ wasserstein p (empiricalLaw x) (p₀ : Measure X)+((2+L)*r+C*h fun i => G.label (x i)) := by
    filter_upwards [evidence_ne_zero hD] with x hx
    refine (risk_le_add_risk ht hC hC' hp hK hL G p₀ x hx).trans
        ((add_le_add le_rfl (risk_grouped_le ht hC hp p₀ x hx)).trans_eq ?_)
    ring
  have h₂ : ∫⁻ x, h (fun i => G.label (x i)) ∂P ≤ (∫⁻ x, 2⁻¹*(bias G D (fun i => G.label (x i))+spread G D fun i => G.label (x i)) ∂P)^(1/p) := by
    have h₃ := eLpNorm'_le_eLpNorm'_of_exponent_le zero_lt_one hp P (md h).aestronglyMeasurable
    simp only [eLpNorm',eNorm_eq_self,ENNReal.rpow_one,div_one] at h₃
    refine h₃.trans_eq (congrArg (fun t => t^(1/p)) (lintegral_congr fun x => ?_))
    change ((2⁻¹*(bias G D (fun i => G.label (x i))+spread G D fun i => G.label (x i)))^(1/p))^p = _
    rw [← ENNReal.rpow_mul,one_div_mul_cancel hp₀.ne',ENNReal.rpow_one]
  calc _ ≤ ∫⁻ x, (wasserstein p (empiricalLaw x) (p₀ : Measure X)+((2+L)*r+C*h fun i => G.label (x i))) ∂P := lintegral_mono_ae h₁
    _ = ∫⁻ x, wasserstein p (empiricalLaw x) (p₀ : Measure X) ∂P+(2+L)*r+C*∫⁻ x, h (fun i => G.label (x i)) ∂P := by
        have m₁ : Measurable fun x : ι → X => C*h fun i => G.label (x i) := (md h).const_mul C
        have m₂ : Measurable fun x : ι → X => (2+L)*r+C*h fun i => G.label (x i) := m₁.const_add _
        rw [lintegral_add_right _ m₂,lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,lintegral_const_mul _ (md h),add_assoc]
    _ ≤ _ := by
        refine add_le_add le_rfl (mul_le_mul_right (h₂.trans_eq ?_) _)
        have m₃ := md (bias G D)
        have m₄ : Measurable fun x : ι → X => bias G D (fun i => G.label (x i))+spread G D fun i => G.label (x i) := m₃.add (md (spread G D))
        rw [lintegral_const_mul _ m₄,lintegral_add_left m₃]

/-- The bound for the quantity (6) of the paper, which is the expected Wasserstein distance on the space of laws between the posterior law and the point mass at p₀. -/
theorem wasserstein_contraction_bound (ht : TotallyBounded (univ : Set X)) {C : ℝ≥0∞} (hC : ∀ x y : X, edist x y ≤ C) (hC' : C ≠ ⊤) (hp : 1 ≤ p) (hK : IsPosterior D (sampling ι X) K) {L : ℝ≥0∞}
    (hL : ∀ x y : ι → X, transport p (cost p) (K x) (K y) ≤ L*wasserstein p (empiricalLaw x) (empiricalLaw y)) (G : Grid X κ r) {p₀ : ProbabilityMeasure X}
    (hD : D {q | ∀ j, (p₀ : Measure X) (G.label ⁻¹' {j}) ≠ 0 → (q : Measure X) (G.label ⁻¹' {j}) ≠ 0} ≠ 0) :
    ∫⁻ x, transport p (cost p) (K x) (Measure.dirac p₀) ∂Measure.pi (fun _ : ι => (p₀ : Measure X)) ≤ ∫⁻ x, wasserstein p (empiricalLaw x) (p₀ : Measure X) ∂Measure.pi (fun _ : ι => (p₀ : Measure X))+(2+L)*r
      +C*(2⁻¹*(∫⁻ x, bias G D (fun i => G.label (x i)) ∂Measure.pi (fun _ : ι => (p₀ : Measure X))+∫⁻ x, spread G D (fun i => G.label (x i)) ∂Measure.pi fun _ : ι => (p₀ : Measure X)))^(1/p) :=
  (lintegral_mono fun x => transport_le_risk ht hC hC' hp (K x) p₀).trans
      (posterior_rate_le ht hC hC' hp hK hL G hD)

omit [Fintype κ] [Fintype ι] [IsProbabilityMeasure D] [Nonempty ι] [IsMarkovKernel K] in
/-- The definition of a contraction rate follows from a bound on the expected risk. -/
theorem rpow_le_lintegral_risk (ht : TotallyBounded (univ : Set X)) {C : ℝ≥0∞}
    (hC : ∀ x y : X, edist x y ≤ C) (hC' : C ≠ ⊤) (hp : 1 ≤ p) (p₀ : ProbabilityMeasure X)
      (P : Measure (ι → X)) (t η : ℝ≥0∞) :
    t*η^(1/p)*P {x | η ≤ K x {q | t ≤ cost p q p₀}} ≤ ∫⁻ x, risk p (K x) p₀ ∂P := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have mc := measurable_cost ht hC hC' hp p₀
  have mp : Measurable fun q => cost p q p₀^p := (ENNReal.continuous_rpow_const (y := p)).measurable.comp mc
  have mr : Measurable fun x => risk p (K x) p₀ := (ENNReal.continuous_rpow_const (y := 1/p)).measurable.comp mp.lintegral_kernel
  refine le_trans (mul_le_mul_right (measure_mono fun x hx => ?_) _) (mul_meas_ge_le_lintegral₀ mr.aemeasurable (t*η^(1/p)))
  have hx' : η ≤ K x {q | t ≤ cost p q p₀} := hx
  have h₁ : t^p*η ≤ ∫⁻ q, cost p q p₀^p ∂K x := by
    calc _ ≤ t^p*K x {q | t^p ≤ cost p q p₀^p} := mul_le_mul_right (hx'.trans (measure_mono fun q hq => ENNReal.rpow_le_rpow hq hp₀.le)) _
      _ ≤ _ := mul_meas_ge_le_lintegral₀ mp.aemeasurable _
  change t*η^(1/p) ≤ risk p (K x) p₀
  calc _ = (t^p*η)^(1/p) := by rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),← ENNReal.rpow_mul,mul_one_div_cancel hp₀.ne',ENNReal.rpow_one]
    _ ≤ _ := ENNReal.rpow_le_rpow h₁ (by positivity)

/-- A bound on the expected risk is a posterior contraction rate, as in Definition 2.1 of the paper. -/
theorem contraction_rate (ht : TotallyBounded (univ : Set X)) {C : ℝ≥0∞} (hC : ∀ x y : X, edist x y ≤ C) (hC' : C ≠ ⊤) (hp : 1 ≤ p) (p₀ : ProbabilityMeasure X) {K : ∀ n : ℕ, Kernel (Fin (n+1) → X) (ProbabilityMeasure X)} [∀ n, IsMarkovKernel (K n)]
    {ε M : ℕ → ℝ≥0∞} (hε : ∀ n, ε n ≠ 0) (hε' : ∀ n, ε n ≠ ⊤) (h : ∀ n, ∫⁻ x, risk p (K n x) p₀ ∂Measure.pi (fun _ : Fin (n+1) => (p₀ : Measure X)) ≤ ε n) (hM : Tendsto M atTop (𝓝 ⊤)) {η : ℝ≥0∞} (hη : η ≠ 0) :
    Tendsto (fun n => Measure.pi (fun _ : Fin (n+1) => (p₀ : Measure X)) {x | η ≤ K n x {q | M n*ε n ≤ cost p q p₀}}) atTop (𝓝 0) := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hη' : η^(1/p) ≠ 0 := fun h₀ => hη ((ENNReal.rpow_eq_zero_iff_of_pos (by positivity)).mp h₀)
  have h₁ : Tendsto (fun n => (M n*η^(1/p))⁻¹) atTop (𝓝 0) := by
    have h₂ := (ENNReal.Tendsto.mul_const (b := η^(1/p)) hM (Or.inl ENNReal.top_ne_zero)).inv
    rwa [ENNReal.top_mul hη',ENNReal.inv_top] at h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₁ (fun _ => zero_le) fun n => ?_
  refine ENNReal.le_inv_iff_mul_le.mpr ((ENNReal.mul_le_mul_iff_left (hε n) (hε' n)).mp ?_)
  rw [one_mul]
  refine le_trans (le_of_eq ?_)
      ((rpow_le_lintegral_risk ht hC hC' hp p₀ (Measure.pi fun _ : Fin (n+1) => (p₀ : Measure X))
        (M n*ε n) η).trans (h n))
  ring

omit [Nonempty ι] in
/-- The posterior law for a point mass as the prior law does not depend on the data. -/
theorem fixed_posterior {X : Type*} [MeasurableSpace X] (q : ProbabilityMeasure X) : IsPosterior (Measure.dirac q) (sampling ι X) (Kernel.const _ (Measure.dirac q)) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have m₀ : Measurable fun z : ProbabilityMeasure X × (ι → X) => f z.swap := hf.comp measurable_swap
  rw [lintegral_map hf measurable_swap,Measure.lintegral_compProd hf,Measure.lintegral_compProd m₀,Measure.dirac_bind (sampling ι X).measurable]
  have m : Measurable fun q' => ∫⁻ x, f (q',x).swap ∂sampling ι X q' := m₀.lintegral_kernel_prod_right'
  rw [lintegral_dirac' _ m]
  refine lintegral_congr fun x => ?_
  have m₁ : Measurable fun q' : ProbabilityMeasure X => f (x,q') := hf.comp measurable_prodMk_left
  rw [Kernel.const_apply,lintegral_dirac' _ m₁]
  rfl

omit [Fintype κ] [Nonempty ι] [Fintype ι] in
/-- The risk of this posterior law is the distance between the two laws for every sample size. If this distance is positive, the error terms in the paper do not vanish. -/
theorem risk_eq_cost (ht : TotallyBounded (univ : Set X)) {C : ℝ≥0∞} (hC : ∀ x y : X, edist x y ≤ C)
    (hC' : C ≠ ⊤) (hp : 1 ≤ p) (q p₀ : ProbabilityMeasure X) (x : ι → X) :
      risk p (Kernel.const (ι → X) (Measure.dirac q) x) p₀ = cost p q p₀ := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have mp : Measurable fun q => cost p q p₀^p := (ENNReal.continuous_rpow_const (y := p)).measurable.comp (measurable_cost ht hC hC' hp p₀)
  rw [risk,Kernel.const_apply,lintegral_dirac' _ mp,← ENNReal.rpow_mul,mul_one_div_cancel hp₀.ne',ENNReal.rpow_one]

end NonparametricBayes.WassersteinRates
end
