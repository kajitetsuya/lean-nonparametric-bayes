/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.WassersteinRates

/-! # Contraction of posterior laws in the Wasserstein distance
Camerlenghi, Dolera, Favaro, and Mainini, arXiv:2201.12225v1, Theorem 3.1, in a corrected form. The bound for the expected distance between the posterior law and the point mass at the true law is a posterior contraction rate. The grid, the size of its cells, and the Lipschitz constant can change with the sample size. The assumption of Lemma A.1 of the paper implies the assumption on the prior law here.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Classical
namespace NonparametricBayes.WassersteinContraction
open TransportDistance TransportGrid GroupedPosterior WassersteinRates

/-- The transport distance of a law to itself is zero if the cost is zero on the diagonal. -/
theorem transport_self {Y : Type*} [MeasurableSpace Y] {p : ℝ} (hp : 0 < p) {c : Y → Y → ℝ≥0∞} (hm : Measurable (Function.uncurry c)) (hc : ∀ y, c y y = 0) (μ : Measure Y) : transport p c μ μ = 0 := by
  have h :=
      transport_le_lintegral_rpow (p := p) (P := μ) (S := id) (T := id) measurable_id measurable_id
        hm
  rw [Measure.map_id] at h
  refine le_antisymm (h.trans (le_of_eq ?_)) zero_le
  simp only [id,hc,ENNReal.zero_rpow_of_pos hp,lintegral_zero]
  exact ENNReal.zero_rpow_of_pos (by positivity)

variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X] {p : ℝ}

omit [OpensMeasurableSpace X] in
/-- The distance of two laws is at most any bound on the distances of the points. -/
theorem wasserstein_le (hp : 0 < p) {C : ℝ≥0∞} (hC : ∀ x y : X, edist x y ≤ C) (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : wasserstein p μ ν ≤ C := by
  have h₁ : (μ.prod ν).map Prod.fst = μ := by rw [Measure.map_fst_prod,measure_univ,one_smul]
  have h₂ : (μ.prod ν).map Prod.snd = ν := by rw [Measure.map_snd_prod,measure_univ,one_smul]
  refine (transport_le (μ.prod ν) h₁ h₂).trans (le_trans ?_ (root_const_eq (μ := μ.prod ν) hp C).le)
  exact ENNReal.rpow_le_rpow (lintegral_mono fun z => ENNReal.rpow_le_rpow (hC _ _) hp.le) (by positivity)

/-- The risk is the Wasserstein distance on the space of laws to the point mass at p₀. -/
theorem risk_eq (ht : TotallyBounded (univ : Set X)) {C : ℝ≥0∞} (hC : ∀ x y : X, edist x y ≤ C) (hC' : C ≠ ⊤) (hp : 1 ≤ p) (R : Measure (ProbabilityMeasure X)) [IsProbabilityMeasure R] (p₀ : ProbabilityMeasure X) :
    risk p R p₀ = transport p (cost p) R (Measure.dirac p₀) := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  refine le_antisymm ?_ (transport_le_risk ht hC hC' hp R p₀)
  refine (risk_le ht hC hC' hp R (Measure.dirac p₀) p₀).trans_eq ?_
  have mp : Measurable fun q => cost p q p₀^p := (ENNReal.continuous_rpow_const (y := p)).measurable.comp (measurable_cost ht hC hC' hp p₀)
  have h : cost p p₀ p₀ = 0 := transport_self hp₀ measurable_edist (fun x => edist_self x) _
  rw [risk,lintegral_dirac' _ mp,h,ENNReal.zero_rpow_of_pos hp₀,ENNReal.zero_rpow_of_pos (by positivity),add_zero]

/-- The posterior law for a point mass as the prior law satisfies the Lipschitz condition for every constant. -/
theorem transport_le_wasserstein {ι : Type*} [Fintype ι] (ht : TotallyBounded (univ : Set X))
    {C : ℝ≥0∞} (hC : ∀ x y : X, edist x y ≤ C) (hC' : C ≠ ⊤) (hp : 1 ≤ p) (q : ProbabilityMeasure X)
      (L : ℝ≥0∞) (x y : ι → X) :
    transport p (cost p) (Kernel.const (ι → X) (Measure.dirac q) x) (Kernel.const (ι → X) (Measure.dirac q) y) ≤ L*wasserstein p (empiricalLaw x) (empiricalLaw y) := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  rw [Kernel.const_apply,Kernel.const_apply]
  have m : Measurable (Function.uncurry (cost (X := X) p)) := measurable_wasserstein ht hC hC' hp
  have h (q : ProbabilityMeasure X) : cost p q q = 0 := transport_self hp₀ measurable_edist (fun x => edist_self x) _
  exact (transport_self hp₀ m h _).le.trans zero_le

variable {κ : Type*} [Fintype κ] {ι : Type*} [Fintype ι] {r : ℝ≥0∞} {D : Measure (ProbabilityMeasure X)} {p₀ : ProbabilityMeasure X}

omit [OpensMeasurableSpace X] [SecondCountableTopology X] in
/-- The assumption of Lemma A.1 of the paper for a sample with as many observations as cells implies that the prior law charges the laws that charge all cells that the true law charges. -/
theorem measure_setOf_ne_ne_zero_of_dominated (G : Grid X κ r)
    (h : Measure.pi (fun _ : κ => (p₀ : Measure X)) ≪ D.bind (sampling κ X)) :
    D {q | ∀ j, (p₀ : Measure X) (G.label ⁻¹' {j}) ≠ 0 → (q : Measure X) (G.label ⁻¹' {j}) ≠ 0} ≠ 0 := by
  have h₀ : ∃ j, (p₀ : Measure X) (G.label ⁻¹' {j}) ≠ 0 := by
    by_contra! h₁
    have h₂ : (p₀ : Measure X) univ = 0 := by
      refine measure_mono_null (t := ⋃ j, G.label ⁻¹' {j}) (fun x _ => mem_iUnion.mpr ⟨G.label x,rfl⟩) (measure_iUnion_null h₁)
    rw [measure_univ] at h₂
    exact one_ne_zero h₂
  obtain ⟨j₀,hj₀⟩ := h₀
  let l (j : κ) : κ := if (p₀ : Measure X) (G.label ⁻¹' {j}) ≠ 0 then j else j₀
  have hl (j : κ) : (p₀ : Measure X) (G.label ⁻¹' {l j}) ≠ 0 := by
    unfold l
    split_ifs with hj
    · exact hj
    · exact hj₀
  intro hD
  have h₁ : D.bind (sampling κ X) (box G l) = 0 := by
    rw [Measure.bind_apply (measurableSet_box G l) (sampling κ X).aemeasurable]
    refine (lintegral_eq_zero_iff ((sampling κ X).measurable_coe (measurableSet_box G l))).mpr ?_
    refine ae_iff.mpr (measure_mono_null (t := {q : ProbabilityMeasure X | ∀ j, (p₀ : Measure X) (G.label ⁻¹' {j}) ≠ 0 → (q : Measure X) (G.label ⁻¹' {j}) ≠ 0}) (fun q hq j hj => ?_) hD)
    have h₂ :
        groupedLikelihood G l q ≠ 0 := by rw [← measure_sampling_box_eq_groupedLikelihood]; exact hq
    have h₃ := Finset.prod_ne_zero_iff.mp h₂ j (Finset.mem_univ j)
    have h₄ : l j = j := ite_eq_left hj
    rwa [h₄] at h₃
  have h₂ := h h₁
  rw [box_eq,Measure.pi_pi] at h₂
  exact Finset.prod_ne_zero_iff.mpr (fun j _ => hl j) h₂

/-- The bound of Theorem 3.1 of the paper, in the corrected form. -/
def rate (p : ℝ) (C L : ℝ≥0∞) (G : Grid X κ r) (D : Measure (ProbabilityMeasure X)) (ι : Type*) [Fintype ι] (p₀ : ProbabilityMeasure X) : ℝ≥0∞ :=
  ∫⁻ x, wasserstein p (empiricalLaw x) (p₀ : Measure X) ∂Measure.pi (fun _ : ι => (p₀ : Measure X))+(2+L)*r
    +C*(2⁻¹*(∫⁻ x, bias G D (fun i => G.label (x i)) ∂Measure.pi (fun _ : ι => (p₀ : Measure X))+∫⁻ x, spread G D (fun i => G.label (x i)) ∂Measure.pi fun _ : ι => (p₀ : Measure X)))^(1/p)

omit [OpensMeasurableSpace X] [SecondCountableTopology X] in
theorem rate_ne_zero {C L : ℝ≥0∞} (G : Grid X κ r) (hr : r ≠ 0) : rate p C L G D ι p₀ ≠ 0 := by
  have h : (2+L)*r ≠ 0 := mul_ne_zero (by simp) hr
  unfold rate
  exact fun h₀ => h (add_eq_zero.mp (add_eq_zero.mp h₀).1).2

omit [OpensMeasurableSpace X] in
theorem rate_ne_top [Nonempty ι] (hp : 0 < p) {C L : ℝ≥0∞} (hC : ∀ x y : X, edist x y ≤ C) (hC' : C ≠ ⊤) (hL : L ≠ ⊤) (G : Grid X κ r) (hr : r ≠ ⊤) : rate p C L G D ι p₀ ≠ ⊤ := by
  have h₁ (f : (ι → κ) → ℝ≥0∞) (hf : ∀ l, f l ≠ ⊤) : ∫⁻ x, f (fun i => G.label (x i)) ∂Measure.pi (fun _ : ι => (p₀ : Measure X)) ≠ ⊤ := by
    have h₂ : ∫⁻ x, f (fun i => G.label (x i)) ∂Measure.pi (fun _ : ι => (p₀ : Measure X)) ≤ ∫⁻ _, ∑ l, f l ∂Measure.pi (fun _ : ι => (p₀ : Measure X)) :=
      lintegral_mono fun x => Finset.single_le_sum (f := f) (fun _ _ => zero_le) (Finset.mem_univ _)
    rw [lintegral_const,measure_univ,mul_one] at h₂
    exact ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr fun l _ => hf l) h₂
  have h₂ := h₁ (bias G D) fun l => ENNReal.sum_ne_top.mpr fun j _ => ENNReal.ofReal_ne_top
  have h₃ := h₁ (spread G D) fun l => ENNReal.sum_ne_top.mpr fun j _ => ENNReal.ofReal_ne_top
  have h₄ : ∫⁻ x, wasserstein p (empiricalLaw x) (p₀ : Measure X) ∂Measure.pi (fun _ : ι => (p₀ : Measure X)) ≤ C := by
    refine (lintegral_mono fun x => wasserstein_le hp hC (empiricalLaw x) (p₀ : Measure X)).trans_eq ?_
    rw [lintegral_const,measure_univ,mul_one]
  have h₅ : (2+L)*r ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofNat_ne_top,hL⟩) hr
  have h₆ : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := by simp
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top hC' h₄,h₅⟩,ENNReal.mul_ne_top hC' (ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.mul_ne_top h₆ (ENNReal.add_ne_top.mpr ⟨h₂,h₃⟩)))⟩

/-- Theorem 3.1 of the paper in a corrected form. The bound is a posterior contraction rate at p₀ in the sense of Definition 2.1. The sample at the index n has n+1 observations. The bound need not tend to zero. The statement is informative only if it does. -/
theorem contraction (ht : TotallyBounded (univ : Set X)) {C : ℝ≥0∞} (hC : ∀ x y : X, edist x y ≤ C) (hC' : C ≠ ⊤) (hp : 1 ≤ p) [IsProbabilityMeasure D] {K : ∀ n : ℕ, Kernel (Fin (n+1) → X) (ProbabilityMeasure X)} [∀ n, IsMarkovKernel (K n)]
    (hK : ∀ n, IsPosterior D (sampling (Fin (n+1)) X) (K n)) {L : ℕ → ℝ≥0∞} (hL : ∀ n, ∀ x y : Fin (n+1) → X, transport p (cost p) (K n x) (K n y) ≤ L n*wasserstein p (empiricalLaw x) (empiricalLaw y)) (hL' : ∀ n, L n ≠ ⊤)
    {κ : ℕ → Type*} [∀ n, Fintype (κ n)] {r : ℕ → ℝ≥0∞} (hr : ∀ n, r n ≠ 0) (hr' : ∀ n, r n ≠ ⊤) (G : ∀ n, Grid X (κ n) (r n))
    (hD : ∀ n, D {q | ∀ j, (p₀ : Measure X) ((G n).label ⁻¹' {j}) ≠ 0 → (q : Measure X) ((G n).label ⁻¹' {j}) ≠ 0} ≠ 0) {M : ℕ → ℝ≥0∞} (hM : Tendsto M atTop (𝓝 ⊤)) {η : ℝ≥0∞} (hη : η ≠ 0) :
    Tendsto (fun n => Measure.pi (fun _ : Fin (n+1) => (p₀ : Measure X)) {x | η ≤ K n x {q | M n*rate p C (L n) (G n) D (Fin (n+1)) p₀ ≤ cost p q p₀}}) atTop (𝓝 0) :=
  contraction_rate ht hC hC' hp p₀ (fun n => rate_ne_zero (G n) (hr n)) (fun n => rate_ne_top (zero_lt_one.trans_le hp) hC hC' (hL' n) (G n) (hr' n))
    (fun n => posterior_rate_le ht hC hC' hp (hK n) (hL n) (G n) (hD n)) hM hη

end NonparametricBayes.WassersteinContraction
end
