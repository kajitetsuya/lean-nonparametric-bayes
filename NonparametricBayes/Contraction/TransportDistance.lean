/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! # The Wasserstein distance
The Wasserstein distance of order p is the infimum of the L^p norms of the distance over all couplings. The triangle inequality holds on every totally bounded space. The proof glues two couplings over the cells of a finite grid, so the space need not be complete.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes.TransportDistance

section cost
variable {Y : Type*} [MeasurableSpace Y]

/-- The couplings of two measures. -/
def Coupling (μ ν : Measure Y) : Type _ := {γ : Measure (Y × Y) // γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν}

/-- The transport distance of order p for the cost c. -/
def transport (p : ℝ) (c : Y → Y → ℝ≥0∞) (μ ν : Measure Y) : ℝ≥0∞ := ⨅ γ : Coupling μ ν, (∫⁻ z, c z.1 z.2^p ∂γ.1)^(1/p)

variable {p : ℝ} {c : Y → Y → ℝ≥0∞} {μ ν : Measure Y}

theorem transport_le (γ : Measure (Y × Y)) (h₁ : γ.map Prod.fst = μ) (h₂ : γ.map Prod.snd = ν) : transport p c μ ν ≤ (∫⁻ z, c z.1 z.2^p ∂γ)^(1/p) :=
  iInf_le (fun γ : Coupling μ ν => (∫⁻ z, c z.1 z.2^p ∂γ.1)^(1/p)) ⟨γ,h₁,h₂⟩

theorem Coupling.isProbabilityMeasure_probability [IsProbabilityMeasure μ] (γ : Coupling μ ν) :
    IsProbabilityMeasure γ.1 := by
  have h : γ.1.map Prod.fst univ = μ univ := by rw [γ.2.1]
  rw [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ] at h
  exact ⟨h.trans measure_univ⟩

theorem transport_comm (hc : ∀ x y, c x y = c y x) (hm : Measurable (Function.uncurry c)) (μ ν : Measure Y) : transport p c μ ν ≤ transport p c ν μ := by
  refine le_iInf fun γ => ?_
  have m : Measurable fun z : Y × Y => c z.1 z.2^p := (ENNReal.continuous_rpow_const (y := p)).measurable.comp hm
  refine (transport_le (γ.1.map Prod.swap) ?_ ?_).trans (le_of_eq ?_)
  · rw [Measure.map_map measurable_fst measurable_swap]
    exact γ.2.2
  · rw [Measure.map_map measurable_snd measurable_swap]
    exact γ.2.1
  · rw [lintegral_map m measurable_swap]
    congr 1
    exact lintegral_congr fun z => by rw [Prod.fst_swap,Prod.snd_swap,hc]

/-- Two images of one law. -/
theorem transport_le_lintegral_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S T : Ω → Y}
    (hS : Measurable S) (hT : Measurable T) (hm : Measurable (Function.uncurry c)) :
    transport p c (P.map S) (P.map T) ≤ (∫⁻ ω, c (S ω) (T ω)^p ∂P)^(1/p) := by
  have m : Measurable fun z : Y × Y => c z.1 z.2^p := (ENNReal.continuous_rpow_const (y := p)).measurable.comp hm
  have h : Measurable fun ω => (S ω,T ω) := hS.prodMk hT
  refine (transport_le (P.map fun ω => (S ω,T ω)) ?_ ?_).trans (le_of_eq ?_)
  · rw [Measure.map_map measurable_fst h]
    rfl
  · rw [Measure.map_map measurable_snd h]
    rfl
  · rw [lintegral_map m h]

theorem root_const_eq [IsProbabilityMeasure μ] (hp : 0 < p) (r : ℝ≥0∞) : (∫⁻ _, r^p ∂μ)^(1/p) =
    r := by
  rw [lintegral_const,measure_univ,mul_one,← ENNReal.rpow_mul,mul_one_div_cancel hp.ne',ENNReal.rpow_one]

theorem transport_dirac_le (hm : Measurable (Function.uncurry c)) (y : Y) [IsProbabilityMeasure μ] : transport p c μ (Measure.dirac y) ≤ (∫⁻ x, c x y^p ∂μ)^(1/p) := by
  have h :=
      transport_le_lintegral_rpow (p := p) (P := μ) (S := id) (T := fun _ => y) measurable_id
        measurable_const hm
  rwa [Measure.map_id,Measure.map_const,measure_univ,one_smul] at h

/-- The transport distance to a point mass is an L^p norm. -/
theorem transport_dirac (hm : Measurable (Function.uncurry c)) {y : Y} (hy : MeasurableSet {y}) [IsProbabilityMeasure μ] : transport p c μ (Measure.dirac y) = (∫⁻ x, c x y^p ∂μ)^(1/p) := by
  refine le_antisymm (transport_dirac_le hm y) (le_iInf fun γ => le_of_eq ?_)
  have h : ∀ᵐ w ∂γ.1.map Prod.snd, w = y := by
    rw [γ.2.2]
    exact (ae_dirac_iff (p := fun w => w = y) hy).mpr rfl
  have h' : ∀ᵐ z ∂γ.1, z.2 = y := (ae_map_iff (p := fun w => w = y) measurable_snd.aemeasurable hy).mp h
  have m : Measurable fun x => c x y^p := (ENNReal.continuous_rpow_const (y := p)).measurable.comp (hm.comp measurable_prodMk_right)
  congr 1
  calc ∫⁻ x, c x y^p ∂μ = ∫⁻ x, c x y^p ∂γ.1.map Prod.fst := by rw [γ.2.1]
    _ = ∫⁻ z, c z.1 y^p ∂γ.1 := lintegral_map m measurable_fst
    _ = _ := lintegral_congr_ae (h'.mono fun z hz => by change c z.1 y^p = c z.1 z.2^p; rw [hz])

end cost

/-- A finite grid. Two points in the same cell have a distance of at most r, and every nonempty cell contains its own point. -/
structure Grid (X : Type*) [PseudoEMetricSpace X] [MeasurableSpace X] (κ : Type*) (r : ℝ≥0∞) where
  label : X → κ
  point : κ → X
  measurable : ∀ j, MeasurableSet (label ⁻¹' {j})
  inside : ∀ x, label (point (label x)) = label x
  small : ∀ x y, label x = label y → edist x y ≤ r

/-- Totally bounded spaces have finite grids. -/
theorem exists_grid {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [Nonempty X] (h : TotallyBounded (univ : Set X)) {r : ℝ≥0∞} (hr : 0 < r) :
    ∃ N : ℕ, Nonempty (Grid X (Fin (N+1)) r) := by
  classical
  obtain ⟨t,ht,hc⟩ := EMetric.totallyBounded_iff.mp h (r/2) (ENNReal.half_pos hr.ne')
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let l := ht.toFinset.toList
  let q (k : ℕ) : X := l.getD k x₀
  have hq (x : X) : ∃ k, k < l.length+1 ∧ edist x (q k) < r/2 := by
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hc (mem_univ x))
    obtain ⟨k,hk,e⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr (ht.mem_toFinset.mpr hy))
    refine ⟨k,Nat.lt_succ_of_lt hk,?_⟩
    have e' : q k = y := by simp only [q]; rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk]; exact e
    rw [e']
    exact hxy
  let f (x : X) : ℕ := Nat.find (hq x)
  have hf (x : X) : f x < l.length+1 ∧ edist x (q (f x)) < r/2 := Nat.find_spec (hq x)
  let lab (x : X) : Fin (l.length+1) := ⟨f x,(hf x).1⟩
  have hB (k : ℕ) : MeasurableSet {x : X | edist x (q k) < r/2} := Metric.isOpen_eball.measurableSet
  refine ⟨l.length,⟨⟨lab,fun j => if hj : ∃ x, lab x = j then hj.choose else x₀,fun j => ?_,fun x => ?_,fun x y hxy => ?_⟩⟩⟩
  · have e : lab ⁻¹' {j} = {x | edist x (q j) < r/2} ∩ ⋂ i : Fin j, {x | edist x (q i) < r/2}ᶜ := by
      ext x
      simp only [mem_preimage,mem_singleton_iff,mem_inter_iff,mem_iInter,mem_compl_iff]
      constructor
      · intro h
        have h' : f x = j := congrArg Fin.val h
        refine ⟨h' ▸ (hf x).2,fun i hi => ?_⟩
        have hlt : (i : ℕ) < f x := by rw [h']; exact i.2
        exact Nat.find_min (hq x) hlt ⟨i.2.trans j.2,hi⟩
      · rintro ⟨h₁,h₂⟩
        refine Fin.ext (le_antisymm (Nat.find_min' (hq x) ⟨j.2,h₁⟩) (le_of_not_gt fun hlt => ?_))
        exact h₂ ⟨f x,hlt⟩ (hf x).2
    rw [e]
    exact (hB j).inter (MeasurableSet.iInter fun i => (hB i).compl)
  · have hj : ∃ y, lab y = lab x := ⟨x,rfl⟩
    rw [dite_eq_left hj]
    exact hj.choose_spec
  · have h' : f x = f y := congrArg Fin.val hxy
    calc edist x y ≤ edist x (q (f x))+edist (q (f x)) y := edist_triangle _ _ _
      _ ≤ r/2+r/2 := add_le_add (hf x).2.le (by rw [h',edist_comm]; exact (hf y).2.le)
      _ = r := ENNReal.add_halves r

section triangle
variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X] {κ : Type*} [Fintype κ] {r : ℝ≥0∞} {p : ℝ}

/-- The Wasserstein distance of order p. -/
def wasserstein (p : ℝ) (μ ν : Measure X) : ℝ≥0∞ := transport p edist μ ν

omit [OpensMeasurableSpace X] [SecondCountableTopology X] in
theorem Grid.sum_restrict (G : Grid X κ r) {Ω : Type*} [MeasurableSpace Ω] {f : Ω → X} (hf : Measurable f) (γ : Measure Ω) : ∑ j, γ.restrict (f ⁻¹' (G.label ⁻¹' {j})) = γ := by
  classical
  ext s hs
  rw [sum_apply]
  simp only [Measure.restrict_apply hs]
  rw [← measure_biUnion_finset (fun i _ j _ hij => Set.disjoint_left.mpr fun x (hx : x ∈ s ∩ f ⁻¹' (G.label ⁻¹' {i})) (hx' : x ∈ s ∩ f ⁻¹' (G.label ⁻¹' {j})) => hij (hx.2.symm.trans hx'.2)) fun j _ => hs.inter (hf (G.measurable j))]
  congr 1
  ext x
  simp

/-- Two couplings that are glued over the cells of a grid. -/
def Grid.glue (G : Grid X κ r) (ν : Measure X) (γ₁ γ₂ : Measure (X × X)) : Measure ((X × X) × (X × X)) :=
  ∑ j, (ν (G.label ⁻¹' {j}))⁻¹ • (γ₁.restrict (Prod.snd ⁻¹' (G.label ⁻¹' {j}))).prod (γ₂.restrict (Prod.fst ⁻¹' (G.label ⁻¹' {j})))

variable {μ ν ρ : Measure X}

omit [OpensMeasurableSpace X] [SecondCountableTopology X] in
theorem Grid.glue_fst (G : Grid X κ r) [IsProbabilityMeasure ν] {γ₁ γ₂ : Measure (X × X)} [IsFiniteMeasure γ₁] [IsFiniteMeasure γ₂] (h₁ : γ₁.map Prod.snd = ν) (h₂ : γ₂.map Prod.fst = ν) : (G.glue ν γ₁ γ₂).map Prod.fst = γ₁ := by
  refine Eq.trans ?_ (G.sum_restrict measurable_snd γ₁)
  ext s hs
  rw [Measure.map_apply measurable_fst hs,Grid.glue,sum_apply,sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : Prod.fst ⁻¹' s = s ×ˢ (univ : Set (X × X)) := by ext z; simp
  have h₃ : γ₂ (Prod.fst ⁻¹' (G.label ⁻¹' {j})) = ν (G.label ⁻¹' {j}) := by rw [← h₂,Measure.map_apply measurable_fst (G.measurable j)]
  rw [smul_apply,smul_eq_mul,e,Measure.prod_prod,Measure.restrict_apply_univ,h₃]
  by_cases h₀ : ν (G.label ⁻¹' {j}) = 0
  · have h₄ : γ₁ (Prod.snd ⁻¹' (G.label ⁻¹' {j})) = 0 := by rw [← h₀,← h₁,Measure.map_apply measurable_snd (G.measurable j)]
    rw [h₀,Measure.restrict_zero_set h₄]
    simp
  · rw [mul_left_comm,ENNReal.inv_mul_cancel h₀ (measure_ne_top _ _),mul_one]

omit [OpensMeasurableSpace X] [SecondCountableTopology X] in
theorem Grid.glue_snd (G : Grid X κ r) [IsProbabilityMeasure ν] {γ₁ γ₂ : Measure (X × X)} [IsFiniteMeasure γ₁] [IsFiniteMeasure γ₂] (h₁ : γ₁.map Prod.snd = ν) (h₂ : γ₂.map Prod.fst = ν) : (G.glue ν γ₁ γ₂).map Prod.snd = γ₂ := by
  refine Eq.trans ?_ (G.sum_restrict measurable_fst γ₂)
  ext s hs
  rw [Measure.map_apply measurable_snd hs,Grid.glue,sum_apply,sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : Prod.snd ⁻¹' s = (univ : Set (X × X)) ×ˢ s := by ext z; simp
  have h₃ : γ₁ (Prod.snd ⁻¹' (G.label ⁻¹' {j})) = ν (G.label ⁻¹' {j}) := by rw [← h₁,Measure.map_apply measurable_snd (G.measurable j)]
  rw [smul_apply,smul_eq_mul,e,Measure.prod_prod,Measure.restrict_apply_univ,h₃]
  by_cases h₀ : ν (G.label ⁻¹' {j}) = 0
  · have h₄ : γ₂ (Prod.fst ⁻¹' (G.label ⁻¹' {j})) = 0 := by rw [← h₀,← h₂,Measure.map_apply measurable_fst (G.measurable j)]
    rw [h₀,Measure.restrict_zero_set h₄]
    simp
  · rw [← mul_assoc,ENNReal.inv_mul_cancel h₀ (measure_ne_top _ _),one_mul]

omit [OpensMeasurableSpace X] [SecondCountableTopology X] in
theorem Grid.ae_label_eq_label (G : Grid X κ r) (ν : Measure X) (γ₁ γ₂ : Measure (X × X))
    [IsFiniteMeasure γ₁] [IsFiniteMeasure γ₂] : ∀ᵐ z ∂G.glue ν γ₁ γ₂, G.label z.1.2 =
      G.label z.2.1 := by
  rw [ae_iff,Grid.glue,sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [smul_apply,smul_eq_mul]
  refine mul_eq_zero_of_right _ ?_
  have h₁ : ∀ᵐ x ∂γ₁.restrict (Prod.snd ⁻¹' (G.label ⁻¹' {j})), G.label x.2 = j := ae_restrict_mem (measurable_snd (G.measurable j))
  have h₂ : ∀ᵐ y ∂γ₂.restrict (Prod.fst ⁻¹' (G.label ⁻¹' {j})), G.label y.1 = j := ae_restrict_mem (measurable_fst (G.measurable j))
  have h₃ := (Measure.quasiMeasurePreserving_fst (μ := γ₁.restrict (Prod.snd ⁻¹' (G.label ⁻¹' {j}))) (ν := γ₂.restrict (Prod.fst ⁻¹' (G.label ⁻¹' {j})))).ae h₁
  have h₄ := (Measure.quasiMeasurePreserving_snd (μ := γ₁.restrict (Prod.snd ⁻¹' (G.label ⁻¹' {j}))) (ν := γ₂.restrict (Prod.fst ⁻¹' (G.label ⁻¹' {j})))).ae h₂
  exact ae_iff.mp (h₃.mp (h₄.mono fun z hz hz' => hz'.trans hz.symm))

/-- The triangle inequality up to the size of the cells of a grid. -/
theorem Grid.triangle (G : Grid X κ r) (hp : 1 ≤ p) (μ ν ρ : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    wasserstein p μ ρ ≤ wasserstein p μ ν+(r+wasserstein p ν ρ) := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  unfold wasserstein
  conv_rhs => unfold transport
  rw [ENNReal.iInf_add]
  refine le_iInf fun γ₁ => ?_
  rw [ENNReal.add_iInf,ENNReal.add_iInf]
  refine le_iInf fun γ₂ => ?_
  have i₁ := γ₁.isProbabilityMeasure_probability
  have i₂ := γ₂.isProbabilityMeasure_probability
  set Γ := G.glue ν γ₁.1 γ₂.1
  have hf : Γ.map Prod.fst = γ₁.1 := G.glue_fst γ₁.2.2 γ₂.2.1
  have hs : Γ.map Prod.snd = γ₂.1 := G.glue_snd γ₁.2.2 γ₂.2.1
  have i₃ : IsProbabilityMeasure Γ := by
    have h : Γ.map Prod.fst univ = γ₁.1 univ := by rw [hf]
    rw [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ] at h
    exact ⟨h.trans measure_univ⟩
  have me : Measurable fun z : X × X => edist z.1 z.2 := measurable_edist
  have m₁ : Measurable fun z : (X × X) × (X × X) => edist z.1.1 z.1.2 := me.comp measurable_fst
  have m₂ : Measurable fun z : (X × X) × (X × X) => edist z.2.1 z.2.2 := me.comp measurable_snd
  have m₃ : Measurable fun z : X × X => edist z.1 z.2^p := (ENNReal.continuous_rpow_const (y := p)).measurable.comp me
  have e₁ : ∫⁻ z, edist z.1.1 z.1.2^p ∂Γ = ∫⁻ z, edist z.1 z.2^p ∂γ₁.1 := by rw [← hf,lintegral_map m₃ measurable_fst]
  have e₂ : ∫⁻ z, edist z.2.1 z.2.2^p ∂Γ = ∫⁻ z, edist z.1 z.2^p ∂γ₂.1 := by rw [← hs,lintegral_map m₃ measurable_snd]
  have h₀ : μ = Γ.map fun z => z.1.1 := by
    rw [← γ₁.2.1,← hf,Measure.map_map measurable_fst measurable_fst]
    rfl
  have h₀' : ρ = Γ.map fun z => z.2.2 := by
    rw [← γ₂.2.2,← hs,Measure.map_map measurable_snd measurable_snd]
    rfl
  calc transport p edist μ ρ = transport p edist (Γ.map fun z => z.1.1) (Γ.map fun z => z.2.2) := by rw [← h₀,← h₀']
    _ ≤ (∫⁻ z, edist z.1.1 z.2.2^p ∂Γ)^(1/p) :=
      transport_le_lintegral_rpow measurable_fst.fst measurable_snd.snd measurable_edist
    _ ≤ (∫⁻ z, (edist z.1.1 z.1.2+(r+edist z.2.1 z.2.2))^p ∂Γ)^(1/p) := by
        refine ENNReal.rpow_le_rpow
            (lintegral_mono_ae ((G.ae_label_eq_label ν γ₁.1 γ₂.1).mono fun z hz => ?_))
              (by positivity)
        refine ENNReal.rpow_le_rpow ?_ hp₀.le
        exact (edist_triangle4 _ z.1.2 z.2.1 _).trans (by rw [add_assoc]; exact add_le_add le_rfl (add_le_add (G.small _ _ hz) le_rfl))
    _ ≤ (∫⁻ z, edist z.1.1 z.1.2^p ∂Γ)^(1/p)+((∫⁻ _, r^p ∂Γ)^(1/p)+(∫⁻ z, edist z.2.1 z.2.2^p ∂Γ)^(1/p)) :=
        (ENNReal.lintegral_Lp_add_le m₁.aemeasurable (measurable_const.add m₂).aemeasurable hp).trans (add_le_add le_rfl (ENNReal.lintegral_Lp_add_le measurable_const.aemeasurable m₂.aemeasurable hp))
    _ = _ := by rw [e₁,e₂,root_const_eq hp₀]

end triangle

/-- The triangle inequality on a totally bounded space. -/
theorem wasserstein_triangle {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X] (h : TotallyBounded (univ : Set X)) {p : ℝ} (hp : 1 ≤ p) (μ ν ρ : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    wasserstein p μ ρ ≤ wasserstein p μ ν+wasserstein p ν ρ := by
  have hX : Nonempty X := μ.nonempty_of_neZero
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨N,⟨G⟩⟩ := exists_grid h (ENNReal.coe_pos.mpr hε)
  calc _ ≤ _ := G.triangle hp μ ν ρ
    _ = _ := by ring

theorem wasserstein_comm {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X] (p : ℝ) (μ ν : Measure X) : wasserstein p μ ν = wasserstein p ν μ :=
  le_antisymm (transport_comm edist_comm measurable_edist μ ν) (transport_comm edist_comm measurable_edist ν μ)

end NonparametricBayes.TransportDistance
end
