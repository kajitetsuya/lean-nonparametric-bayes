/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.TransportDistance
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! # Transport between discrete laws, and measurability
Two laws on the same finite set of points have a transport distance of at most the diameter times a power of their total variation distance. On a totally bounded space with a finite diameter, the Wasserstein distance is therefore a measurable function of the two laws.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes.TransportGrid
open TransportDistance

section atoms
variable {Y : Type*} [MeasurableSpace Y] {κ : Type*} [Fintype κ]

/-- The law with the weights u at the points a. -/
def atoms (a : κ → Y) (u : κ → ℝ≥0∞) : Measure Y := ∑ j, u j • Measure.dirac (a j)

theorem atoms_univ (a : κ → Y) (u : κ → ℝ≥0∞) : atoms a u univ = ∑ j, u j := by
  rw [atoms,sum_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [smul_apply,smul_eq_mul,measure_univ,mul_one]

theorem atoms_add (a : κ → Y) (u v : κ → ℝ≥0∞) : atoms a u+atoms a v = atoms a (fun j => u j+v j) := by
  rw [atoms,atoms,atoms,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => (add_smul _ _ _).symm

theorem atoms_map {Z : Type*} [MeasurableSpace Z] {f : Y → Z} (hf : Measurable f) (a : κ → Y) (u : κ → ℝ≥0∞) : (atoms a u).map f = atoms (fun j => f (a j)) u := by
  ext s hs
  rw [Measure.map_apply hf hs,atoms,atoms,sum_apply,sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_apply,smul_apply,Measure.dirac_apply' _ hs,Measure.dirac_apply' _ (hf hs)]
  rfl

theorem lintegral_atoms {f : Y → ℝ≥0∞} (hf : Measurable f) (a : κ → Y) (u : κ → ℝ≥0∞) : ∫⁻ y, f y ∂atoms a u = ∑ j, u j*f (a j) := by
  rw [atoms,lintegral_finsetSum_measure]
  exact Finset.sum_congr rfl fun j _ => by rw [lintegral_smul_measure,lintegral_dirac' _ hf,smul_eq_mul]

/-- The mass that u has in excess of w. -/
def excess (u w : κ → ℝ≥0∞) : ℝ≥0∞ := ∑ j, (u j-w j)

theorem excess_comm {u w : κ → ℝ≥0∞} (hu : ∑ j, u j = 1) (hw : ∑ j, w j = 1) : excess u w = excess w u := by
  have h₁ : excess u w+∑ j, min (u j) (w j) = 1 := by
    rw [excess,← Finset.sum_add_distrib,← hu]
    exact Finset.sum_congr rfl fun j _ => tsub_add_min
  have h₂ : excess w u+∑ j, min (u j) (w j) = 1 := by
    rw [excess,← Finset.sum_add_distrib,← hw]
    exact Finset.sum_congr rfl fun j _ => by rw [min_comm]; exact tsub_add_min
  have h₃ : ∑ j, min (u j) (w j) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (h₁ ▸ le_add_self)
  exact (ENNReal.add_left_inj h₃).mp (h₁.trans h₂.symm)

/-- The transport distance of two laws on the same points is bounded by their total variation distance. -/
theorem transport_le {c : Y → Y → ℝ≥0∞} (hm : Measurable (Function.uncurry c)) (hc : ∀ y, c y y = 0)
    {C : ℝ≥0∞} (hC : ∀ x y, c x y ≤ C) {p : ℝ} (hp : 0 < p)
    (a : κ → Y) {u w : κ → ℝ≥0∞} (hu : ∑ j, u j = 1) (hw : ∑ j, w j = 1) : transport p c (atoms a u) (atoms a w) ≤ (C^p*excess u w)^(1/p) := by
  have ht := excess_comm hu hw
  have h1 : excess u w ≤ 1 := hu ▸ Finset.sum_le_sum fun j _ => tsub_le_self
  let ν := atoms a fun j => u j-w j
  let ν' := atoms a fun j => w j-u j
  have hν : ν univ = excess u w := atoms_univ _ _
  have hν' : ν' univ = excess u w := (atoms_univ _ _).trans ht.symm
  have fν : IsFiniteMeasure ν := ⟨by rw [hν]; exact h1.trans_lt ENNReal.one_lt_top⟩
  have fν' : IsFiniteMeasure ν' := ⟨by rw [hν']; exact h1.trans_lt ENNReal.one_lt_top⟩
  have cancel (ρ : Measure Y) (hρ : ρ univ = excess u w) : (excess u w)⁻¹ • excess u w • ρ = ρ := by
    by_cases h₀ : excess u w = 0
    · have h : ρ = 0 := Measure.measure_univ_eq_zero.mp (hρ.trans h₀)
      rw [h,smul_zero,smul_zero]
    · rw [smul_smul,ENNReal.inv_mul_cancel h₀ (h1.trans_lt ENNReal.one_lt_top).ne,one_smul]
  let γ : Measure (Y × Y) := atoms (fun j => (a j,a j)) (fun j => min (u j) (w j))+(excess u w)⁻¹ • ν.prod ν'
  have m : Measurable fun z : Y × Y => c z.1 z.2^p := (ENNReal.continuous_rpow_const (y := p)).measurable.comp hm
  refine (TransportDistance.transport_le γ ?_ ?_).trans (ENNReal.rpow_le_rpow ?_ (by positivity))
  · rw [Measure.map_add _ _ measurable_fst,atoms_map measurable_fst,Measure.map_smul,Measure.map_fst_prod,hν',cancel ν hν,atoms_add]
    · exact congrArg (atoms a) (funext fun j => by rw [add_comm]; exact tsub_add_min)
    · exact measurable_fst.aemeasurable
  · rw [Measure.map_add _ _ measurable_snd,atoms_map measurable_snd,Measure.map_smul,Measure.map_snd_prod,hν,cancel ν' hν',atoms_add]
    · exact congrArg (atoms a) (funext fun j => by rw [add_comm,min_comm]; exact tsub_add_min)
    · exact measurable_snd.aemeasurable
  · rw [lintegral_add_measure,lintegral_atoms m,lintegral_smul_measure]
    have h₀ : ∑ j, min (u j) (w j)*c (a j) (a j)^p = 0 := Finset.sum_eq_zero fun j _ => by rw [hc,ENNReal.zero_rpow_of_pos hp,mul_zero]
    rw [h₀,zero_add,smul_eq_mul]
    calc (excess u w)⁻¹*∫⁻ z, c z.1 z.2^p ∂ν.prod ν' ≤ (excess u w)⁻¹*(C^p*(excess u w*excess u w)) := by
          refine mul_le_mul_right ?_ _
          calc _ ≤ ∫⁻ _, C^p ∂ν.prod ν' := lintegral_mono fun z => ENNReal.rpow_le_rpow (hC _ _) hp.le
            _ = _ := by rw [lintegral_const,← univ_prod_univ,Measure.prod_prod,hν,hν']
      _ = C^p*((excess u w)⁻¹*excess u w*excess u w) := by ring
      _ ≤ C^p*excess u w := by
          refine mul_le_mul_right ?_ _
          exact (mul_le_mul_left (ENNReal.inv_mul_le_one _) _).trans_eq (one_mul _)

end atoms

section grid
variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] {κ : Type*} [Fintype κ] {r : ℝ≥0∞} {p : ℝ}

/-- The point of the cell. -/
def _root_.NonparametricBayes.TransportDistance.Grid.round (G : Grid X κ r) (x : X) : X := G.point (G.label x)

/-- The masses of the cells. -/
def _root_.NonparametricBayes.TransportDistance.Grid.cells (G : Grid X κ r) (μ : Measure X) (j : κ) : ℝ≥0∞ := μ (G.label ⁻¹' {j})

variable (G : Grid X κ r)

omit [Fintype κ] in
theorem edist_round_le (x : X) : edist x (G.round x) ≤ r := G.small _ _ (G.inside x).symm

theorem measurable_round : Measurable G.round := by
  intro s _
  have e : G.round ⁻¹' s = ⋃ j ∈ {j | G.point j ∈ s}, G.label ⁻¹' {j} := by
    ext x
    simp [Grid.round]
  rw [e]
  exact MeasurableSet.biUnion (Set.toFinite _).countable fun j _ => G.measurable j

theorem cells_sum (μ : Measure X) [IsProbabilityMeasure μ] : ∑ j, G.cells μ j = 1 := by
  have h := congrArg (fun m : Measure X => m univ) (G.sum_restrict measurable_id μ)
  change (∑ j, μ.restrict (id ⁻¹' (G.label ⁻¹' {j}))) univ = μ univ at h
  rw [sum_apply,measure_univ] at h
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
  rw [Measure.restrict_apply_univ]
  rfl

theorem map_round (μ : Measure X) : μ.map G.round = atoms G.point (G.cells μ) := by
  classical
  ext s hs
  have e : G.round ⁻¹' s = ⋃ j ∈ Finset.univ.filter (fun j => G.point j ∈ s), G.label ⁻¹' {j} := by
    ext x
    simp [Grid.round]
  rw [Measure.map_apply (measurable_round G) hs,e,measure_biUnion_finset (fun i _ j _ hij => Set.disjoint_left.mpr fun x (hx : G.label x = i) (hx' : G.label x = j) => hij (hx.symm.trans hx')) fun j _ => G.measurable j,Finset.sum_filter,atoms,sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_apply,Measure.dirac_apply' _ hs,smul_eq_mul]
  by_cases h : G.point j ∈ s
  · rw [ite_eq_left h,indicator_of_mem h,Pi.one_apply,mul_one]
    rfl
  · rw [ite_eq_right h,indicator_of_notMem h,mul_zero]

variable [OpensMeasurableSpace X] [SecondCountableTopology X]

omit [Fintype κ] in
theorem map_const_edist_le {f : X → X} (hf : Measurable f) (h : ∀ x, edist x (f x) ≤ r) (hp : 0 < p)
    (μ : Measure X) [IsProbabilityMeasure μ] : wasserstein p μ (μ.map f) ≤ r := by
  have h₁ :=
      transport_le_lintegral_rpow (p := p) (P := μ) (S := id) (T := f) measurable_id hf
        (measurable_edist (α := X))
  rw [Measure.map_id] at h₁
  refine h₁.trans (le_trans ?_ (root_const_eq (μ := μ) hp r).le)
  exact ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow (h x) hp.le) (by positivity)

/-- Rounding moves a law by at most the size of the cells. -/
theorem wasserstein_round_le (hp : 0 < p) (μ : Measure X) [IsProbabilityMeasure μ] :
    wasserstein p μ (μ.map G.round) ≤ r :=
      map_const_edist_le (measurable_round G) (edist_round_le G) hp μ

theorem wasserstein_cells_le {C : ℝ≥0∞} (hC : ∀ x y : X, edist x y ≤ C) (hp : 0 < p)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    wasserstein p (μ.map G.round) (ν.map G.round) ≤ (C^p*excess (G.cells μ) (G.cells ν))^(1/p) := by
  rw [map_round,map_round]
  exact transport_le measurable_edist edist_self hC hp _ (cells_sum G μ) (cells_sum G ν)

end grid

theorem tendsto_of_near {α : Type*} {l : Filter α} {f g : α → ℝ≥0∞} {y : ℝ≥0∞} (hg : Tendsto g l (𝓝 0)) (h₁ : ∀ x, f x ≤ y+g x) (h₂ : ∀ x, y ≤ f x+g x) : Tendsto f l (𝓝 y) := by
  have a : Tendsto (fun x => y-g x) l (𝓝 y) := by
    have h := ENNReal.Tendsto.sub (tendsto_const_nhds (x := y)) hg (Or.inr ENNReal.zero_ne_top)
    rwa [tsub_zero] at h
  have b : Tendsto (fun x => y+g x) l (𝓝 y) := by
    have h := (tendsto_const_nhds (x := y)).add hg
    rwa [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le a b (fun x => tsub_le_iff_right.mpr (h₂ x)) h₁

section measurability
variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X] {κ : Type*} [Fintype κ] {r : ℝ≥0∞} {p : ℝ}

/-- The weight vectors. -/
abbrev Weight (κ : Type*) [Fintype κ] : Type _ := ({u : κ → ℝ≥0∞ | ∑ j, u j = 1} : Set (κ → ℝ≥0∞))

instance isProbabilityMeasure_atoms (a : κ → X) (u : Weight κ) :
    IsProbabilityMeasure (atoms a u.1) := ⟨(atoms_univ a u.1).trans u.2⟩

theorem tendsto_excess {C : ℝ≥0∞} (hC : C ≠ ⊤) (hp : 0 < p) (u : Weight κ) : Tendsto (fun v : Weight κ => (C^p*excess v.1 u.1)^(1/p)) (𝓝 u) (𝓝 0) := by
  have hu (j : κ) : u.1 j ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ((Finset.single_le_sum (f := u.1) (fun _ _ => zero_le) (Finset.mem_univ j)).trans_eq u.2)
  have h₁ : Tendsto (fun v : Weight κ => excess v.1 u.1) (𝓝 u) (𝓝 0) := by
    have h : Tendsto (fun v : Weight κ => ∑ j, (v.1 j-u.1 j)) (𝓝 u) (𝓝 (∑ j, (u.1 j-u.1 j))) := by
      refine tendsto_finsetSum _ fun j _ => ENNReal.Tendsto.sub ?_ tendsto_const_nhds (Or.inl (hu j))
      exact ((continuous_apply j).comp continuous_subtypeVal).tendsto u
    have e : ∑ j, (u.1 j-u.1 j) = 0 := Finset.sum_eq_zero fun j _ => tsub_self _
    rw [e] at h
    exact h
  have h₂ := ENNReal.Tendsto.const_mul (a := C^p) h₁ (Or.inr (ENNReal.rpow_ne_top_of_nonneg hp.le hC))
  rw [mul_zero] at h₂
  have h₃ := (ENNReal.continuous_rpow_const (y := 1/p)).tendsto (0:ℝ≥0∞) |>.comp h₂
  rwa [ENNReal.zero_rpow_of_pos (by positivity)] at h₃

theorem continuous_atoms (h : TotallyBounded (univ : Set X)) {C : ℝ≥0∞} (hC : ∀ x y : X, edist x y ≤ C) (hC' : C ≠ ⊤) (hp : 1 ≤ p) (a : κ → X) :
    Continuous fun z : Weight κ × Weight κ => wasserstein p (atoms a z.1.1) (atoms a z.2.1) := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  refine continuous_iff_continuousAt.mpr fun z => ?_
  have hg : Tendsto (fun y : Weight κ × Weight κ => (C^p*excess y.1.1 z.1.1)^(1/p)+(C^p*excess y.2.1 z.2.1)^(1/p)) (𝓝 z) (𝓝 0) := by
    have h₁ := ((tendsto_excess hC' hp₀ z.1).comp (continuous_fst.tendsto z)).add ((tendsto_excess hC' hp₀ z.2).comp (continuous_snd.tendsto z))
    rwa [add_zero] at h₁
  have near (u v : Weight κ) : wasserstein p (atoms a u.1) (atoms a v.1) ≤
      (C^p*excess u.1 v.1)^(1/p) := transport_le measurable_edist edist_self hC hp₀ a u.2 v.2
  have near' (u v : Weight κ) : wasserstein p (atoms a u.1) (atoms a v.1) ≤ (C^p*excess v.1 u.1)^(1/p) := (near u v).trans_eq (by rw [excess_comm u.2 v.2])
  refine tendsto_of_near hg (fun y => ?_) fun y => ?_
  · calc _ ≤ wasserstein p (atoms a y.1.1) (atoms a z.1.1)+(wasserstein p (atoms a z.1.1) (atoms a z.2.1)+wasserstein p (atoms a z.2.1) (atoms a y.2.1)) :=
          (wasserstein_triangle h hp _ _ _).trans (add_le_add le_rfl (wasserstein_triangle h hp _ _ _))
      _ ≤ (C^p*excess y.1.1 z.1.1)^(1/p)+(wasserstein p (atoms a z.1.1) (atoms a z.2.1)+(C^p*excess y.2.1 z.2.1)^(1/p)) := add_le_add (near _ _) (add_le_add le_rfl (near' _ _))
      _ = _ := by ring
  · calc _ ≤ wasserstein p (atoms a z.1.1) (atoms a y.1.1)+(wasserstein p (atoms a y.1.1) (atoms a y.2.1)+wasserstein p (atoms a y.2.1) (atoms a z.2.1)) :=
          (wasserstein_triangle h hp _ _ _).trans (add_le_add le_rfl (wasserstein_triangle h hp _ _ _))
      _ ≤ (C^p*excess y.1.1 z.1.1)^(1/p)+(wasserstein p (atoms a y.1.1) (atoms a y.2.1)+(C^p*excess y.2.1 z.2.1)^(1/p)) := add_le_add (near' _ _) (add_le_add le_rfl (near _ _))
      _ = _ := by ring

/-- On a totally bounded space with a finite diameter, the Wasserstein distance is a measurable function of the two laws. -/
theorem measurable_wasserstein (h : TotallyBounded (univ : Set X)) {C : ℝ≥0∞} (hC : ∀ x y : X, edist x y ≤ C) (hC' : C ≠ ⊤) (hp : 1 ≤ p) :
    Measurable fun z : ProbabilityMeasure X × ProbabilityMeasure X => wasserstein p (z.1 : Measure X) (z.2 : Measure X) := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  rcases isEmpty_or_nonempty X with hX | hX
  · have hP : IsEmpty (ProbabilityMeasure X × ProbabilityMeasure X) := ⟨fun z => hX.elim (Classical.choice (z.1 : Measure X).nonempty_of_neZero)⟩
    exact measurable_of_empty _
  have hr (k : ℕ) : (0:ℝ≥0∞) < ((k:ℝ≥0∞)+1)⁻¹ := ENNReal.inv_pos.mpr (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top k,ENNReal.one_ne_top⟩)
  choose N G' using fun k => exists_grid h (hr k)
  let G (k : ℕ) := (G' k).some
  let f (k : ℕ) (z : ProbabilityMeasure X × ProbabilityMeasure X) := wasserstein p ((z.1 : Measure X).map (G k).round) ((z.2 : Measure X).map (G k).round)
  have hf (k : ℕ) : Measurable (f k) := by
    let w (q : ProbabilityMeasure X) : Weight (Fin (N k+1)) := ⟨(G k).cells q,cells_sum (G k) q⟩
    have hw : Measurable w := Measurable.subtype_mk (Measurable.of_eval fun j => (Measure.measurable_coe ((G k).measurable j)).comp measurable_subtypeVal)
    have e : f k = (fun z : Weight (Fin (N k+1)) × Weight (Fin (N k+1)) => wasserstein p (atoms (G k).point z.1.1) (atoms (G k).point z.2.1)) ∘ fun z => (w z.1,w z.2) := by
      funext z
      change wasserstein p _ _ = wasserstein p _ _
      rw [map_round,map_round]
    rw [e]
    exact (continuous_atoms h hC hC' hp _).measurable.comp ((hw.comp measurable_fst).prodMk (hw.comp measurable_snd))
  refine measurable_of_tendsto_metrizable hf (tendsto_pi_nhds.mpr fun z => ?_)
  have hg : Tendsto (fun k : ℕ => ((k:ℝ≥0∞)+1)⁻¹+((k:ℝ≥0∞)+1)⁻¹) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun k : ℕ => ((k:ℝ≥0∞)+1)⁻¹) atTop (𝓝 0) := by
      have h₂ := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
      refine h₂.congr fun k => ?_
      rw [Function.comp_apply,Nat.cast_add,Nat.cast_one]
    simpa only [add_zero] using h₁.add h₁
  have i₁ (k : ℕ) : IsProbabilityMeasure ((z.1 : Measure X).map (G k).round) := (Measure.isProbabilityMeasure_map_iff (measurable_round (G k)).aemeasurable).mpr inferInstance
  have i₂ (k : ℕ) : IsProbabilityMeasure ((z.2 : Measure X).map (G k).round) := (Measure.isProbabilityMeasure_map_iff (measurable_round (G k)).aemeasurable).mpr inferInstance
  have a₁ (k : ℕ) := wasserstein_round_le (G k) hp₀ (z.1 : Measure X)
  have a₂ (k : ℕ) := wasserstein_round_le (G k) hp₀ (z.2 : Measure X)
  refine tendsto_of_near hg (fun k => ?_) fun k => ?_
  · calc _ ≤ wasserstein p ((z.1 : Measure X).map (G k).round) (z.1 : Measure X)+(wasserstein p (z.1 : Measure X) (z.2 : Measure X)+wasserstein p (z.2 : Measure X) ((z.2 : Measure X).map (G k).round)) :=
          (wasserstein_triangle h hp _ _ _).trans (add_le_add le_rfl (wasserstein_triangle h hp _ _ _))
      _ ≤ ((k:ℝ≥0∞)+1)⁻¹+(wasserstein p (z.1 : Measure X) (z.2 : Measure X)+((k:ℝ≥0∞)+1)⁻¹) := add_le_add ((wasserstein_comm p _ _).trans_le (a₁ k)) (add_le_add le_rfl (a₂ k))
      _ = _ := by ring
  · calc _ ≤ wasserstein p (z.1 : Measure X) ((z.1 : Measure X).map (G k).round)+(wasserstein p ((z.1 : Measure X).map (G k).round) ((z.2 : Measure X).map (G k).round)+wasserstein p ((z.2 : Measure X).map (G k).round) (z.2 : Measure X)) :=
          (wasserstein_triangle h hp _ _ _).trans (add_le_add le_rfl (wasserstein_triangle h hp _ _ _))
      _ ≤ ((k:ℝ≥0∞)+1)⁻¹+(f k z+((k:ℝ≥0∞)+1)⁻¹) := add_le_add (a₁ k) (add_le_add le_rfl ((wasserstein_comm p _ _).trans_le (a₂ k)))
      _ = _ := by ring

end measurability

end NonparametricBayes.TransportGrid
end
