/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.SpeciesSampling.MeasureLaplace
public import NonparametricBayes.SpeciesSampling.SpeciesPosterior

/-! # Repeated picks from a Poisson random measure
GV (2017), Section 14.7, p. 484. Points are picked one after the other from a Poisson random measure, with weights u. The mean is a sum over the ways in which the picks can coincide. For each of them the different picks have the law of the intensity, and they are added to an independent Poisson random measure.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.PoissonPicks
open FinitePoisson SpeciesSampling

variable {Z : Type*} [MeasurableSpace Z] {u : Z → ℝ≥0}

/-- The total weight of a measure. -/
def size (u : Z → ℝ≥0) (N : Measure Z) : ℝ≥0∞ := ∫⁻ z, u z ∂N

theorem measurable_size (hu : Measurable u) : Measurable (size u) := Measure.measurable_lintegral hu.coe_nnreal_ennreal

theorem measurable_weighted (hu : Measurable u) : Measurable fun N : Measure Z => N.withDensity fun z => (u z : ℝ≥0∞) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  simp_rw [withDensity_apply _ hA,← lintegral_indicator hA]
  exact Measure.measurable_lintegral (hu.coe_nnreal_ennreal.indicator hA)

/-- The weighted measure, as a kernel. It is zero if the total weight is infinite. -/
def sized (hu : Measurable u) : Kernel (Measure Z) Z := selfKernel.comap (fun N : Measure Z => N.withDensity fun z => (u z : ℝ≥0∞)) (measurable_weighted hu)

instance (hu : Measurable u) : IsSFiniteKernel (sized hu) := by unfold sized; infer_instance

theorem lintegral_sized (hu : Measurable u) {N : Measure Z} (hN : size u N < ⊤) {f : Z → ℝ≥0∞} (hf : Measurable f) : ∫⁻ z, f z ∂sized hu N = ∫⁻ z, u z*f z ∂N := by
  have h₁ : (N.withDensity fun z => (u z : ℝ≥0∞)) univ < ⊤ := by
    rw [withDensity_apply _ .univ,Measure.restrict_univ]
    exact hN
  rw [sized,Kernel.comap_apply,selfKernel_apply h₁,lintegral_withDensity_eq_lintegral_mul _ hu.coe_nnreal_ennreal hf]
  rfl

theorem mecke_sized_eq (hu : Measurable u) {ν : Measure Z} [SFinite ν]
    (hs : ∀ᵐ N ∂PoissonProcess.law ν, size u N < ⊤) {G : Z × Measure Z → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ N, ∫⁻ z, G (z,N) ∂sized hu N ∂PoissonProcess.law ν = ∫⁻ z, u z*∫⁻ N, G (z,Measure.dirac z+N) ∂PoissonProcess.law ν ∂ν := by
  have h₁ : Measurable fun N : Measure Z => ∫⁻ z, G (z,N) ∂sized hu N :=
    Measurable.lintegral_kernel_prod_right' (f := fun p : Measure Z × Z => G (p.2,p.1)) (hG.comp measurable_swap)
  have h₂ : Measurable fun p : Z × Measure Z => (u p.1 : ℝ≥0∞)*G p := (hu.coe_nnreal_ennreal.comp measurable_fst).mul hG
  have h₃ := PoissonProcess.lintegral_parts_eq_lintegral_law ν h₂
  have h₄ : ∀ᵐ ω ∂PoissonProcess.parts ν, size u (Measure.sum ω) < ⊤ := ae_of_ae_map PoissonProcess.measurable_sum.aemeasurable hs
  have h₅ : ∫⁻ N, ∫⁻ z, G (z,N) ∂sized hu N ∂PoissonProcess.law ν = ∫⁻ ω, ∫⁻ z, u z*G (z,Measure.sum ω) ∂Measure.sum ω ∂PoissonProcess.parts ν := by
    rw [PoissonProcess.law,lintegral_map h₁ PoissonProcess.measurable_sum]
    exact lintegral_congr_ae (h₄.mono fun ω hω => lintegral_sized hu hω (hG.comp measurable_prodMk_right))
  rw [h₅,h₃]
  have h₆ : Measurable fun p : Z × Measure Z => G (p.1,Measure.dirac p.1+p.2) := hG.comp (measurable_fst.prodMk ((Measure.measurable_dirac.comp measurable_fst).add measurable_snd))
  have h₇ : Measurable fun p : Measure Z × Z => (u p.2 : ℝ≥0∞)*G (p.2,Measure.dirac p.2+p.1) := (hu.coe_nnreal_ennreal.comp measurable_snd).mul (h₆.comp measurable_swap)
  rw [lintegral_lintegral_swap h₇.aemeasurable]
  refine lintegral_congr fun z => ?_
  have h₈ : Measurable fun N : Measure Z => G (z,Measure.dirac z+N) := h₆.comp measurable_prodMk_left
  exact lintegral_const_mul (u z : ℝ≥0∞) h₈

/-- The integral over n picks with weights u. -/
def picks (hu : Measurable u) : ∀ {n : ℕ}, ((Fin n → Z) → ℝ≥0∞) → Measure Z → ℝ≥0∞
  | 0, F, _ => F Fin.elim0
  | _+1, F, N => picks hu (fun z => ∫⁻ x, F (Fin.snoc (α := fun _ => Z) z x) ∂sized hu N) N

theorem measurable_snoc (n : ℕ) : Measurable fun p : (Fin n → Z) × Z => (Fin.snoc (α := fun _ => Z) p.1 p.2 : Fin (n+1) → Z) := by
  refine Measurable.of_eval fun i => ?_
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [Fin.snoc_last]
    exact measurable_snd
  · simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply i).comp measurable_fst

theorem measurable_inner (hu : Measurable u) {n : ℕ} {F : (Fin (n+1) → Z) × Measure Z → ℝ≥0∞} (hF : Measurable F) : Measurable fun p : (Fin n → Z) × Measure Z => ∫⁻ x, F (Fin.snoc (α := fun _ => Z) p.1 x,p.2) ∂sized hu p.2 := by
  let κ : Kernel ((Fin n → Z) × Measure Z) Z := (sized hu).comap Prod.snd measurable_snd
  have h : Measurable fun q : ((Fin n → Z) × Measure Z) × Z => F (Fin.snoc (α := fun _ => Z) q.1.1 q.2,q.1.2) := hF.comp (((measurable_snoc n).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk (measurable_snd.comp measurable_fst))
  exact h.lintegral_kernel_prod_right' (κ := κ)

theorem measurable_picks (hu : Measurable u) {n : ℕ} {F : (Fin n → Z) × Measure Z → ℝ≥0∞} (hF : Measurable F) : Measurable fun N => picks hu (fun z => F (z,N)) N := by
  induction n with
  | zero => exact hF.comp (measurable_const.prodMk measurable_id)
  | succ n ih => exact ih (measurable_inner hu hF)

variable [Nonempty Z]

/-- A finite list of points, extended by a fixed point. -/
def place (K : ℕ) (y : Fin K → Z) (k : ℕ) : Z := if h : k < K then y ⟨k,h⟩ else Classical.arbitrary Z

omit [MeasurableSpace Z] in
theorem place_of_lt {K k : ℕ} (h : k < K) (y : Fin K → Z) : place K y k = y ⟨k,h⟩ := dite_eq_left h

theorem measurable_place (K k : ℕ) : Measurable fun y : Fin K → Z => place K y k := by
  by_cases h : k < K
  · simp only [place_of_lt h]
    exact measurable_pi_apply _
  · simp only [place,dite_eq_right h]
    exact measurable_const

omit [MeasurableSpace Z] in
theorem place_insert {K : ℕ} (y : Fin K → Z) (x : Z) {k : ℕ} (h : k < K) : place (K+1) ((Fin.last K).insertNth x y : Fin (K+1) → Z) k = place K y k := by
  rw [place_of_lt (h.trans (Nat.lt_succ_self K)),place_of_lt h]
  have h₁ : (⟨k,h.trans (Nat.lt_succ_self K)⟩ : Fin (K+1)) = (Fin.last K).succAbove ⟨k,h⟩ := by rw [Fin.succAbove_last]; rfl
  rw [h₁,Fin.insertNth_apply_succAbove]

omit [MeasurableSpace Z] in
theorem place_eq {K : ℕ} (y : Fin K → Z) (x : Z) :
    place (K+1) ((Fin.last K).insertNth x y : Fin (K+1) → Z) K = x := by
  rw [place_of_lt (Nat.lt_succ_self K)]
  exact Fin.insertNth_apply_same (α := fun _ => Z) (Fin.last K) x y

/-- The part of the mean in which the picks have the labels c, with K different picks. -/
def part (u : Z → ℝ≥0) (ν : Measure Z) [SFinite ν] {n : ℕ} (F : (Fin n → Z) × Measure Z → ℝ≥0∞) (K : ℕ) (c : Fin n → ℕ) : ℝ≥0∞ :=
  ∫⁻ y, (∏ i, (u (place K y (c i)) : ℝ≥0∞))*∫⁻ N, F (fun i => place K y (c i),points y+N) ∂PoissonProcess.law ν ∂(Measure.pi fun _ : Fin K => ν)

theorem height_snoc_eq {n : ℕ} (c : Fin n → ℕ) (j : ℕ) :
    height (Fin.snoc (α := fun _ => ℕ) c j : Fin (n+1) → ℕ) = max (height c) (j+1) := by
  unfold height
  rw [Fin.univ_castSuccEmb,Finset.sup_cons,Finset.sup_map]
  simp only [Fin.snoc_last,Function.comp_def,Fin.coe_castSuccEmb,Fin.snoc_castSucc]
  exact max_comm _ _

theorem isPath_snoc_iff {n : ℕ} (c : Fin n → ℕ) (j : ℕ) :
    IsPath (Fin.snoc (α := fun _ => ℕ) c j : Fin (n+1) → ℕ) ↔ IsPath c ∧ j ≤ height c := by
  simp only [IsPath,Fin.snoc_castSucc,Fin.snoc_last]

omit [MeasurableSpace Z] [Nonempty Z] in
theorem comp_snoc {n : ℕ} (c : Fin n → ℕ) (j : ℕ) (g : ℕ → Z) : (fun i => g ((Fin.snoc (α := fun _ => ℕ) c j : Fin (n+1) → ℕ) i)) = Fin.snoc (α := fun _ => Z) (fun i => g (c i)) (g j) := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [Fin.snoc_last]
  · simp only [Fin.snoc_castSucc]

section Step
variable (hu : Measurable u) {ν : Measure Z} [SigmaFinite ν] (hs : ∀ᵐ N ∂PoissonProcess.law ν, size u N < ⊤) {n : ℕ} {F : (Fin (n+1) → Z) × Measure Z → ℝ≥0∞} (hF : Measurable F)
include hu hs hF

omit [Nonempty Z] in
theorem step_inner_eq {K : ℕ} (y : Fin K → Z) (z : Fin n → Z) :
    ∫⁻ N, ∫⁻ x, F (Fin.snoc (α := fun _ => Z) z x,points y+N) ∂sized hu (points y+N) ∂PoissonProcess.law ν =
      ∑ j, u (y j)*∫⁻ N, F (Fin.snoc (α := fun _ => Z) z (y j),points y+N) ∂PoissonProcess.law ν +
      ∫⁻ x, u x*∫⁻ N, F (Fin.snoc (α := fun _ => Z) z x,points y+(Measure.dirac x+N)) ∂PoissonProcess.law ν ∂ν := by
  have h₁ : Measurable fun p : Z × Measure Z => F (Fin.snoc (α := fun _ => Z) z p.1,points y+p.2) :=
    hF.comp (((measurable_snoc n).comp (measurable_const.prodMk measurable_fst)).prodMk (measurable_const.add measurable_snd))
  have h₂ : ∀ᵐ N ∂PoissonProcess.law ν, ∫⁻ x, F (Fin.snoc (α := fun _ => Z) z x,points y+N) ∂sized hu (points y+N) = ∑ j, u (y j)*F (Fin.snoc (α := fun _ => Z) z (y j),points y+N)+∫⁻ x, F (Fin.snoc (α := fun _ => Z) z x,points y+N) ∂sized hu N := by
    filter_upwards [hs] with N hN
    have h₃ : Measurable fun x => F (Fin.snoc (α := fun _ => Z) z x,points y+N) := h₁.comp measurable_prodMk_right
    have h₄ : size u (points y+N) < ⊤ := by
      have h₅ : size u (points y+N) = ∑ j, (u (y j) : ℝ≥0∞)+size u N := by
        rw [size,lintegral_add_measure,lintegral_points y hu.coe_nnreal_ennreal]
        rfl
      rw [h₅]
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.sum_lt_top.mpr fun j _ => ENNReal.coe_lt_top,hN⟩
    have h₆ : Measurable fun x => (u x : ℝ≥0∞)*F (Fin.snoc (α := fun _ => Z) z x,points y+N) := hu.coe_nnreal_ennreal.mul h₃
    rw [lintegral_sized hu h₄ h₃,lintegral_sized hu hN h₃,lintegral_add_measure,lintegral_points y h₆]
  rw [lintegral_congr_ae h₂]
  have h₆ (j : Fin K) : Measurable fun N : Measure Z => F (Fin.snoc (α := fun _ => Z) z (y j),points y+N) := h₁.comp (measurable_const.prodMk measurable_id)
  have h₇ : Measurable fun N : Measure Z => ∑ j, (u (y j) : ℝ≥0∞)*F (Fin.snoc (α := fun _ => Z) z (y j),points y+N) := Finset.measurable_fun_sum _ fun j _ => (h₆ j).const_mul _
  rw [lintegral_add_left h₇,lintegral_finsetSum _ fun j _ => (h₆ j).const_mul _,
      mecke_sized_eq hu hs h₁]
  congr 1
  exact Finset.sum_congr rfl fun j _ => lintegral_const_mul _ (h₆ j)

theorem part_eq {c : Fin n → ℕ} {K : ℕ} (hc : ∀ i, c i < K) :
    part u ν (fun p => ∫⁻ x, F (Fin.snoc (α := fun _ => Z) p.1 x,p.2) ∂sized hu p.2) K c =
      ∑ j : Fin K, part u ν F K (Fin.snoc (α := fun _ => ℕ) c j)+part u ν F (K+1) (Fin.snoc (α := fun _ => ℕ) c K) := by
  have m₁ (K : ℕ) (c : Fin n → ℕ) : Measurable fun y : Fin K → Z => ∏ i, (u (place K y (c i)) : ℝ≥0∞) := Finset.measurable_fun_prod _ fun i _ => hu.coe_nnreal_ennreal.comp (measurable_place K (c i))
  have m₂ (K : ℕ) (c : Fin n → ℕ) : Measurable fun y : Fin K → Z => fun i => place K y (c i) := Measurable.of_eval fun i => measurable_place K (c i)
  have m₃ : Measurable fun p : (Fin K → Z) × Z => ∫⁻ N, F (Fin.snoc (α := fun _ => Z) (fun i => place K p.1 (c i)) p.2,points p.1+(Measure.dirac p.2+N)) ∂PoissonProcess.law ν := by
    refine Measurable.lintegral_prod_right' (f := fun q : ((Fin K → Z) × Z) × Measure Z => F (Fin.snoc (α := fun _ => Z) (fun i => place K q.1.1 (c i)) q.1.2,points q.1.1+(Measure.dirac q.1.2+q.2))) (hF.comp (Measurable.prodMk ?_ ?_))
    · exact (measurable_snoc n).comp (((m₂ K c).comp (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_fst))
    · exact ((measurable_points K).comp (measurable_fst.comp measurable_fst)).add ((Measure.measurable_dirac.comp (measurable_snd.comp measurable_fst)).add measurable_snd)
  have m₄ (j : Fin K) : Measurable fun y : Fin K → Z => ∫⁻ N, F (Fin.snoc (α := fun _ => Z) (fun i => place K y (c i)) (y j),points y+N) ∂PoissonProcess.law ν := by
    refine Measurable.lintegral_prod_right' (f := fun q : (Fin K → Z) × Measure Z => F (Fin.snoc (α := fun _ => Z) (fun i => place K q.1 (c i)) (q.1 j),points q.1+q.2)) (hF.comp (Measurable.prodMk ?_ ?_))
    · exact (measurable_snoc n).comp (((m₂ K c).comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_fst))
    · exact ((measurable_points K).comp measurable_fst).add measurable_snd
  have e₁ : part u ν (fun p => ∫⁻ x, F (Fin.snoc (α := fun _ => Z) p.1 x,p.2) ∂sized hu p.2) K c =
      ∫⁻ y, (∑ j, (∏ i, (u (place K y (c i)) : ℝ≥0∞))*(u (y j)*∫⁻ N, F (Fin.snoc (α := fun _ => Z) (fun i => place K y (c i)) (y j),points y+N) ∂PoissonProcess.law ν))+
        (∏ i, (u (place K y (c i)) : ℝ≥0∞))*∫⁻ x, u x*∫⁻ N, F (Fin.snoc (α := fun _ => Z) (fun i => place K y (c i)) x,points y+(Measure.dirac x+N)) ∂PoissonProcess.law ν ∂ν ∂(Measure.pi fun _ : Fin K => ν) := by
    refine lintegral_congr fun y => ?_
    beta_reduce
    rw [step_inner_eq hu hs hF y,mul_add,Finset.mul_sum]
  have m₅ (j : Fin K) : Measurable fun y : Fin K → Z => (∏ i, (u (place K y (c i)) : ℝ≥0∞))*(u (y j)*∫⁻ N, F (Fin.snoc (α := fun _ => Z) (fun i => place K y (c i)) (y j),points y+N) ∂PoissonProcess.law ν) :=
    (m₁ K c).mul ((hu.coe_nnreal_ennreal.comp (measurable_pi_apply j)).mul (m₄ j))
  rw [e₁,lintegral_add_left (Finset.measurable_fun_sum _ fun j _ => m₅ j),lintegral_finsetSum _ fun j _ => m₅ j]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => lintegral_congr fun y => ?_
    have h₁ : place K y j = y j := place_of_lt j.2 y
    rw [comp_snoc,Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc,Fin.snoc_last,h₁]
    rw [mul_assoc]
  · have h₁ := (measurePreserving_piFinSuccAbove (fun _ : Fin (K+1) => ν) (Fin.last K)).symm
    let G (y : Fin (K+1) → Z) : ℝ≥0∞ := (∏ i, (u (place (K+1) y ((Fin.snoc (α := fun _ => ℕ) c K : Fin (n+1) → ℕ) i)) : ℝ≥0∞))*∫⁻ N, F (fun i => place (K+1) y ((Fin.snoc (α := fun _ => ℕ) c K : Fin (n+1) → ℕ) i),points y+N) ∂PoissonProcess.law ν
    have hG : Measurable G := by
      refine Measurable.mul (Finset.measurable_fun_prod _ fun i _ => hu.coe_nnreal_ennreal.comp (measurable_place _ _)) ?_
      refine Measurable.lintegral_prod_right' (f := fun q : (Fin (K+1) → Z) × Measure Z => F (fun i => place (K+1) q.1 ((Fin.snoc (α := fun _ => ℕ) c K : Fin (n+1) → ℕ) i),points q.1+q.2)) (hF.comp (Measurable.prodMk ?_ ?_))
      · exact (Measurable.of_eval fun i => measurable_place _ _ : Measurable fun y : Fin (K+1) → Z => fun i => place (K+1) y ((Fin.snoc (α := fun _ => ℕ) c K : Fin (n+1) → ℕ) i)).comp measurable_fst
      · exact ((measurable_points _).comp measurable_fst).add measurable_snd
    change _ = ∫⁻ y, G y ∂(Measure.pi fun _ : Fin (K+1) => ν)
    rw [← h₁.lintegral_comp hG]
    have h₂ (p : Z × (Fin K → Z)) : G ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K+1) => Z) (Fin.last K)).symm p) = (∏ i, (u (place K p.2 (c i)) : ℝ≥0∞))*(u p.1*∫⁻ N, F (Fin.snoc (α := fun _ => Z) (fun i => place K p.2 (c i)) p.1,points p.2+(Measure.dirac p.1+N)) ∂PoissonProcess.law ν) := by
      have h₃ : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K+1) => Z) (Fin.last K)).symm p = (Fin.last K).insertNth p.1 p.2 := rfl
      have h₄ (N : Measure Z) : Measure.dirac p.1+points p.2+N = points p.2+(Measure.dirac p.1+N) := by rw [add_comm (Measure.dirac p.1),add_assoc]
      simp only [G]
      rw [h₃,comp_snoc,Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc,Fin.snoc_last,place_eq,place_insert _ _ (hc _),points_insert,h₄]
      rw [mul_assoc]
    simp_rw [h₂]
    have m₆ : Measurable fun p : Z × (Fin K → Z) => (∏ i, (u (place K p.2 (c i)) : ℝ≥0∞))*(u p.1*∫⁻ N, F (Fin.snoc (α := fun _ => Z) (fun i => place K p.2 (c i)) p.1,points p.2+(Measure.dirac p.1+N)) ∂PoissonProcess.law ν) :=
      ((m₁ K c).comp measurable_snd).mul ((hu.coe_nnreal_ennreal.comp measurable_fst).mul (m₃.comp measurable_swap))
    refine Eq.trans ?_ (lintegral_prod_symm' _ m₆).symm
    refine lintegral_congr fun y => ?_
    exact (lintegral_const_mul _ (hu.coe_nnreal_ennreal.mul (m₃.comp measurable_prodMk_left))).symm

end Step

/-- The mean of repeated picks is a sum over the labels in order of appearance. -/
theorem picks_sum_eq (hu : Measurable u) {ν : Measure Z} [SigmaFinite ν]
    (hs : ∀ᵐ N ∂PoissonProcess.law ν, size u N < ⊤) {n : ℕ} {F : (Fin n → Z) × Measure Z → ℝ≥0∞}
      (hF : Measurable F) :
    ∫⁻ N, picks hu (fun z => F (z,N)) N ∂PoissonProcess.law ν = ∑' c : Fin n → ℕ, {c | IsPath c}.indicator (fun c => part u ν F (height c) c) c := by
  induction n with
  | zero =>
    rw [tsum_eq_single Fin.elim0 fun c hc => absurd (Subsingleton.elim c Fin.elim0) hc,indicator_of_mem (s := {c : Fin 0 → ℕ | IsPath c}) trivial]
    have h₁ : height (Fin.elim0 : Fin 0 → ℕ) = 0 := by simp [height]
    rw [h₁]
    simp only [part,picks,Finset.univ_eq_empty,Finset.prod_empty,one_mul]
    rw [Measure.pi_of_empty,lintegral_dirac]
    refine lintegral_congr fun N => ?_
    have h₂ (y : Fin 0 → Z) : points y+N = N := by simp [points]
    rw [h₂]
    exact congrArg (fun z => F (z,N)) (Subsingleton.elim _ _)
  | succ n ih =>
    refine (ih (measurable_inner hu hF)).trans ?_
    let e : (Fin n → ℕ) × ℕ ≃ (Fin (n+1) → ℕ) := (Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ => ℕ)
    rw [← e.tsum_eq,tsum_prod']
    refine tsum_congr fun c => ?_
    have he (j : ℕ) : e (c,j) = Fin.snoc (α := fun _ => ℕ) c j := rfl
    simp only [he]
    by_cases hc : IsPath c
    · rw [indicator_of_mem (s := {c | IsPath c}) hc,part_eq hu hs hF fun i => lt_height c i]
      rw [tsum_eq_sum (s := Finset.range (height c+1)) fun j hj => indicator_of_notMem
          (s := {c | IsPath c})
            (fun h => hj (Finset.mem_range.mpr (Nat.lt_succ_of_le ((isPath_snoc_iff c j).mp h).2)))
              _]
      rw [Finset.sum_range_succ,Finset.sum_range]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [indicator_of_mem (s := {c | IsPath c}) ((isPath_snoc_iff c j).mpr ⟨hc,j.2.le⟩),
            height_snoc_eq,max_eq_left j.2]
      · rw [indicator_of_mem (s := {c | IsPath c}) ((isPath_snoc_iff c _).mpr ⟨hc,le_rfl⟩),
          height_snoc_eq,max_eq_right (Nat.le_succ _)]
    · rw [indicator_of_notMem (s := {c | IsPath c}) hc]
      refine (tsum_eq_zero_iff.mpr fun j => ?_).symm
      exact indicator_of_notMem (s := {c | IsPath c}) (fun h => hc ((isPath_snoc_iff c j).mp h).1) _

end NonparametricBayes.PoissonPicks
