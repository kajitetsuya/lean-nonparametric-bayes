/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.TreeTails
public import NonparametricBayes.PolyaTree.InverseCDF
public import NonparametricBayes.PolyaTree.UniformSplits

/-! # The tree of posterior medians
Castillo and Mismer, arXiv:1911.12106v2, (32)–(35), p. 14 of the PDF. The median of each split is accurate when the splits are accurate with probability above one half. The deepest nonzero Haar coefficient of the tree of medians is then between the depth of a detectable split and the cutoff.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes

/-- An interval with more than half of the probability contains the median. -/
theorem median_mem {ν : Measure ℝ} [IsProbabilityMeasure ν] {p q : ℝ} (h : ν (Icc p q)ᶜ < 1/2) : inverseCDF ν (1/2) ∈ Icc p q := by
  have hm : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have hr : ν.real (Icc p q)ᶜ < 1/2 := by
    have h₁ := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (by simp)).mpr h
    simpa [measureReal_def] using h₁
  constructor
  · by_contra hp
    have h₁ := (inverseCDF_le_iff_le_cdf ν hm _).mp (le_refl (inverseCDF ν (1/2)))
    rw [cdf_eq_real] at h₁
    have h₂ : ν.real (Iic (inverseCDF ν (1/2))) ≤ ν.real (Icc p q)ᶜ :=
      measureReal_mono fun x hx hx₁ => absurd (hx₁.1.trans hx) hp
    linarith
  · refine (inverseCDF_le_iff_le_cdf ν hm _).mpr ?_
    rw [cdf_eq_real]
    have h₂ : ν.real (Icc p q) ≤ ν.real (Iic q) := measureReal_mono fun x hx => hx.2
    have h₃ := probReal_add_probReal_compl (μ := ν) (measurableSet_Icc (a := p) (b := q))
    linarith

/-- The splits `t` are accurate above the cutoff `J` and fair below it. -/
def NearSplits (P : Measure (ℕ → Bool)) (K x : ℝ) (n J : ℕ) (t : List Bool → ℝ) : Prop :=
  ∀ l : List Bool, if l.length < J then |t l-binaryTransition P l| ≤ K*√(2^l.length*x/n) else t l = 1/2

section Median

variable {Y : Type*} [MeasurableSpace Y]

/-- The median of the split to the left child. -/
def medianSplit (Q : Measure Y) (t : Y → List Bool → ℝ) (l : List Bool) : ℝ := inverseCDF (Q.map fun ω => t ω l) (1/2)

/-- The Haar coefficients of the tree of medians, with the opposite sign to (34) of the source. The sign affects neither the depth nor the norm. -/
def medianHaar (Q : Measure Y) (t : Y → List Bool → ℝ) (l : List Bool) : ℝ :=
  (√2)^l.length*(splitMass (medianSplit Q t) l*(2*medianSplit Q t l-1))

/-- The depth of the deepest nonzero coefficient, and zero if there is none. -/
def medianDepth (Q : Measure Y) (t : Y → List Bool → ℝ) : ℕ := sSup {k | ∃ l : List Bool, l.length = k ∧ medianHaar Q t l ≠ 0}

theorem medianHaar_eq (Q : Measure Y) (t : Y → List Bool → ℝ) : medianHaar Q t = splitHaar (medianSplit Q t) := by
  funext l
  rw [medianHaar,splitHaar,haarMass,splitMass,splitMass]
  ring

theorem splitMass_pos {t : List Bool → ℝ} (h : ∀ l, t l ∈ Ioo (0:ℝ) 1) : ∀ l, 0 < splitMass t l
  | [] => one_pos
  | false::l => mul_pos (splitMass_pos h l) (h l).1
  | true::l => mul_pos (splitMass_pos h l) (sub_pos.mpr (h l).2)

variable {P : Measure (ℕ → Bool)} {K x : ℝ} {n J : ℕ} {Q : Measure Y} [IsProbabilityMeasure Q] {t : Y → List Bool → ℝ}

/-- The medians are near when the splits are near with probability above one half. -/
theorem nearSplits_medianSplit (ht : ∀ l, Measurable fun ω => t ω l)
    (h : Q {ω | ¬NearSplits P K x n J (t ω)} < 1/2) :
    NearSplits P K x n J (medianSplit Q t) := by
  intro l
  have hi : IsProbabilityMeasure (Q.map fun ω => t ω l) := (Measure.isProbabilityMeasure_map_iff (ht l).aemeasurable).mpr inferInstance
  have key {p q : ℝ} (hs : ∀ ω, NearSplits P K x n J (t ω) → t ω l ∈ Icc p q) : medianSplit Q t l ∈ Icc p q := by
    refine median_mem ?_
    rw [Measure.map_apply (ht l) measurableSet_Icc.compl]
    exact h.trans_le' (measure_mono fun ω hω hω₁ => hω (hs ω hω₁))
  split
  · next hl =>
    have h₁ := key (p := binaryTransition P l-K*√(2^l.length*x/n)) (q := binaryTransition P l+K*√(2^l.length*x/n))
      fun ω hω => by
        have h₂ := hω l
        rw [ite_eq_left hl] at h₂
        have h₃ := abs_le.mp h₂
        exact ⟨by linarith,by linarith⟩
    exact abs_le.mpr ⟨by linarith [h₁.1],by linarith [h₁.2]⟩
  · next hl =>
    have h₁ := key (p := 1/2) (q := 1/2) fun ω hω => by
      have h₂ := hω l
      rw [ite_eq_right hl] at h₂
      rw [h₂]
      exact ⟨le_rfl,le_rfl⟩
    exact le_antisymm h₁.2 h₁.1

/-- The deepest nonzero coefficient is above the cutoff and not above a detectable split. -/
theorem length_le_medianDepth_and_medianDepth_lt (ht : ∀ l, Measurable fun ω => t ω l)
    (h : Q {ω | ¬NearSplits P K x n J (t ω)} < 1/2)
    (hr : ∀ l : List Bool, l.length < J →
      K*√(2^l.length*x/n) < binaryTransition P l ∧ K*√(2^l.length*x/n) < 1-binaryTransition P l)
    {l : List Bool} (hl : l.length < J) (hd : K*√(2^l.length*x/n) < |binaryTransition P l-1/2|) :
    l.length ≤ medianDepth Q t ∧ medianDepth Q t < J := by
  have ha := nearSplits_medianSplit ht h
  have hu (j : List Bool) : medianSplit Q t j ∈ Ioo (0:ℝ) 1 := by
    have h₁ := ha j
    by_cases hj : j.length < J
    · rw [ite_eq_left hj] at h₁
      have h₂ := abs_le.mp h₁
      have h₃ := hr j hj
      exact ⟨by linarith,by linarith⟩
    · rw [ite_eq_right hj] at h₁
      rw [h₁]
      constructor <;> norm_num
  have hs (k : ℕ) (hk : k ∈ {k | ∃ l : List Bool, l.length = k ∧ medianHaar Q t l ≠ 0}) : k < J := by
    obtain ⟨j,rfl,hj⟩ := hk
    by_contra hn
    have h₁ := ha j
    rw [ite_eq_right hn] at h₁
    refine hj ?_
    rw [medianHaar,h₁]
    norm_num
  have hb : BddAbove {k | ∃ l : List Bool, l.length = k ∧ medianHaar Q t l ≠ 0} := ⟨J,fun k hk => (hs k hk).le⟩
  have hm : l.length ∈ {k | ∃ l : List Bool, l.length = k ∧ medianHaar Q t l ≠ 0} := by
    refine ⟨l,rfl,?_⟩
    have h₁ := ha l
    rw [ite_eq_left hl] at h₁
    have h₂ : medianSplit Q t l ≠ 1/2 := fun e => by
      rw [e,abs_sub_comm] at h₁
      linarith
    have h₃ : 2*medianSplit Q t l-1 ≠ 0 := fun e => h₂ (by linarith)
    exact mul_ne_zero (by positivity) (mul_ne_zero (splitMass_pos hu l).ne' h₃)
  exact ⟨le_csSup hb hm,hs _ (Nat.sSup_mem ⟨_,hm⟩ hb)⟩

end Median

end NonparametricBayes
