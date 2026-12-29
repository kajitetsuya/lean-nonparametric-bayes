/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.TreeMoment

/-! # One-row couplings stable under doubling
Ray and van der Vaart, EJS 15 (2021), Theorems 2–3, pp. 2228–2229. Exact marginals and simultaneous chord comparisons are carried together.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {p : Ω → Fin n → ℝ} {g : Ω → Rank n → ℝ} {E : Ω → ℝ} {b : ℝ}

def Coupled (P : Measure Ω) (p : Ω → Fin n → ℝ) (g : Ω → Rank n → ℝ)
    (E : Ω → ℝ) (b : ℝ) : Prop :=
  MeasurePreserving p P (uniformLaw n) ∧ Measurable g ∧ Centered P g (grid n) ∧
  Measurable E ∧ (∀ᵐ ω ∂P, Controlled (p ω) (g ω) (E ω)) ∧
  (∫⁻ ω, mg (E ω) ∂P) ≤ ENNReal.ofReal (exp b)

theorem isProbabilityMeasure_splitLaw (hn : 0 < n) : IsProbabilityMeasure (splitLaw n) := by
  have := isProbabilityMeasureBeta (by positivity : 0 < ((n:ℝ≥0):ℝ))
    (by positivity : 0 < ((n:ℝ≥0):ℝ))
  unfold splitLaw
  infer_instance

theorem measurePreserving_split_fst (hn : 0 < n) :
    MeasurePreserving Prod.fst (splitLaw n) (betaMeasure n n) := by
  have := isProbabilityMeasureBeta (by positivity : 0 < (n:ℝ)) (by positivity : 0 < (n:ℝ))
  unfold splitLaw
  rw [NNReal.coe_natCast]
  exact measurePreserving_fst

theorem join_centered (hn : 0 < n) (hg : Centered P g (grid n)) :
    Centered ((P.prod P).prod (splitLaw n))
      (fun w => joinedBridge (g w.1.1) (g w.1.2) w.2) (grid (n+n)) := by
  have := isProbabilityMeasure_splitLaw hn
  have h₁ := (hg.reindex leftRank).add (hg.reindex rightRank)
  have h₂ :=
      centered_scalar normal_measurable
        (map_normal_eq_gaussianReal_zero (show 0 < (n:ℝ≥0) by positivity))
    (tent (n := n))
  exact (h₁.add h₂).congr (fun _ _ => rfl) (grid_add hn)

theorem join_measurable (hg : Measurable g) :
    Measurable (fun w : (Ω × Ω) × ℝ × ℝ => joinedBridge (g w.1.1) (g w.1.2) w.2) := by
  apply Measurable.of_eval
  intro k
  exact (((measurable_pi_apply (leftRank k)).comp (hg.comp measurable_fst.fst)).add
    ((measurable_pi_apply (rightRank k)).comp (hg.comp measurable_fst.snd))).add
      (measurable_const.mul (normal_measurable.comp measurable_snd))

theorem measurePreserving_joinMass (hn : 0 < n) (hp : MeasurePreserving p P (uniformLaw n)) :
    MeasurePreserving (fun w => joinMass ((p w.1.1,p w.1.2),w.2.1))
      ((P.prod P).prod (splitLaw n)) (uniformLaw (n+n)) := by
  have := isProbabilityMeasureBeta (by positivity : 0 < (n:ℝ)) (by positivity : 0 < (n:ℝ))
  have := isProbabilityMeasure_splitLaw hn
  have hj : MeasurePreserving joinMass
      (((uniformLaw n).prod (uniformLaw n)).prod (betaMeasure n n))
      (uniformLaw (n+n)) := ⟨joinMass_measurable,map_joinMass_eq_uniformLaw hn hn⟩
  exact hj.comp ((hp.prod hp).prod (measurePreserving_split_fst hn))

theorem Coupled.double (hn : 0 < n) (h : Coupled P p g E b) :
    Coupled ((P.prod P).prod (splitLaw n))
      (fun w => joinMass ((p w.1.1,p w.1.2),w.2.1))
      (fun w => joinedBridge (g w.1.1) (g w.1.2) w.2)
      (fun w => joinedCost n (E w.1.1) (E w.1.2) w.2) (b+5) := by
  have := isProbabilityMeasure_splitLaw hn
  obtain ⟨hp,hg,hc,hm,ht,he⟩ := h
  refine ⟨measurePreserving_joinMass hn hp,join_measurable hg,join_centered hn hc,?_,?_,
    joined_moment_le hn hm he⟩
  · exact ((energy_measurable _).comp measurable_snd).add
      ((hm.comp measurable_fst.fst).max (hm.comp measurable_fst.snd))
  have hx := hp.quasiMeasurePreserving.ae (uniform_support hn)
  have hs := (measurePreserving_split_fst hn).quasiMeasurePreserving.ae (betaMeasure_support _ _)
  have hj : ∀ᵐ z ∂P.prod P, (Controlled (p z.1) (g z.1) (E z.1) ∧
      OnFace (fun _ => 1) (p z.1)) ∧ Controlled (p z.2) (g z.2) (E z.2) :=
    (Measure.quasiMeasurePreserving_fst.ae (ht.and hx)).and
      (Measure.quasiMeasurePreserving_snd.ae ht)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hj,
    Measure.quasiMeasurePreserving_snd.ae hs] with w hw hz
  exact controlled_joinMass hn hw.1.2.1 hz hw.1.1 hw.2

end NonparametricBayes.KieferCoupling
