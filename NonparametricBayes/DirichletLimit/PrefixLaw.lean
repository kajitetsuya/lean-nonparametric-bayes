/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.PrefixMass

/-! # Exact law of a renormalized initial segment
Ray and van der Vaart, EJS 15 (2021), Theorems 2–3, pp. 2228–2229. This step removes the power-of-two restriction on the sample size.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

variable {n N : ℕ}

theorem massTo_pos (hn : 0 < n) (h : n ≤ N) {p : Fin N → ℝ}
    (hp : OnFace (fun _ => 1) p) : 0 < massTo p n := by
  let j : Fin N := ⟨0,hn.trans_le h⟩
  have he := Finset.single_le_sum (f := fun i : Fin N => if i.val < n then p i else 0)
    (fun i _ => by split_ifs <;> first | exact (hp.2 i).1 | exact le_rfl)
    (Finset.mem_univ j)
  rw [ite_eq_left (show j.val < n from hn)] at he
  exact lt_of_lt_of_le ((hp.2 j).2.mpr zero_lt_one) he

theorem map_restrictWeights_eq_uniformLaw (hn : 0 < n) (h : n ≤ N) :
    (uniformLaw N).map (restrictWeights h) = uniformLaw n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · refine (Measure.map_congr (g := id) ?_).trans Measure.map_id
    filter_upwards [uniform_support hn] with p hp
    funext i
    change p i / massTo (n := n) p n = p i
    have ht : ∑ i : Fin n, p i = 1 := hp.1
    rw [massTo_eq_sum,ht,div_one]
  have := isProbabilityMeasureBeta (by positivity : 0 < (n:ℝ)) (by positivity : 0 < (m:ℝ))
  let Q := ((uniformLaw n).prod (uniformLaw m)).prod (betaMeasure n m)
  have hj : MeasurePreserving joinMass Q (uniformLaw (n+m)) :=
    ⟨joinMass_measurable,map_joinMass_eq_uniformLaw hn hm⟩
  have hf : MeasurePreserving (fun z => z.1.1) Q (uniformLaw n) :=
    measurePreserving_fst.comp measurePreserving_fst
  have hp := hj.quasiMeasurePreserving.ae (uniform_support (hn.trans_le h))
  have hx := hf.quasiMeasurePreserving.ae (uniform_support hn)
  rw [← hj.map_eq,Measure.map_map (measurable_restrictWeights h) hj.measurable]
  refine (Measure.map_congr ?_).trans hf.map_eq
  filter_upwards [hx,hp] with z hx hp
  rcases z with ⟨⟨p,q⟩,v⟩
  have hs : massTo (joinMass ((p,q),v)) n = v := by
    rw [massTo_left_eq p q v le_rfl,massTo_eq_sum,hx.1,mul_one]
  have hv : 0 < v := hs ▸ massTo_pos hn h hp
  funext i
  change joinMass ((p,q),v) (Fin.castAdd m i) / massTo (joinMass ((p,q),v)) n = p i
  rw [join_left_eq,hs,mul_div_cancel_left₀ _ hv.ne']

end NonparametricBayes.KieferCoupling
