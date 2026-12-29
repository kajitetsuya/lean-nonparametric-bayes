/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.PathVariation

/-! # Densities along binary cells for an arbitrary reference law
GV (2017), (3.18) and (7.1), pp. 44–45 and 165–166, and Theorem 7.16, pp. 175–176. The ratio of two cell masses converges to the density for every reference law that dominates the other law, so that the cells need not have equal reference mass. Bounds on all level distances then bound the total variation distance of any two laws, and a bounded average cell ratio gives absolute continuity.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
namespace NonparametricBayes

variable {P Q T : Measure (ℕ → Bool)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure T]

def cellRatio (P T : Measure (ℕ → Bool)) (n : ℕ) (x : ℕ → Bool) := P (pathCell x n) / T (pathCell x n)

theorem cellRatio_measurable (P T : Measure (ℕ → Bool)) [IsProbabilityMeasure P] [IsProbabilityMeasure T] (n : ℕ) :
    Measurable[pathFiltration Bool n] (cellRatio P T n) :=
  (cell_mass_measurable P n).div (cell_mass_measurable T n)

omit [IsProbabilityMeasure P] in
theorem cellRatio_integral_eq (ha : P ≪ T) {n : ℕ} {s : Set (ℕ → Bool)}
    (hs : MeasurableSet[pathFiltration Bool n] s) :
    (∫⁻ x in s, cellRatio P T n x ∂T) = P s := by
  classical
  obtain ⟨hs',hu⟩ := (show MeasurableSet[pathSigma Bool n] s from hs)
  let g := fun l : List Bool => if ∃ x ∈ s, pathNode x n = l then (1:ℝ≥0∞) else 0
  have hg (x) : g (pathNode x n) = s.indicator (fun _ => (1:ℝ≥0∞)) x := by
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx]
      exact ite_eq_left ⟨x,hx,rfl⟩
    rw [indicator_of_notMem hx]
    refine ite_eq_right ?_
    rintro ⟨y,hy,h⟩
    exact hx ((hu y x ((pathCell_iff y x n).mpr h.symm)).mpr hy)
  have h1 : (∫⁻ x in s, cellRatio P T n x ∂T) =
      ∫⁻ x, (fun l => g l*(P (binaryCell l)/T (binaryCell l))) (pathNode x n) ∂T := by
    rw [← lintegral_indicator hs']
    refine lintegral_congr fun x => ?_
    change _ = g (pathNode x n)*_
    rw [hg,binaryCell_eq_pathCell]
    by_cases hx : x ∈ s <;> simp [hx,cellRatio]
  have h2 : P s = ∫⁻ x, g (pathNode x n) ∂P := by
    simp_rw [hg]
    rw [lintegral_indicator hs',setLIntegral_const,one_mul]
  rw [h1,h2,lintegral_eq_sum_binaryLevel T (fun l => g l*(P (binaryCell l)/T (binaryCell l))),
      lintegral_eq_sum_binaryLevel]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_assoc,ENNReal.div_mul_cancel' (fun h => ha h) (fun h => absurd h (measure_ne_top _ _))]

/-- Cell ratios converge to the density under the reference law. -/
theorem cellRatio_tendsto (ha : P ≪ T) :
    ∀ᵐ x ∂T, Tendsto (fun n => cellRatio P T n x) atTop (𝓝 (P.rnDeriv T x)) := by
  have hf (n) : (∫⁻ x, cellRatio P T n x ∂T) ≠ ∞ := by
    rw [← setLIntegral_univ,cellRatio_integral_eq ha MeasurableSet.univ]
    exact measure_ne_top _ _
  have hm (n) : Measurable (cellRatio P T n) := (cellRatio_measurable P T n).mono ((pathFiltration Bool).le n) le_rfl
  have he (n) : (fun x => (cellRatio P T n x).toReal) =ᵐ[T]
      T[fun x => (P.rnDeriv T x).toReal | pathFiltration Bool n] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq ((pathFiltration Bool).le n)
      Measure.integrable_toReal_rnDeriv (fun _ _ _ => (integrable_toReal_of_lintegral_ne_top (hm n).aemeasurable (hf n)).integrableOn) ?_
      (cellRatio_measurable P T n).ennreal_toReal.stronglyMeasurable.aestronglyMeasurable
    intro s hs _
    rw [integral_toReal (hm n).aemeasurable.restrict (ae_restrict_of_ae (ae_lt_top (hm n) (hf n))),
      cellRatio_integral_eq ha hs,Measure.setIntegral_toReal_rnDeriv ha,measureReal_def]
  have hv : StronglyMeasurable[⨆ n, pathFiltration Bool n] (fun x => (P.rnDeriv T x).toReal) := by
    rw [iSup_seq_pathFiltration_eq_pi]
    exact (Measure.measurable_rnDeriv _ _).ennreal_toReal.stronglyMeasurable
  have ht := Measure.integrable_toReal_rnDeriv.tendsto_ae_condExp (ℱ := pathFiltration Bool) hv
  filter_upwards [ae_all_iff.mpr he,ht,Measure.rnDeriv_ne_top P T,
    ae_all_iff.mpr (fun n => ae_lt_top (hm n) (hf n))] with x hx hy hz hw
  have hh := ENNReal.tendsto_ofReal (hy.congr (fun n => (hx n).symm))
  simpa only [ENNReal.ofReal_toReal hz,ENNReal.ofReal_toReal (hw _).ne] using hh

def midLaw (P Q : Measure (ℕ → Bool)) := (2:ℝ≥0∞)⁻¹ • (P+Q)

instance isProbabilityMeasure_midLaw : IsProbabilityMeasure (midLaw P Q) := by
  constructor
  simp only [midLaw,smul_apply,smul_eq_mul,add_apply,measure_univ]
  rw [one_add_one_eq_two,ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem midLaw_ac : P ≪ midLaw P Q ∧ Q ≪ midLaw P Q :=
  ⟨(Measure.AbsolutelyContinuous.rfl.add_right Q).smul_right (by simp),
    (Measure.AbsolutelyContinuous.rfl.add_right' P).smul_right (by simp)⟩

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem lintegral_eq_ofReal_levelVariation (hp : P ≪ T) (hq : Q ≪ T) (n : ℕ) :
    (∫⁻ x, ENNReal.ofReal (|(cellRatio P T n x).toReal-(cellRatio Q T n x).toReal|) ∂T) =
      ENNReal.ofReal (levelVariation (binaryMass P) (binaryMass Q) n) := by
  let f := fun l => ENNReal.ofReal (|(P (binaryCell l)/T (binaryCell l)).toReal-(Q (binaryCell l)/T (binaryCell l)).toReal|)
  have he (x : ℕ → Bool) : ENNReal.ofReal (|(cellRatio P T n x).toReal-(cellRatio Q T n x).toReal|) = f (pathNode x n) := by
    simp only [f,binaryCell_eq_pathCell,cellRatio]
  simp_rw [he]
  rw [lintegral_eq_sum_binaryLevel,levelVariation,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hz : T (binaryCell l) = 0
  · simp [hz,binaryMass,measureReal_def,hp hz,hq hz]
  have hr : 0 < (T (binaryCell l)).toReal := ENNReal.toReal_pos hz (measure_ne_top _ _)
  unfold f
  rw [← ENNReal.ofReal_toReal (measure_ne_top T (binaryCell l)),← ENNReal.ofReal_mul (abs_nonneg _),
    ENNReal.ofReal_toReal (measure_ne_top T (binaryCell l)),ENNReal.toReal_div,ENNReal.toReal_div,← sub_div,abs_div,abs_of_pos hr,
    div_mul_cancel₀ _ hr.ne']
  rfl

/-- Level distances control the total variation distance of any two laws. -/
theorem tvDist_le_of_levels {b : ℝ} (h : ∀ n, levelVariation (binaryMass P) (binaryMass Q) n ≤ b) :
    tvDist P Q ≤ b := by
  have hb : 0 ≤ b := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (h 0)
  let M := midLaw P Q
  obtain ⟨hp,hq⟩ := midLaw_ac (P := P) (Q := Q)
  let f := fun n (x : ℕ → Bool) => ENNReal.ofReal (|(cellRatio P M n x).toReal-(cellRatio Q M n x).toReal|)
  have hm (R : Measure (ℕ → Bool)) [IsProbabilityMeasure R] (n) : Measurable (cellRatio R M n) :=
    (cellRatio_measurable R M n).mono ((pathFiltration Bool).le n) le_rfl
  have hf (n) : Measurable (f n) := (continuous_abs.measurable.comp
    ((hm P n).ennreal_toReal.sub (hm Q n).ennreal_toReal)).ennreal_ofReal
  have hv : (∫⁻ x, atTop.liminf (fun n => f n x) ∂M) ≤ ENNReal.ofReal b := by
    refine (lintegral_liminf_le hf).trans (liminf_le_of_frequently_le' (.of_forall ?_))
    exact fun n => (lintegral_eq_ofReal_levelVariation hp hq n).trans_le
        (ENNReal.ofReal_le_ofReal (h n))
  have hi : Integrable (fun x => |(P.rnDeriv M x).toReal-(Q.rnDeriv M x).toReal|) M :=
    (Measure.integrable_toReal_rnDeriv.sub Measure.integrable_toReal_rnDeriv).abs
  apply (ENNReal.ofReal_le_ofReal_iff hb).mp
  rw [tvDist_eq hp hq,ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => abs_nonneg _)]
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hv
  filter_upwards [cellRatio_tendsto hp,cellRatio_tendsto hq,Measure.rnDeriv_ne_top P M,Measure.rnDeriv_ne_top Q M]
    with x hx hy hx' hy' using
    (ENNReal.tendsto_ofReal (((ENNReal.tendsto_toReal hx').comp hx).sub ((ENNReal.tendsto_toReal hy').comp hy)).abs).liminf_eq.symm

theorem ae_measure_pathCell_ne_zero (P : Measure (ℕ → Bool)) [IsProbabilityMeasure P] : ∀ᵐ x ∂P,
    ∀ n, P (pathCell x n) ≠ 0 := by
  classical
  refine ae_all_iff.mpr fun n => ?_
  have hm : Measurable (fun x => P (pathCell x n)) := (cell_mass_measurable P n).mono ((pathFiltration Bool).le n) le_rfl
  have hi : Measurable (fun x => if P (pathCell x n) = 0 then (1:ℝ≥0∞) else 0) :=
    Measurable.ite (hm (measurableSet_singleton 0)) measurable_const measurable_const
  have h0 : (∫⁻ x, (if P (pathCell x n) = 0 then (1:ℝ≥0∞) else 0) ∂P) = 0 := by
    have h := lintegral_eq_sum_binaryLevel P (fun l => if P (binaryCell l) = 0 then 1 else 0) n
    simp_rw [binaryCell_eq_pathCell] at h
    rw [h]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : P (binaryCell l) = 0 <;> simp [hl]
  filter_upwards [(lintegral_eq_zero_iff hi).mp h0] with x hx hp
  simp [hp] at hx

/-- A bounded average of the cell ratios gives absolute continuity. -/
theorem absolutelyContinuous_of_cellRatio
    (h : atTop.liminf (fun n => ∫⁻ x, cellRatio P Q n x ∂P) ≠ ∞) : P ≪ Q := by
  let M := midLaw P Q
  have hM : IsProbabilityMeasure M := isProbabilityMeasure_midLaw
  have hP : P.HaveLebesgueDecomposition M := Measure.haveLebesgueDecomposition_of_sigmaFinite P M
  have hQ : Q.HaveLebesgueDecomposition M := Measure.haveLebesgueDecomposition_of_sigmaFinite Q M
  obtain ⟨hp,hq'⟩ := midLaw_ac (P := P) (Q := Q)
  have hm (n) : Measurable (cellRatio P Q n) := (cellRatio_measurable P Q n).mono ((pathFiltration Bool).le n) le_rfl
  have hf := ae_lt_top (Measurable.liminf hm) (ne_top_of_le_ne_top h (lintegral_liminf_le hm))
  have hq : ∀ᵐ x ∂P, ∀ n, Q (pathCell x n) ≠ 0 := by
    filter_upwards [hf,ae_measure_pathCell_ne_zero P] with x hx h0 n hz
    refine hx.ne (Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_))
    filter_upwards [eventually_ge_atTop n] with k hk
    have hs : pathCell x k ⊆ pathCell x n := fun y hy i hi => hy i (hi.trans_le hk)
    rw [cellRatio,measure_mono_null hs hz,ENNReal.div_zero (h0 k)]
  have hr : ∀ᵐ x ∂P, P.rnDeriv M x ≠ 0 := by
    filter_upwards [Measure.rnDeriv_pos (ν := M) hp] with x hx using hx.ne'
  have hs : ∀ᵐ x ∂P, Q.rnDeriv M x ≠ 0 := by
    filter_upwards [hf,hq,hr,hp.ae_le (cellRatio_tendsto hp),hp.ae_le (cellRatio_tendsto hq'),
      hp.ae_le (Measure.rnDeriv_ne_top P M)] with x hx hq hn h1 h2 h3 hz
    rw [hz] at h2
    have ht : Tendsto (fun n => cellRatio P M n x/cellRatio Q M n x) atTop (𝓝 (P.rnDeriv M x/0)) :=
      ENNReal.Tendsto.div h1 (Or.inl hn) h2 (Or.inr h3)
    have he (n) : cellRatio P M n x/cellRatio Q M n x = cellRatio P Q n x := by
      have h0 : M (pathCell x n) ≠ 0 := fun h => hq n (hq' h)
      unfold cellRatio
      rw [div_eq_mul_inv,div_eq_mul_inv (Q (pathCell x n)),ENNReal.mul_inv (Or.inl (hq n)) (Or.inl (measure_ne_top _ _)),inv_inv,
        div_eq_mul_inv,mul_assoc,mul_left_comm _ (Q (pathCell x n))⁻¹,ENNReal.inv_mul_cancel h0 (measure_ne_top _ _),mul_one,← div_eq_mul_inv]
    simp_rw [he] at ht
    rw [ENNReal.div_zero hn] at ht
    exact hx.ne ht.liminf_eq
  refine Measure.AbsolutelyContinuous.mk fun s hs' hz => ?_
  rw [← Measure.withDensity_rnDeriv_eq Q M hq',withDensity_apply _ hs',
    setLIntegral_eq_zero_iff hs' (Measure.measurable_rnDeriv _ _)] at hz
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hs,hp.ae_le hz] with x hx hy using fun hx' => hx (hy hx')

end NonparametricBayes
end
