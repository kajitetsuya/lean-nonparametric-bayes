/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.AtomSplit

/-! # The prior probability of a large extra weight
Used for Ascolani (2026), arXiv:2606.29109v1, Proposition 1 of the supplement. The prior is a Dirichlet process. The event is that the mixing measure is close to a given measure with `K+1` atoms at the scale `e`, but the weight after the first `K+1` sticks is at least `ρ`. Its prior probability is at most the bound without the second condition times a small factor, plus the probability of a large remaining weight after `N` sticks.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes.ExtraWeight
open StickMixture StickRefresh AtomMoves LateAtom MixtureGeometry CellMasses AtomSplit

/-- A finite union of sets with one common bound. -/
theorem union_le {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] {N : ℕ} {ν : Measure Ω} {F : J → Set Ω} {B : ℝ≥0∞} (h : ∀ i, ν (F i) ≤ B) (hJ : Fintype.card J = N) : ν (⋃ i, F i) ≤ N*B := by
  refine (measure_iUnion_fintype_le ν F).trans ((Finset.sum_le_sum fun i _ => h i).trans (le_of_eq ?_))
  rw [Finset.sum_const,Finset.card_univ,hJ,nsmul_eq_mul]

universe v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {K : ℕ} {a : Fin (K+1) → E} {w : Fin (K+1) → ℝ} {δ e c ρ : ℝ} {Θ : Set E} {m : ℝ≥0} {G : Measure E} [IsProbabilityMeasure G]

/-- The probability measures with nearly correct masses and means on the balls. -/
def Near (a : Fin (K+1) → E) (δ : ℝ) (w : Fin (K+1) → ℝ) (e : ℝ) : Set (ProbabilityMeasure E) :=
  {P | P ∈ Box a δ w e ∧ ∀ k, ‖∫ θ in Metric.ball (a k) δ, (θ-a k) ∂(P : Measure E)‖ ≤ e}

theorem measurableSet_near (a : Fin (K+1) → E) (δ : ℝ) (w : Fin (K+1) → ℝ) (e : ℝ) : MeasurableSet (Near a δ w e) := by
  have h₁ (k : Fin (K+1)) : MeasurableSet {P : ProbabilityMeasure E | ‖∫ θ in Metric.ball (a k) δ, (θ-a k) ∂(P : Measure E)‖ ≤ e} := by
    have hg : StronglyMeasurable ((Metric.ball (a k) δ).indicator fun θ => θ-a k) := ((measurable_id.sub_const _).stronglyMeasurable).indicator Metric.isOpen_ball.measurableSet
    have h₂ := (hg.integral_kernel (κ := sampleOnce E)).measurable.norm
    have h₃ : (fun P : ProbabilityMeasure E => ‖∫ θ in Metric.ball (a k) δ, (θ-a k) ∂(P : Measure E)‖) = fun P => ‖∫ θ, (Metric.ball (a k) δ).indicator (fun θ => θ-a k) θ ∂sampleOnce E P‖ := by
      funext P
      rw [integral_indicator Metric.isOpen_ball.measurableSet]
      rfl
    refine measurableSet_le ?_ measurable_const
    rw [h₃]
    exact h₂
  have h₂ : Near a δ w e = Box a δ w e ∩ ⋂ k, {P : ProbabilityMeasure E | ‖∫ θ in Metric.ball (a k) δ, (θ-a k) ∂(P : Measure E)‖ ≤ e} := by
    ext P
    simp only [Near,mem_ofPred_eq,mem_inter_iff,mem_iInter]
  rw [h₂]
  exact (measurableSet_box a δ w e).inter (MeasurableSet.iInter h₁)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem mem_near {P : ProbabilityMeasure E} (h : Close (P : Measure E) a w δ e) :
    P ∈ Near a δ w e := ⟨⟨h.outside,h.mass⟩,h.mean⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A move of an atom inside one ball does not change the masses of the cells. -/
theorem mixing_mem_box (hd : ∀ j k, j ≠ k → Disjoint (Metric.ball (a j) δ) (Metric.ball (a k) δ))
    {z : ℕ → ℝ × E} (hz : mixing z ∈ Box a δ w e) {i : ℕ} {k : Fin (K+1)}
      (h : (z i).2 ∈ Metric.ball (a k) δ) {y : E} (hy : y ∈ Metric.ball (a k) δ) :
    mixing (move i (z,y)) ∈ Box a δ w e := by
  have h₁ : (mixing (move i (z,y)) : Measure E).real (outside a δ) = (mixing z : Measure E).real (outside a δ) := by
    refine congrArg ENNReal.toReal
        (mixing_move_eq (measurableSet_outside a δ) i z (iff_of_false ?_ ?_))
    · rw [mem_outside_iff_notMem_ball]; exact fun h₂ => h₂ k h
    · rw [mem_outside_iff_notMem_ball]; exact fun h₂ => h₂ k hy
  have h₂ (j : Fin (K+1)) : (mixing (move i (z,y)) : Measure E).real (Metric.ball (a j) δ) = (mixing z : Measure E).real (Metric.ball (a j) δ) := by
    refine congrArg ENNReal.toReal (mixing_move_eq Metric.isOpen_ball.measurableSet i z ?_)
    by_cases hj : j = k
    · rw [hj]; exact iff_of_true h hy
    · exact iff_of_false (fun h₃ => Set.disjoint_left.mp (hd j k hj) h₃ h) fun h₃ => Set.disjoint_left.mp (hd j k hj) h₃ hy
  refine ⟨?_,fun j => ?_⟩
  · rw [h₁]; exact hz.1
  · rw [h₂]; exact hz.2 j

/-- The conditions on the prior for the location of an atom: the probability of each of the balls is at least `q`, and the probability of a ball of radius `r` is at most `M r^D`. -/
structure Base (G : Measure E) (a : Fin (K+1) → E) (δ q M : ℝ) (D : ℕ) : Prop where
  lower_pos : 0 < q
  upper_pos : 0 < M
  lower : ∀ k, ENNReal.ofReal q ≤ G (Metric.ball (a k) δ)
  upper : ∀ u r, 0 < r → G (Metric.closedBall u r) ≤ ENNReal.ofReal (M*r^D)

variable {q M : ℝ} {D : ℕ}

theorem measure_sticks_le_one (hm : 0 < m) (hG : Base G a δ q M D)
    (hd : ∀ j k, j ≠ k → Disjoint (Metric.ball (a j) δ) (Metric.ball (a k) δ)) (hδ : 0 < δ)
      (he : 0 < e) (hc : 0 < c) {N : ℕ} (hN : 0 < N) (ι : Fin (K+1) → Fin N) {H : Set (ℕ → ℝ × E)}
        (hH : MeasurableSet H)
    (h : ∀ k, ∀ z ∈ H, (z (ι k)).2 ∈ Metric.ball (a k) δ → ∀ y ∈ Metric.ball (a k) δ, move (ι k) (z,y) ∈ H) :
    sticks m G {z | z ∈ H ∧ ∀ k, z ∈ pin (a k) δ N (c/N) ((1+δ)*e) (ι k)} ≤ ENNReal.ofReal ((M*((1+δ)/c)^D/q*(N*e)^D)^(K+1))*sticks m G H := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hq := hG.lower_pos
  have hM := hG.upper_pos
  have h₁ := pins_le hm hd (ENNReal.ofReal_pos.mpr hq).ne' hG.lower (fun k => (ι k).2) (div_pos hc hN') (fun u => hG.upper u ((1+δ)*e/(c/N)) (by positivity)) hH h Finset.univ
  simp only [Finset.mem_univ,true_implies,Finset.card_univ,Fintype.card_fin] at h₁
  refine h₁.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_div_of_pos hq,← ENNReal.ofReal_pow (by positivity)]
  congr 3
  rw [show (1+δ)*e/(c/N) = (1+δ)/c*(N*e) by field_simp,mul_pow]
  ring

/-- **The prior probability that the mixing measure is close to the given one.** -/
theorem near_prior_le (hm : 0 < m) (hΘ : ∀ᵐ x ∂G, x ∈ Θ) (hG : Base G a δ q M D)
    (hd : ∀ j k, j ≠ k → Disjoint (Metric.ball (a j) δ) (Metric.ball (a k) δ)) (hδ : 0 < δ)
      (hc : 0 < c) (hw : ∀ k, 4*c ≤ w k) (he : 0 < e) (hec : e ≤ c) {N : ℕ} (hN : 0 < N) :
    sticks m G {z | mixing z ∈ Near a δ w e} ≤ sticks m G {z | e < remainder z N}+(N^(K+1) : ℕ)*(ENNReal.ofReal ((M*((1+δ)/c)^D/q*(N*e)^D)^(K+1))*sticks m G {z | mixing z ∈ Box a δ w e}) := by
  have hH : MeasurableSet {z : ℕ → ℝ × E | mixing z ∈ Box a δ w e} := measurable_mixing (measurableSet_box a δ w e)
  have h₁ (ι : Fin (K+1) → Fin N) :=
      measure_sticks_le_one (e := e) hm hG hd hδ he hc hN ι hH fun k z hz hk y hy => mixing_mem_box
        hd hz hk hy
  have h₂ := union_le h₁ (N := N^(K+1)) (by rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin])
  refine (measure_mono_ae (t := {z | e < remainder z N} ∪ ⋃ ι : Fin (K+1) → Fin N, {z | z ∈ {z | mixing z ∈ Box a δ w e} ∧ ∀ k, z ∈ pin (a k) δ N (c/N) ((1+δ)*e) (ι k)}) ?_).trans ((measure_union_le _ _).trans (add_le_add le_rfl h₂))
  filter_upwards [ae_good G hm hΘ] with z hz hzN
  by_cases hR : e < remainder z N
  · exact Or.inl hR
  · obtain ⟨ι,hι⟩ := exists_pins hz hzN.1.2 hzN.2 hδ hN (not_lt.mp hR) hc hw hec
    exact Or.inr (mem_iUnion.mpr ⟨ι,hzN.1,hι⟩)

/-- The masses of the balls are in the box, and the atom `i` is in the ball `k` and within `s` of its center. -/
def pair (a : Fin (K+1) → E) (δ : ℝ) (w : Fin (K+1) → ℝ) (e s : ℝ) (k : Fin (K+1)) (i : ℕ) : Set (ℕ → ℝ × E) := {z | mixing z ∈ Box a δ w e ∧ (z i).2 ∈ Metric.ball (a k) δ ∩ Metric.closedBall (a k) s}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem measurableSet_pair (a : Fin (K+1) → E) (δ : ℝ) (w : Fin (K+1) → ℝ) (e s : ℝ) (k : Fin (K+1)) (i : ℕ) : MeasurableSet (pair a δ w e s k i) :=
  (measurable_mixing (measurableSet_box a δ w e)).inter ((measurable_pi_apply i).snd (Metric.isOpen_ball.measurableSet.inter Metric.isClosed_closedBall.measurableSet))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem pair_le (hm : 0 < m) (hG : Base G a δ q M D) (hd : ∀ j k, j ≠ k → Disjoint (Metric.ball (a j) δ) (Metric.ball (a k) δ)) {s : ℝ} (hs : 0 < s) (k : Fin (K+1)) (i : ℕ) :
    sticks m G (pair a δ w e s k i) ≤ ENNReal.ofReal (M/q*s^D)*sticks m G {z | mixing z ∈ Box a δ w e} := by
  have hq := hG.lower_pos
  have h₂ := move_le (G := G) hm i (measurableSet_pair a δ w e s k i) (measurable_mixing (measurableSet_box a δ w e)) (B := Metric.ball (a k) δ) (β := ENNReal.ofReal (M*s^D)) (ne_of_gt ((ENNReal.ofReal_pos.mpr hq).trans_le (hG.lower k)))
    fun z hz => ⟨?_,fun y hy => mixing_mem_box hd hz.1 hz.2.1 hy⟩
  · refine h₂.trans (mul_le_mul' ((ENNReal.div_le_div_left (hG.lower k) _).trans (le_of_eq ?_)) le_rfl)
    rw [← ENNReal.ofReal_div_of_pos hq]
    congr 1
    ring
  · refine (measure_mono fun y hy => ?_).trans (hG.upper (a k) s hs)
    have h₃ := (hy : _ ∧ _).2.2
    rwa [move_self] at h₃

/-- **The prior probability of two atoms in one ball.** -/
theorem two_prior_le (hm : 0 < m) (hG : Base G a δ q M D)
    (hd : ∀ j k, j ≠ k → Disjoint (Metric.ball (a j) δ) (Metric.ball (a k) δ)) (hδ : 0 < δ)
      (hc : 0 < c) (he : 0 < e) {s : ℝ} (hs : 0 < s) {N : ℕ} (hN : 0 < N) :
    sticks m G {z | ∃ ι : Fin (K+1) → Fin N, ∃ k, ∃ i : Fin N, i ≠ ι k ∧ z ∈ pair a δ w e s k i ∧ ∀ k, z ∈ pin (a k) δ N (c/N) ((1+δ)*e) (ι k)} ≤
      (N^(K+1) : ℕ)*(((K+1)*N : ℕ)*(ENNReal.ofReal ((M*((1+δ)/c)^D/q*(N*e)^D)^(K+1))*(ENNReal.ofReal (M/q*s^D)*sticks m G {z | mixing z ∈ Box a δ w e}))) := by
  have h₂ (ι : Fin (K+1) → Fin N) (p : Fin (K+1) × Fin N) : sticks m G {z | p.2 ≠ ι p.1 ∧ z ∈ pair a δ w e s p.1 p.2 ∧ ∀ k, z ∈ pin (a k) δ N (c/N) ((1+δ)*e) (ι k)} ≤
      ENNReal.ofReal ((M*((1+δ)/c)^D/q*(N*e)^D)^(K+1))*(ENNReal.ofReal (M/q*s^D)*sticks m G {z | mixing z ∈ Box a δ w e}) := by
    by_cases hp : p.2 = ι p.1
    · refine (measure_mono_null (t := ∅) (fun z hz => by exact hz.1 hp) measure_empty).le.trans zero_le
    · refine (measure_mono fun z hz => by exact hz.2).trans
        ((measure_sticks_le_one hm hG hd hδ he hc hN ι (measurableSet_pair a δ w e s p.1 p.2) fun k
          z hz hk y hy => ⟨mixing_mem_box hd hz.1 hk hy,?_⟩).trans
            (mul_le_mul_right (pair_le hm hG hd hs p.1 p.2) _))
      have h₃ : (p.2 : ℕ) ≠ ι k := by
        intro h₄
        by_cases hkp : p.1 = k
        · exact hp (hkp ▸ Fin.ext h₄)
        · exact Set.disjoint_left.mp (hd _ _ hkp) hz.2.1 (by rw [h₄]; exact hk)
      rw [snd_move_eq_snd_fst h₃]
      exact hz.2
  have hc₁ : Fintype.card (Fin (K+1) × Fin N) = (K+1)*N := by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  have hc₂ : Fintype.card (Fin (K+1) → Fin N) = N^(K+1) := by rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  have h₃ (ι : Fin (K+1) → Fin N) := union_le (h₂ ι) hc₁
  refine (measure_mono fun z hz => ?_).trans (union_le h₃ hc₂)
  obtain ⟨ι,k,i,h⟩ := hz
  exact mem_iUnion.mpr ⟨ι,mem_iUnion.mpr ⟨(k,i),h⟩⟩

/-- **The prior probability of a large extra weight.** -/
theorem extra_prior [NullSingletonClass G] (hm : 0 < m) (hΘ : ∀ᵐ x ∂G, x ∈ Θ) (hG : Base G a δ q M D) (hd : ∀ j k, j ≠ k → Disjoint (Metric.ball (a j) δ) (Metric.ball (a k) δ)) (hδ : 0 < δ) (hc : 0 < c) (hw : ∀ k, 4*c ≤ w k)
    (he₀ : 0 < e) (he : 8*e ≤ ρ) (hρ : ρ ≤ c) {N : ℕ} (hN : 0 < N) :
    sticks m G {z | Close (mixing z : Measure E) a w δ e ∧ ρ ≤ remainder z (K+1)} ≤ (K+2 : ℕ)*sticks m G {z | e < remainder z N}+
      ENNReal.ofReal ((K+1)*(N*(M/q*Real.sqrt (4*N*e/ρ)^D)+ρ/c))*((N^(K+1) : ℕ)*(ENNReal.ofReal ((M*((1+δ)/c)^D/q*(N*e)^D)^(K+1))*sticks m G {z | mixing z ∈ Box a δ w e})) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hq := hG.lower_pos
  have hM := hG.upper_pos
  have hρ₀ : 0 < ρ := by linarith
  have hs₀ : 0 < Real.sqrt (4*N*e/ρ) := Real.sqrt_pos.mpr (by positivity)
  have h₃ := two_prior_le (w := w) hm hG hd hδ hc he₀ hs₀ hN
  have h₀ := near_prior_le hm hΘ hG hd hδ hc hw he₀ (by linarith) hN
  let L : Fin (K+1) → Set (ℕ → ℝ × E) := fun j => {z | mixing z ∈ Near a δ w e ∧ light (ENNReal.ofReal c) (mixing z) ≤ ENNReal.ofReal ρ ∧ c ≤ remainder z j ∧ (mixing z : Measure E) {(z j).2} < ENNReal.ofReal c}
  have h₄ (j : Fin (K+1)) : sticks m G (L j) ≤ ENNReal.ofReal (ρ/c)*sticks m G {z | mixing z ∈ Near a δ w e} := by
    rw [ENNReal.ofReal_div_of_pos hc]
    exact late_le hm G (measurableSet_near a δ w e) j hc _
  have h₅ := union_le h₄ (N := K+1) (Fintype.card_fin _)
  have h₆ : ENNReal.ofReal (ρ/c) ≤ 1 := ENNReal.ofReal_le_one.mpr ((div_le_one hc).mpr hρ)
  have h₇ : ENNReal.ofReal ((K+1)*(N*(M/q*Real.sqrt (4*N*e/ρ)^D)+ρ/c)) = ((K+1 : ℕ) : ℝ≥0∞)*(N*ENNReal.ofReal (M/q*Real.sqrt (4*N*e/ρ)^D)+ENNReal.ofReal (ρ/c)) := by
    have h (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : ENNReal.ofReal ((K+1)*(N*x+y)) = ((K+1 : ℕ) : ℝ≥0∞)*(N*ENNReal.ofReal x+ENNReal.ofReal y) := by
      rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add (by positivity) hy,ENNReal.ofReal_mul hN'.le,ENNReal.ofReal_natCast]
      congr 1
      exact_mod_cast ENNReal.ofReal_natCast (K+1)
    exact h _ _ (by positivity) (by positivity)
  have h₈ : sticks m G {z | Close (mixing z : Measure E) a w δ e ∧ ρ ≤ remainder z (K+1)} ≤ sticks m G {z | e < remainder z N}+
      sticks m G {z | ∃ ι : Fin (K+1) → Fin N, ∃ k, ∃ i : Fin N, i ≠ ι k ∧ z ∈ pair a δ w e (Real.sqrt (4*N*e/ρ)) k i ∧ ∀ k, z ∈ pin (a k) δ N (c/N) ((1+δ)*e) (ι k)}+sticks m G (⋃ j, L j) := by
    refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
    filter_upwards [ae_good G hm hΘ,ae_snd_ne_snd hm] with z hz hdis hzN
    obtain ⟨hcl,hρ₁⟩ := (hzN : _ ∧ _)
    by_cases hR : e < remainder z N
    · exact Or.inl (Or.inl hR)
    obtain ⟨ι,hι⟩ := exists_pins hz hcl.mass hcl.mean hδ hN (not_lt.mp hR) hc hw (by linarith)
    rcases two_ways hz hdis hcl hd hN (not_lt.mp hR) hc hw he₀ he hρ hρ₁ fun k => (hι k).1 with ⟨k,i,h₆,h₇,h₈⟩ | ⟨h₆,j,hj,h₇,h₈⟩
    · exact Or.inl
        (Or.inr ⟨ι,k,i,h₆,
          ⟨(mem_near hcl).1,h₇,mem_closedBall_iff_norm.mpr (Real.le_sqrt_of_sq_le h₈)⟩,hι⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j,hj⟩,mem_near hcl,h₆,h₇,h₈⟩)
  rw [h₇]
  generalize sticks m G {z | e < remainder z N} = T at *
  generalize sticks m G {z | mixing z ∈ Box a δ w e} = X at *
  generalize ENNReal.ofReal ((M*((1+δ)/c)^D/q*(N*e)^D)^(K+1)) = B₁ at *
  generalize ENNReal.ofReal (M/q*Real.sqrt (4*N*e/ρ)^D) = B₂ at *
  generalize ENNReal.ofReal (ρ/c) = B₃ at *
  refine h₈.trans ((add_le_add (add_le_add le_rfl h₃) (h₅.trans (mul_le_mul_right (mul_le_mul_right h₀ _) _))).trans ?_)
  calc _ = T+(((K+1 : ℕ) : ℝ≥0∞)*(N*B₂)*((N^(K+1) : ℕ)*(B₁*X))+((K+1 : ℕ) : ℝ≥0∞)*(B₃*T)+((K+1 : ℕ) : ℝ≥0∞)*B₃*((N^(K+1) : ℕ)*(B₁*X))) := by
        push_cast
        ring
    _ ≤ T+(((K+1 : ℕ) : ℝ≥0∞)*(N*B₂)*((N^(K+1) : ℕ)*(B₁*X))+((K+1 : ℕ) : ℝ≥0∞)*(1*T)+((K+1 : ℕ) : ℝ≥0∞)*B₃*((N^(K+1) : ℕ)*(B₁*X))) := by gcongr
    _ = _ := by
        push_cast
        ring

end NonparametricBayes.ExtraWeight
end
