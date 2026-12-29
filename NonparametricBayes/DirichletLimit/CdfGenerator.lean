/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.SortedBootstrap
public import NonparametricBayes.DirichletLimit.RankSimulation
public import NonparametricBayes.DirichletLimit.MixingLaw
public import NonparametricBayes.DirichletLimit.KieferPullback
public import NonparametricBayes.DirichletLimit.BootstrapCoupling

/-! # A posterior draw jointly measurable in data and simulation variables
Ray and van der Vaart, EJS 15 (2021), Theorems 2–3, pp. 2228–2229. A single simulation also couples all deterministic data rows of a given length.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

open scoped unitInterval

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : Measure ℝ} [IsFiniteMeasure α] {D : Measure Draw} [IsProbabilityMeasure D]
    {V : ℕ → I → ℝ} {n : ℕ} {p : Ω → Fin n → ℝ}

def post (i : Fin n) (V : I → ℝ) (p : Ω → Fin n → ℝ)
    (x : Fin n → ℝ) (z : Augmented Ω) :=
  mixed (fun ω => sortedDraw i x (p ω)) V z

omit [MeasurableSpace Ω] in
theorem post_apply (i : Fin n) (V : I → ℝ) (p : Ω → Fin n → ℝ)
    (x : Fin n → ℝ) (z : Augmented Ω) :
    post i V p x z = convexDraw ((z.1.1,sortedDraw i x (p z.1.2)),V z.2) := rfl

theorem post_measurable (i : Fin n) {V : I → ℝ} (hv : Measurable V) (hp : Measurable p) :
    Measurable (Function.uncurry (post i V p)) := by
  exact measurable_convexDraw.comp
    ((measurable_snd.fst.fst.prodMk (sorted_measurable measurable_fst
      (hp.comp measurable_snd.fst.snd) i)).prodMk (hv.comp measurable_snd.snd))

omit [IsProbabilityMeasure D] in
theorem measurePreserving_post (h : Mixes α D V) (i : Fin n)
    (hp : MeasurePreserving p P (uniformLaw n)) (x : Fin n → ℝ)
    {Q : Measure Draw} [IsProbabilityMeasure Q]
    (hq : IsDirichletProcess (α + ∑ j, Measure.dirac (x j)) Q) :
    MeasurePreserving (post i (V n) p x) (simulation D P) Q :=
  (h n (Nat.zero_lt_of_lt i.isLt)).2.2.2 Ω P x i _ ((measurePreserving_sortedDraw i x).comp hp) Q hq

def gap (x : Fin n → ℝ) (z : Draw) (g : Rank n → ℝ) (t : ℝ) :=
  |(n:ℝ)*(cdf z t - (empiricalCdf x t:ℝ)) - g (rankAt x t)|

omit [MeasurableSpace Ω] in
theorem gap_le_add_discrepancy (i : Fin n) (v : I → ℝ) (x : Fin n → ℝ)
    (z : Augmented Ω) (hp : OnFace (fun _ => 1) (p z.1.2))
    (hv : v z.2 ∈ Icc (0:ℝ) 1) (g : Rank n → ℝ) (t : ℝ) :
    gap x (post i v p x z) g t ≤
      (n:ℝ)*v z.2 + discrepancy g (p z.1.2) (rankAt x t) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  let B := sortedDraw i x (p z.1.2)
  let k := rankAt x t
  have h : |cdf (post i v p x z) t - cdf B t| ≤ v z.2 :=
    abs_measureReal_convexDraw_le z.1.1 B hv (Iic t)
  have he : (n:ℝ)*(empiricalCdf x t:ℝ) = k.val := mul_div_cancel₀ _ hn.ne'
  have he' : cdf B t = massTo (p z.1.2) k.val := cdf_eq_massTo i x hp t
  unfold gap
  rw [show (n:ℝ)*(cdf (post i v p x z) t-(empiricalCdf x t:ℝ))-g k =
      n*(cdf (post i v p x z) t-cdf B t)+(n*massTo (p z.1.2) k.val-k.val-g k) by
        rw [mul_sub,he,he'];ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos hn]
  exact add_le_add (mul_le_mul_of_nonneg_left h hn.le) le_rfl

end NonparametricBayes.KieferCoupling
