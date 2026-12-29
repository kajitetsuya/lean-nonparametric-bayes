/-
Copyright (c) 2026 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
Adapted from lean-hellinger for NonparametricBayes.
-/
module

public import NonparametricBayes.Hellinger.MLE.SieveRate
public import NonparametricBayes.Hellinger.Maximal.BernsteinMaximal

/-!
Corrected Theorem 8 and its corollaries, unconditionally. The maximal inequality
`BernsteinMaximalInequality` (van der Vaart and Wellner 2023, Theorem 2.14.18') is proved
as `bernsteinMaximalInequality` (`Maximal/BernsteinMaximal.lean`); each theorem here
applies the corresponding theorem of `Hellinger/MLE/SieveRate.lean` to that proof.
-/

@[expose] public section

namespace NonparametricBayes.Hellinger.MLE

universe u v

/-- **Corrected Theorem 8** under the annular entropy-tail condition (D). -/
theorem sieveMLERate : SieveMLERate.{u, v} :=
  sieveMLERate_of_bernsteinMaximal bernsteinMaximalInequality

/-- The ordinary `O_P` form when the Hellinger error is measurable. -/
theorem sieveMLERateMeasurable : SieveMLERateMeasurable.{u, v} :=
  sieveMLERateMeasurable_of_bernsteinMaximal bernsteinMaximalInequality

/-- The rate theorem under the power envelope (H). -/
theorem sieveMLERatePowerEnvelope : SieveMLERatePowerEnvelope.{u, v} :=
  sieveMLERatePowerEnvelope_of_bernsteinMaximal bernsteinMaximalInequality

/-- The rate theorem under the whole-sieve bound (G). -/
theorem sieveMLERateWholeSieve : SieveMLERateWholeSieve.{u, v} :=
  sieveMLERateWholeSieve_of_bernsteinMaximal bernsteinMaximalInequality

end NonparametricBayes.Hellinger.MLE
