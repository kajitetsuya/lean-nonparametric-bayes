# NonparametricBayes

A Lean 4 library for the theory of nonparametric Bayesian inference, built on [Mathlib](https://github.com/leanprover-community/mathlib4) and [lean-empirical-process](https://github.com/kajitetsuya/lean-empirical-process).
It formalizes selected results of Subhashis Ghosal and Aad van der Vaart, *Fundamentals of Nonparametric Bayesian Inference* (Cambridge University Press, 2017), from Chapter 1 through Chapter 14 and parts of the Appendices, together with selected results from the later literature.

The library covers posterior distributions and their versions, consistency, tests and contraction rates, Dirichlet processes and species sampling, mixtures, random series, Pólya trees, Gaussian process priors, model selection, empirical Bayes, fractional and variational posteriors, Bernstein–von Mises theorems, credible sets, and survival analysis.

## Find a result

The [result map](docs/Results.md) links 128 selected theorems to their Lean sources, with their relation to the source and the scope of each formalization.
The same selection is available in [declarations.json](declarations.json).
The [source notes](docs/Deviations.md) record counterexamples, corrections, open hypotheses, and parts of the listed results that are not included.

## Worked examples

| Result | Example |
| --- | --- |
| Contraction at the rate `1/√n` in the Bernoulli model with a uniform prior, at every interior truth, and a matching lower bound | [`Parametric.lean`](NonparametricBayesExamples/Parametric.lean), [`CoinLower.lean`](NonparametricBayesExamples/CoinLower.lean) |
| Almost sure contraction at the rate `√(log(n+1)/n)` in the same model | [`StrongInterior.lean`](NonparametricBayesExamples/StrongInterior.lean) |
| Contraction at the faster rate `1/(n+1)` when the true success probability is one | [`Bernoulli.lean`](NonparametricBayesExamples/Bernoulli.lean) |
| Two versions of one posterior that disagree under a sampling law outside the support of the prior | [`Versions.lean`](NonparametricBayesExamples/Versions.lean) |
| A law without atoms in the weak support of a Dirichlet process, but not in its Kolmogorov–Smirnov support | [`EdgeSupport.lean`](NonparametricBayesExamples/EdgeSupport.lean) |
| Two finite models in which a bound for fractional posteriors fails as printed | [`FractionalCounterexamples.lean`](NonparametricBayesExamples/FractionalCounterexamples.lean) |

## Build and verify

Install [Lean through elan](https://github.com/leanprover/elan), then build a fresh clone as follows.

```sh
git clone https://github.com/kajitetsuya/lean-nonparametric-bayes.git
cd lean-nonparametric-bayes
lake exe cache get
lake build
lake build NonparametricBayesExamples
lake env lean scripts/AxiomAudit.lean
```

`lake exe cache get` downloads compiled Mathlib files in a fresh clone.
Building the library and the modules of lean-empirical-process that it uses from source can take an hour or more.
The last command visits every declaration of the library and of the examples, private and generated ones included, and fails unless the axioms they depend on are among `propext`, `Classical.choice`, and `Quot.sound`.

The [GitHub Actions workflow](.github/workflows/build.yml) runs these checks on pull requests to `main` and can also be started manually.

The toolchain is Lean `4.37.1`. In `lake-manifest.json`, Mathlib is pinned to commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`, lean-empirical-process to version `0.3.0` (commit `aa2dc05f7c4aa2c8715e90c4b5a2fc324dcfa845`), and lean-stochastic-limit, which lean-empirical-process requires, to version `0.1.0` (commit `a747b283247dbe545c61c8d7075f729000daad20`).
A project that depends on this package must use the same Mathlib commit.
To use the tagged release, add the following to your project’s `lakefile.toml`.

```toml
[[require]]
name = "NonparametricBayes"
git = "https://github.com/kajitetsuya/lean-nonparametric-bayes.git"
rev = "v0.1.0"
```

Import the root module to use the full library.

```lean
import NonparametricBayes

open NonparametricBayes

#check @schwartz_consistency
#check @contracts_iid
#check @IsDirichletProcess.posterior_iid
#check @LocalAsymptoticNormality.functional_bernstein_von_mises
#check @DirichletDonsker.bernstein_von_mises_outerAS
```

The files are grouped by topic, for example in `NonparametricBayes/Dirichlet` and `NonparametricBayes/GaussianProcess`.

## Scope and status

The library follows the book by topic but does not formalize every statement in it.
The coverage plan had 144 targets, 114 from the book and 30 from the literature. All of them were closed under the project’s coverage criteria, which allow a corrected statement, a counterexample, or a theorem with explicit hypotheses in place of the printed one.
The functional limit theorems over classes of functions use [lean-empirical-process](https://github.com/kajitetsuya/lean-empirical-process). Examples are the Bernstein–von Mises theorems for the Dirichlet and Pitman–Yor processes over a Donsker class and for the cumulative hazard in survival analysis.
[Section (c) of the source notes](docs/Deviations.md#c-results-that-are-not-included) lists the parts of the listed theorems that are not included.

A result that the library uses but does not prove is never an axiom.
It appears as a hypothesis of each theorem that needs it, so the type of a theorem shows everything it assumes.
Many theorems in the later parts take conditions on the model as hypotheses, such as a local expansion of the likelihood. The library does not verify them for particular models unless the notes say so.

## How the library was produced

I directed the formalization, selected the results, and set the proof standard.
AI coding agents from Anthropic and OpenAI wrote the Lean code.
The development process included separate agent reviews comparing formal statements with their sources.
The release audit checks the axioms used by the library and its examples, including private and generated declarations.

Lean checks proofs against their formal statements.
The accuracy of the translation from each mathematical source is a separate judgment.
The result map and accompanying notes document the scope of the formalizations and their departures from the published statements.

## Citation and license

Citation metadata is in [CITATION.cff](CITATION.cff).
The license for version `0.1.0` is [Apache-2.0](LICENSE); see also [CREDITS.md](CREDITS.md).
