# Credits

Copyright 2026 Tetsuya Kaji. The source headers identify this copyright and the Apache-2.0 license.

The library builds on [Lean 4](https://github.com/leanprover/lean4) and [Mathlib](https://github.com/leanprover-community/mathlib4). The package manifest pins the Mathlib revision and the other packages that Lake fetches. Mathlib and [lean-empirical-process](https://github.com/kajitetsuya/lean-empirical-process) by Tetsuya Kaji, version 0.3.0, distributed under Apache 2.0, are the direct dependencies. Version 0.3.0 of lean-empirical-process requires [lean-stochastic-limit](https://github.com/kajitetsuya/lean-stochastic-limit) 0.1.0, so Lake fetches that package too, but no module of this library imports it.

The principal mathematical reference is Subhashis Ghosal and Aad van der Vaart, *Fundamentals of Nonparametric Bayesian Inference*, Cambridge University Press (2017), [doi:10.1017/9781139029834](https://doi.org/10.1017/9781139029834). The module docstrings give result-level attributions for the book and for the results taken from other publications. The [source notes](docs/Deviations.md#d-sources) list those publications.

The modules in `NonparametricBayes/Hellinger` are adapted from [lean-hellinger](https://github.com/kajitetsuya/lean-hellinger) by Tetsuya Kaji, distributed under Apache 2.0. They follow Tetsuya Kaji (2026), [The Hellinger bounds on the Kullback–Leibler divergence and the Bernstein norm](https://doi.org/10.1007/s42973-026-00243-x), and Aad W. van der Vaart and Jon A. Wellner, *Weak Convergence and Empirical Processes*, second edition, Springer (2023). This library does not depend on lean-hellinger.
