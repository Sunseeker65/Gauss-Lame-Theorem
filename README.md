# The Gauss–Lamé Theorem

Stephan U. Breu · Version 2 · 4 December 2026

Exact Lamé Reduction, Constructive Floquet Stability and Spectral Isogeny in a Radiation Universe with Negative Cosmological Constant.

## Publication

[Paper (PDF)](docs/Gauss-Lame-Theorem-v2.pdf) · [LaTeX source](docs/Gauss-Lame-Theorem-v2.tex)

## Formal verification

`Lemniscatic.lean` contains 405 audited theorem declarations. The final verification of commit [`915fdf609c17f40cf078331633fdf2a21fb94dcf`](https://github.com/Sunseeker65/Gauss-Lame-Theorem/commit/915fdf609c17f40cf078331633fdf2a21fb94dcf) accepts all 405 theorem dependency reports, with dependencies restricted to `propext`, `Classical.choice` and `Quot.sound`.

[Final verification report](docs/lemniscatic-verification-915fdf6.log) · [Earlier verification report](docs/lemniscatic-verification-75a1eeb.log).

Lean and Mathlib are pinned to v4.36.0. To reproduce the verification, run `lake update`, `lake build --wfail` and `lake env lean Lemniscatic.lean`. GitHub Actions checks the theorem count, report coverage and axiom dependencies.
