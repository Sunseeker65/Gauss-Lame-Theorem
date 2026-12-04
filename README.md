# The Gauss–Lamé Theorem

Stephan U. Breu · Research preprint, version 2 · 4 December 2026

Exact Lamé Reduction, Constructive Floquet Stability and Spectral Isogeny in a Radiation Universe with Negative Cosmological Constant.

## Publication

[Paper (PDF)](docs/Gauss-Lame-Theorem-v2.pdf) · [LaTeX source](docs/Gauss-Lame-Theorem-v2.tex)

## Formal verification

`Lemniscatic.lean` contains 405 audited theorem declarations. The verification record for commit `75a1eebc857da0398fee78b992f39f9870100b8f` accepts all 405 theorem dependency reports, with dependencies restricted to `propext`, `Classical.choice` and `Quot.sound`. The archived report is available in [docs](docs/lemniscatic-verification-75a1eeb.log). The present source includes documentation updates; the verification workflow checks the current commit independently.

Lean and Mathlib are pinned to v4.36.0. To reproduce the verification, run `lake update`, `lake build --wfail` and `lake env lean Lemniscatic.lean`. GitHub Actions checks the theorem count, report coverage and axiom dependencies.
