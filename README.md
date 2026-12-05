# The Gauss–Lamé Theorem

**Stephan U. Breu · Version 3 · 5 December 2026**

Exact Lamé Reduction, Constructive Floquet Stability and Spectral Isogeny in a Radiation Universe with Negative Cosmological Constant.

## Publication

[Version 3 on Zenodo — DOI 10.5281/zenodo.24874874](https://doi.org/10.5281/zenodo.24874874)

## Mathematical results

The theorem establishes an exact spectral correspondence between scalar and tensor perturbations of a radiation universe with negative cosmological constant and arbitrary real spatial curvature. The bidirectional Bardeen–Lamé reduction and a polynomial regular frame provide unique canonical meromorphic continuation through every real zero of the scale factor. The constructive solution theory classifies scalar Floquet stability for all real spectral energies, including positive-energy resonances, the negative exceptional energy and zero-energy secular drift.

A degree-two spectral isogeny maps the upper tensor band bijectively onto the positive scalar spectrum and gives the exact phase relation Θₛ = 2Θₜ − √E L − π. The classical Weierstrass and Hermite representations agree with the constructive scalar solutions at regular phases and as meromorphic germs at every real crossing. Their monodromy matrices are conjugate. Both perturbation potentials satisfy the same stationary KdV differential hierarchy.

The results concern the reduced linear perturbation equations. Canonical meromorphic continuation does not establish a covariant continuation of the degenerate spacetime metric.

## Formal verification

`Lemniscatic.lean` contains 564 audited theorem declarations, including supporting lemmas. The final verification of commit [`4e308c5c038bb3ae2d8d4488713d83ce77de2571`](https://github.com/Sunseeker65/Gauss-Lame-Theorem/commit/4e308c5c038bb3ae2d8d4488713d83ce77de2571) accepts all 564 theorem dependency reports, restricted to `propext`, `Classical.choice` and `Quot.sound`. No audited declaration depends on `sorryAx` or an additional axiom. The closing theorem `LemScalar.h42_full_certificate` assembles 23 mathematical fields.

## Reproducibility

Lean and Mathlib are pinned to v4.36.0. The archived `lake-manifest.json` fixes Mathlib at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and records the exact revisions of its eight additional dependencies.

Use the archived source, toolchain, project configuration and manifest together in the project root. With Elan installed, run:

```sh
lake exe cache get
lake build --wfail
lake env lean Lemniscatic.lean
```

Do not run `lake update` when reproducing the archived dependency state. The GitHub Actions workflow checks theorem counts, report coverage and axiom dependencies, and archives the verification log, dependency manifest and SHA-256 checksums. The final verification log is `lemniscatic-verification-4e308c5.log`.

The paper and reproducibility materials are archived under the Version 3 DOI above.
