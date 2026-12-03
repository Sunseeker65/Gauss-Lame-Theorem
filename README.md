# The Lemniscatic Universe — Lean certificate, phase 1

Companion to Stephan U. Breu, *The Lemniscatic Universe* (working paper, December 2026), Section 6, "Proof of scalar stability", and appendix script Q.

`Lemniscatic.lean` states 19 theorems over ℝ and ℂ that certify the algebraic and differential-equation steps of the reduction of the scalar sector to the Lamé equation with l = 1:

- the Hubble identity and the Weierstrass form of H² + 2K/3 along every solution of a′² = C − Ka² − λa⁴ (`hubble_identity`, `weierstrass_form`, `hubble_weierstrass`),
- the Bardeen potential 2C/a² − 2λa² = 2℘ + 2K/3 (`bardeen_potential`),
- the factorisation of the Weierstrass cubic and the band edges 0 and K ∓ 2i√(Cλ) (`cubic_factor`, `edge_factor`, `cubic_factor_complex`, `band_edges`),
- the flat Mukhanov potential 8a²/(1 − a⁴) (`hp_flat`, `mukhanov_flat`),
- the Gaussian isogeny: ((1 + i)/2)⁴ = −1/4, μ⁻⁴·4 = −16, and homogeneity of the Weierstrass equation (`gauss_root`, `gauss_g2`, `weierstrass_scaling`, `g2_flat`, `g3_flat`),
- the tensor band-edge eigenfunctions sn, cn, dn of the Lamé equation for any Jacobi system, and the cn background of the closed universe (`lame_sn`, `lame_cn`, `lame_dn`, `cn_friedmann`).

Not covered: the identification of the certified ODE with Mathlib's Weierstrass ℘, Hermite's solution and the Floquet stability argument, and the physical derivation of the perturbation equations.

Every identity was checked with SymPy before formalisation. The source contains no admitted proofs and no user-declared axioms. The workflow builds with `--wfail` and accepts only the standard axioms propext, Classical.choice and Quot.sound for all 19 theorems.

Run locally: `lake update`, `lake exe cache get`, `lake build --wfail`, then `lake env lean Lemniscatic.lean` for the axiom reports.
