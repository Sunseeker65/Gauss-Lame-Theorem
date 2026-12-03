import Mathlib

/-!
# The Lemniscatic Universe — Lean certificate, phase 1: the scalar sector as Lamé l = 1

Companion to S. U. Breu, *The Lemniscatic Universe* (working paper, December 2026),
Section 6, "Proof of scalar stability", and appendix script Q.

Background: radiation with cosmological constant `Λ = -3 lam` and curvature `K` in conformal
time, `a'^2 = C - K a^2 - lam a^4`. This module certifies the algebraic and
differential-equation steps of the reduction of the scalar sector to the Lamé equation with
`l = 1`:

* `hubble_weierstrass`: along every solution, `P = H^2 + 2K/3 = C/a^2 - lam a^2 - K/3`
  satisfies the Weierstrass equation `P'^2 = 4P^3 - g2 P - g3` with the stated invariants.
* `bardeen_potential`: the potential of `u = a^2 Φ` is `2P + 2K/3` (Lamé, `l = 1`).
* `cubic_factor_complex`: the roots of `4e^3 - g2 e - g3` are `2K/3` and `-K/3 ± 2i√(C lam)`,
  so the band edges `E = 2K/3 - e` are `0` and `K ∓ 2i√(C lam)`.
* `mukhanov_flat`: the Mukhanov potential of the flat case is `8a^2/(1 - a^4)`.
* `gauss_root`, `gauss_g2`, `weierstrass_scaling`: the flat scalar curve (`g2 = -16`) is the
  lemniscatic tensor curve (`g2 = 4`) rescaled by `μ = (1 + i)/2`, multiplication in `ℤ[i]`.
* `lame_sn`, `lame_cn`, `lame_dn`, `cn_friedmann`: for any functions satisfying the Jacobi
  system, `sn, cn, dn` solve the Lamé equation at `h = 1 + m, 1, m`, and `A·cn` solves the
  closed Friedmann equation (tensor band edges).

Not covered: the analytic Weierstrass ℘ of Mathlib is not identified with `P` (only the ODE is
certified), Hermite's solution and the Floquet stability argument, and the physical
derivation of the perturbation equations.
-/

namespace LemScalar

open Complex

/-- Weierstrass invariants of the scalar curve. -/
noncomputable def g2 (C K lam : ℝ) : ℝ := 4 * K ^ 2 / 3 - 16 * C * lam

/-- Weierstrass invariants of the scalar curve. -/
noncomputable def g3 (C K lam : ℝ) : ℝ := 32 * C * K * lam / 3 + 8 * K ^ 3 / 27

/-- The Hubble identity `(H²)'² = 4 H² ((H² + K)² + 4 C lam)` written in the scale factor,
with `(H²)' = (-2C/a³ - 2 lam a) a'` and `a'² = C - K a² - lam a⁴`. -/
theorem hubble_identity (C K lam a : ℝ) (ha : a ≠ 0) :
    (-2 * C / a ^ 3 - 2 * lam * a) ^ 2 * (C - K * a ^ 2 - lam * a ^ 4)
      = 4 * ((C - K * a ^ 2 - lam * a ^ 4) / a ^ 2) *
        (((C - K * a ^ 2 - lam * a ^ 4) / a ^ 2 + K) ^ 2 + 4 * C * lam) := by
  field_simp
  ring

/-- Factorisation of the Weierstrass cubic. -/
theorem cubic_factor (C K lam e : ℝ) :
    4 * e ^ 3 - g2 C K lam * e - g3 C K lam
      = 4 * (e - 2 * K / 3) * ((e + K / 3) ^ 2 + 4 * C * lam) := by
  simp only [g2, g3]
  ring

/-- `P = C/a² - lam a² - K/3 = H² + 2K/3` satisfies the Weierstrass relation pointwise. -/
theorem weierstrass_form (C K lam a : ℝ) (ha : a ≠ 0) :
    (-2 * C / a ^ 3 - 2 * lam * a) ^ 2 * (C - K * a ^ 2 - lam * a ^ 4)
      = 4 * (C / a ^ 2 - lam * a ^ 2 - K / 3) ^ 3
        - g2 C K lam * (C / a ^ 2 - lam * a ^ 2 - K / 3) - g3 C K lam := by
  simp only [g2, g3]
  field_simp
  ring

/-- The Bardeen potential of `u = a² Φ` is `2C/a² - 2 lam a² = 2 P + 2K/3`. -/
theorem bardeen_potential (C K lam a : ℝ) (ha : a ≠ 0) :
    2 * C / a ^ 2 - 2 * lam * a ^ 2
      = 2 * ((C - K * a ^ 2 - lam * a ^ 4) / a ^ 2 + 2 * K / 3) + 2 * K / 3 := by
  field_simp
  ring

/-- Differential form: along any solution of `a'² = C - K a² - lam a⁴` with `a ≠ 0`, the function
`P = C a⁻² - lam a² - K/3` has derivative `(-2C/a³ - 2 lam a) a'` and satisfies
`P'² = 4P³ - g2 P - g3`. -/
theorem hubble_weierstrass (C K lam : ℝ) (a : ℝ → ℝ) (v t : ℝ) (ha : a t ≠ 0)
    (hd : HasDerivAt a v t) (hF : v ^ 2 = C - K * a t ^ 2 - lam * a t ^ 4) :
    HasDerivAt (fun s => C * (a s ^ 2)⁻¹ - lam * a s ^ 2 - K / 3)
        ((-2 * C / a t ^ 3 - 2 * lam * a t) * v) t ∧
      ((-2 * C / a t ^ 3 - 2 * lam * a t) * v) ^ 2
        = 4 * (C * (a t ^ 2)⁻¹ - lam * a t ^ 2 - K / 3) ^ 3
          - g2 C K lam * (C * (a t ^ 2)⁻¹ - lam * a t ^ 2 - K / 3) - g3 C K lam := by
  constructor
  · have h2 : HasDerivAt (fun s => a s ^ 2) (2 * a t * v) t := by
      have hfun : (fun s => a s ^ 2) = (fun y => a y * a y) := by
        funext s
        ring
      rw [hfun]
      exact (hd.mul hd).congr_deriv (by ring)
    have hinv := h2.inv (pow_ne_zero 2 ha)
    have htot := ((hinv.const_mul C).sub (h2.const_mul lam)).sub_const (K / 3)
    refine htot.congr_deriv ?_
    field_simp <;> ring
  · rw [mul_pow, hF]
    simp only [g2, g3]
    field_simp
    ring

/-- Flat case `C = lam = 1`: `H' = a''/a - H² = -(1 + a⁴)/a²` with `a'' = -2a³`. -/
theorem hp_flat (a : ℝ) (ha : a ≠ 0) :
    -2 * a ^ 3 / a - (1 - a ^ 4) / a ^ 2 = -(1 + a ^ 4) / a ^ 2 := by
  field_simp
  ring

/-- Flat case: the Mukhanov potential `2(H'/H)² - 2H²` equals `8a²/(1 - a⁴)`. -/
theorem mukhanov_flat (a : ℝ) (ha : a ≠ 0) (h1 : 1 - a ^ 4 ≠ 0) :
    2 * (-(1 + a ^ 4) / a ^ 2) ^ 2 / ((1 - a ^ 4) / a ^ 2) - 2 * ((1 - a ^ 4) / a ^ 2)
      = 8 * a ^ 2 / (1 - a ^ 4) := by
  field_simp
  ring

/-- The quadratic factor over `ℂ`. -/
theorem edge_factor (C K lam s : ℝ) (hs : s ^ 2 = C * lam) (e : ℂ) :
    (e + (K : ℂ) / 3) ^ 2 + 4 * (C : ℂ) * (lam : ℂ)
      = (e + (K : ℂ) / 3 - 2 * I * (s : ℂ)) * (e + (K : ℂ) / 3 + 2 * I * (s : ℂ)) := by
  have h2 : (C : ℂ) * (lam : ℂ) = (s : ℂ) ^ 2 := by exact_mod_cast hs.symm
  have hI : I ^ 2 = (-1 : ℂ) := I_sq
  linear_combination 4 * h2 + 4 * (s : ℂ) ^ 2 * hI

/-- The Weierstrass cubic over `ℂ` has the roots `2K/3` and `-K/3 ± 2i√(C lam)`. -/
theorem cubic_factor_complex (C K lam s : ℝ) (hs : s ^ 2 = C * lam) (e : ℂ) :
    4 * e ^ 3 - (g2 C K lam : ℂ) * e - (g3 C K lam : ℂ)
      = 4 * (e - 2 * (K : ℂ) / 3) * (e - (-(K : ℂ) / 3 + 2 * I * (s : ℂ)))
        * (e - (-(K : ℂ) / 3 - 2 * I * (s : ℂ))) := by
  have h2 : (C : ℂ) * (lam : ℂ) = (s : ℂ) ^ 2 := by exact_mod_cast hs.symm
  have hI : I ^ 2 = (-1 : ℂ) := I_sq
  simp only [g2, g3]
  push_cast
  linear_combination 16 * (e - 2 * (K : ℂ) / 3) * h2
    + 16 * (e - 2 * (K : ℂ) / 3) * (s : ℂ) ^ 2 * hI

/-- Band edges `E = 2K/3 - e` belonging to the three roots. -/
theorem band_edges (K s : ℝ) :
    2 * (K : ℂ) / 3 - 2 * (K : ℂ) / 3 = 0 ∧
    2 * (K : ℂ) / 3 - (-(K : ℂ) / 3 + 2 * I * (s : ℂ)) = (K : ℂ) - 2 * I * (s : ℂ) ∧
    2 * (K : ℂ) / 3 - (-(K : ℂ) / 3 - 2 * I * (s : ℂ)) = (K : ℂ) + 2 * I * (s : ℂ) := by
  refine ⟨by ring, by ring, by ring⟩

/-- Flat scalar invariants `g2 = -16`, `g3 = 0` (units `C = lam = 1`). -/
theorem g2_flat : g2 1 0 1 = -16 := by
  norm_num [g2]

/-- Flat scalar invariants `g2 = -16`, `g3 = 0` (units `C = lam = 1`). -/
theorem g3_flat : g3 1 0 1 = 0 := by
  norm_num [g3]

/-- `((1 + i)/2)⁴ = -1/4`: multiplication by `1 + i` in `ℤ[i]`. -/
theorem gauss_root : ((1 + I) / 2 : ℂ) ^ 4 = -1 / 4 := by
  have hI : I ^ 2 = (-1 : ℂ) := I_sq
  linear_combination ((I ^ 2 + 4 * I + 5) / 16) * hI

/-- The rescaling `μ = (1 + i)/2` sends the lemniscatic invariant `g2 = 4` to `μ⁻⁴ · 4 = -16`. -/
theorem gauss_g2 : (((1 + I) / 2 : ℂ)⁻¹) ^ 4 * 4 = -16 := by
  rw [inv_pow, gauss_root]
  norm_num

/-- Homogeneity of the Weierstrass equation with `g3 = 0`: if `p'² = 4p³ - g p`, then
`q(z) = μ⁻² p(z/μ)` satisfies `q'² = 4q³ - (μ⁻⁴ g) q`. -/
theorem weierstrass_scaling (p p' : ℂ → ℂ) (g μ : ℂ)
    (hd : ∀ z, HasDerivAt p (p' z) z) (hode : ∀ z, p' z ^ 2 = 4 * p z ^ 3 - g * p z) (z : ℂ) :
    HasDerivAt (fun w => μ⁻¹ ^ 2 * p (w / μ)) (μ⁻¹ ^ 3 * p' (z / μ)) z ∧
      (μ⁻¹ ^ 3 * p' (z / μ)) ^ 2
        = 4 * (μ⁻¹ ^ 2 * p (z / μ)) ^ 3 - (μ⁻¹ ^ 4 * g) * (μ⁻¹ ^ 2 * p (z / μ)) := by
  constructor
  · have h1 : HasDerivAt (fun w : ℂ => w / μ) (1 / μ) z := (hasDerivAt_id' z).div_const μ
    have h2 := ((hd (z / μ)).comp z h1).const_mul (μ⁻¹ ^ 2)
    exact h2.congr_deriv (by ring)
  · rw [mul_pow, hode (z / μ)]
    ring

/-- Tensor band edge `h = 1 + m`: `sn'' + (1 + m - 2m sn²) sn = 0` for any Jacobi system. -/
theorem lame_sn (m : ℝ) (sn cn dn : ℝ → ℝ)
    (hc : ∀ u, HasDerivAt cn (-(sn u * dn u)) u)
    (hd : ∀ u, HasDerivAt dn (-(m * (sn u * cn u))) u)
    (h1 : ∀ u, sn u ^ 2 + cn u ^ 2 = 1) (h2 : ∀ u, dn u ^ 2 + m * sn u ^ 2 = 1) (u : ℝ) :
    HasDerivAt (fun x => cn x * dn x) (-((1 + m) - 2 * m * sn u ^ 2) * sn u) u :=
  ((hc u).mul (hd u)).congr_deriv
    (by linear_combination (-sn u) * h2 u + (-m * sn u) * h1 u)

/-- Tensor band edge `h = 1`: `cn'' + (1 - 2m sn²) cn = 0` for any Jacobi system. -/
theorem lame_cn (m : ℝ) (sn cn dn : ℝ → ℝ)
    (hs : ∀ u, HasDerivAt sn (cn u * dn u) u)
    (hd : ∀ u, HasDerivAt dn (-(m * (sn u * cn u))) u)
    (h2 : ∀ u, dn u ^ 2 + m * sn u ^ 2 = 1) (u : ℝ) :
    HasDerivAt (fun x => -(sn x * dn x)) (-(1 - 2 * m * sn u ^ 2) * cn u) u :=
  ((hs u).mul (hd u)).neg.congr_deriv (by linear_combination (-cn u) * h2 u)

/-- Tensor band edge `h = m`: `dn'' + (m - 2m sn²) dn = 0` for any Jacobi system. -/
theorem lame_dn (m : ℝ) (sn cn dn : ℝ → ℝ)
    (hs : ∀ u, HasDerivAt sn (cn u * dn u) u)
    (hc : ∀ u, HasDerivAt cn (-(sn u * dn u)) u)
    (h1 : ∀ u, sn u ^ 2 + cn u ^ 2 = 1) (u : ℝ) :
    HasDerivAt (fun x => -(m * (sn x * cn x))) (-(m - 2 * m * sn u ^ 2) * dn u) u :=
  (((hs u).mul (hc u)).const_mul m).neg.congr_deriv (by linear_combination (-m * dn u) * h1 u)

/-- The closed background: if `c'² = (1 - c²)(1 - m + m c²)` (the cn equation), then `A ω c'`
and `A c` satisfy `a'² = C - a² - lam a⁴` with `ω² = 1 + 2 lam A²`, `m ω² = lam A²`,
`C = A²(1 + lam A²)`. -/
theorem cn_friedmann (A ω m lam C c c' : ℝ) (hω : ω ^ 2 = 1 + 2 * lam * A ^ 2)
    (hm : m * ω ^ 2 = lam * A ^ 2) (hC : C = A ^ 2 * (1 + lam * A ^ 2))
    (hc : c' ^ 2 = (1 - c ^ 2) * (1 - m + m * c ^ 2)) :
    (A * ω * c') ^ 2 = C - (A * c) ^ 2 - lam * (A * c) ^ 4 := by
  linear_combination A ^ 2 * ω ^ 2 * hc + A ^ 2 * (1 - c ^ 2) * hω
    - A ^ 2 * (1 - c ^ 2) ^ 2 * hm - hC

end LemScalar

#print axioms LemScalar.hubble_identity
#print axioms LemScalar.cubic_factor
#print axioms LemScalar.weierstrass_form
#print axioms LemScalar.bardeen_potential
#print axioms LemScalar.hubble_weierstrass
#print axioms LemScalar.hp_flat
#print axioms LemScalar.mukhanov_flat
#print axioms LemScalar.edge_factor
#print axioms LemScalar.cubic_factor_complex
#print axioms LemScalar.band_edges
#print axioms LemScalar.g2_flat
#print axioms LemScalar.g3_flat
#print axioms LemScalar.gauss_root
#print axioms LemScalar.gauss_g2
#print axioms LemScalar.weierstrass_scaling
#print axioms LemScalar.lame_sn
#print axioms LemScalar.lame_cn
#print axioms LemScalar.lame_dn
#print axioms LemScalar.cn_friedmann

namespace LemScalar

/-! ## Package B: constructive amplitude and regular first-order system
The scalar variable is q = a*u. The auxiliary variable p is normalized so that
q' = (D'/2D) q + (a²/D) p, p' = (D'/2D) p - (N a²/D) q.
Here D = v² + E a² and N = E ((E-K)² + 4 C lam).
No analytic continuation or global existence is assumed in the algebraic lemmas.
-/

noncomputable def ampSq (a v E : ℝ) : ℝ := v^2 + E*a^2
noncomputable def phaseSq (C K lam E : ℝ) : ℝ := E*((E-K)^2+4*C*lam)
noncomputable def ampJet (a v E K lam : ℝ) : ℝ :=
  2*a*v*(E-K-2*lam*a^2)
noncomputable def ampJet2 (a v E K lam : ℝ) : ℝ :=
  2*(v^2+a*(-K*a-2*lam*a^3))*(E-K-2*lam*a^2)-8*lam*a^2*v^2

/-- Strict positivity, including at a zero or a turnaround. -/
theorem ampSq_pos (a v C K lam E : ℝ) (hC : 0 < C) (hE : 0 < E)
    (hF : v^2 = C-K*a^2-lam*a^4) : 0 < ampSq a v E := by
  unfold ampSq
  by_cases ha : a = 0
  · subst a
    have hv : v^2 = C := by simpa using hF
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
    rw [hv]
    exact hC
  · have h : 0 < a^2 := sq_pos_of_ne_zero ha
    nlinarith [mul_pos hE h, sq_nonneg v]

/-- The squared phase speed constant is strictly positive. -/
theorem phaseSq_pos (C K lam E : ℝ) (hC : 0 < C) (hl : 0 < lam)
    (hE : 0 < E) : 0 < phaseSq C K lam E := by
  unfold phaseSq
  apply mul_pos hE
  nlinarith [sq_nonneg (E-K), mul_pos hC hl]

/-- The first amplitude jet follows from the background ODE. -/
theorem ampSq_deriv (a v : ℝ → ℝ) (E K lam t : ℝ)
    (ha : HasDerivAt a (v t) t)
    (hv : HasDerivAt v (-K*a t-2*lam*a t^3) t) :
    HasDerivAt (fun s => ampSq (a s) (v s) E)
      (ampJet (a t) (v t) E K lam) t := by
  unfold ampSq ampJet
  exact ((hv.pow 2).add ((ha.pow 2).const_mul E)).congr_deriv (by ring)

/-- The second amplitude jet follows by the product rule. -/
theorem ampJet_deriv (a v : ℝ → ℝ) (E K lam t : ℝ)
    (ha : HasDerivAt a (v t) t)
    (hv : HasDerivAt v (-K*a t-2*lam*a t^3) t) :
    HasDerivAt (fun s => ampJet (a s) (v s) E K lam)
      (ampJet2 (a t) (v t) E K lam) t := by
  unfold ampJet ampJet2
  have hc : HasDerivAt (fun s => E-K-2*lam*a s^2)
      (- (2*lam*(2*a t*v t))) t := by
    exact ((hasDerivAt_const t (E-K)).sub ((ha.pow 2).const_mul (2*lam))).congr_deriv (by ring)
  have hb := ((ha.const_mul (2:ℝ)).mul hv).mul hc
  exact hb.congr_deriv (by ring)

/-- The denominator-free amplitude identity.  This is the key cancellation in
    the constructive proof and holds at the zeros as well. -/
theorem amplitude_identity (a v C K lam E : ℝ)
    (hF : v^2 = C-K*a^2-lam*a^4) :
    a*(2*ampSq a v E*ampJet2 a v E K lam - (ampJet a v E K lam)^2
      +4*(E-K+2*lam*a^2)*(ampSq a v E)^2-4*phaseSq C K lam E*a^4)
      -4*v*ampSq a v E*ampJet a v E K lam = 0 := by
  unfold ampSq ampJet ampJet2 phaseSq
  linear_combination (16*E*a^5*lam)*hF

/-- The coefficient of q in the transformed scalar ODE. -/
theorem rescaled_potential (a v C K lam E : ℝ) (ha : a ≠ 0)
    (hF : v^2 = C-K*a^2-lam*a^4) :
    2*v^2/a^2-(-K*a-2*lam*a^3)/a-(2*C/a^2-2*lam*a^2)+E
      = E-K+2*lam*a^2 := by
  rw [hF]
  field_simp
  ring

/-- Pointwise algebra for the conserved energy of the regular first-order system. -/
theorem regular_energy_identity (D d a N q p : ℝ) (hD : D ≠ 0) :
    (2*N*q*(d/(2*D)*q+a^2/D*p)+2*p*(d/(2*D)*p-N*a^2/D*q))*D
      -(N*q^2+p^2)*d = 0 := by
  field_simp
  ring

/-- A positive quadratic invariant bounds the rescaled scalar variable. -/
theorem regular_energy_bound (D N q p J : ℝ) (hN : 0 < N)
    (hJ : N*q^2+p^2 = J*D) : q^2 ≤ J*D/N := by
  apply (le_div_iff₀ hN).2
  nlinarith [sq_nonneg p]

end LemScalar

#print axioms LemScalar.ampSq_pos
#print axioms LemScalar.phaseSq_pos
#print axioms LemScalar.ampSq_deriv
#print axioms LemScalar.ampJet_deriv
#print axioms LemScalar.amplitude_identity
#print axioms LemScalar.rescaled_potential
#print axioms LemScalar.regular_energy_identity
#print axioms LemScalar.regular_energy_bound
