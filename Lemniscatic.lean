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
    field_simp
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
  exact hb.congr_deriv (by
    simp only [Pi.mul_apply]
    ring)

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

namespace LemScalar

/-! ## Package C: global conservation and uniqueness of the regular system.
The independent coefficient D is positive along the complete trajectory.
These results do not yet identify the regular system with the singular scalar ODE.
-/

noncomputable def regularEnergy (N D q p : ℝ) : ℝ := (N*q^2+p^2)/D

/-- Actual differentiation of the invariant, not just a polynomial identity. -/
theorem regularEnergy_deriv (D a q p : ℝ → ℝ) (N d t : ℝ)
    (hD : D t ≠ 0) (hd : HasDerivAt D d t)
    (hq : HasDerivAt q (d/(2*D t)*q t+(a t)^2/D t*p t) t)
    (hp : HasDerivAt p (d/(2*D t)*p t-N*(a t)^2/D t*q t) t) :
    HasDerivAt (fun s => regularEnergy N (D s) (q s) (p s)) 0 t := by
  unfold regularEnergy
  have hn := ((hq.pow 2).const_mul N).add (hp.pow 2)
  apply (hn.div hd hD).congr_deriv
  simp only [Pi.add_apply, Pi.pow_apply]
  have he := regular_energy_identity (D t) d (a t) N (q t) (p t) hD
  apply (div_eq_iff (pow_ne_zero 2 hD)).2
  linear_combination he

/-- Global conservation along every differentiable trajectory of the system. -/
theorem regularEnergy_constant (D a q p d : ℝ → ℝ) (N : ℝ)
    (hD : ∀ t, 0 < D t) (hd : ∀ t, HasDerivAt D (d t) t)
    (hq : ∀ t, HasDerivAt q (d t/(2*D t)*q t+(a t)^2/D t*p t) t)
    (hp : ∀ t, HasDerivAt p (d t/(2*D t)*p t-N*(a t)^2/D t*q t) t)
    (s t : ℝ) : regularEnergy N (D s) (q s) (p s) =
      regularEnergy N (D t) (q t) (p t) := by
  have h (x : ℝ) := regularEnergy_deriv D a q p N (d x) x (ne_of_gt (hD x)) (hd x) (hq x) (hp x)
  exact is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt) (fun x => (h x).deriv) s t

/-- A uniform upper bound on D gives a uniform bound on both solution coordinates. -/
theorem regularEnergy_uniform_bound (N D q p J B : ℝ)
    (hN : 0 < N) (hD : 0 < D) (hB : D ≤ B)
    (hJ : regularEnergy N D q p = J) :
    q^2 ≤ J*B/N ∧ p^2 ≤ J*B := by
  unfold regularEnergy at hJ
  have he := (div_eq_iff (ne_of_gt hD)).mp hJ
  have hj : 0 ≤ J := by
    rw [← hJ]
    exact div_nonneg (add_nonneg (mul_nonneg hN.le (sq_nonneg q)) (sq_nonneg p)) hD.le
  have hb := mul_le_mul_of_nonneg_left hB hj
  constructor
  · apply (le_div_iff₀ hN).2
    nlinarith [sq_nonneg p]
  · nlinarith [mul_nonneg hN.le (sq_nonneg q)]

/-- A zero invariant forces the whole regular state to vanish. -/
theorem regularEnergy_zero (N D q p : ℝ) (hN : 0 < N) (hD : 0 < D)
    (h : regularEnergy N D q p = 0) : q = 0 ∧ p = 0 := by
  unfold regularEnergy at h
  have he := (div_eq_iff (ne_of_gt hD)).mp h
  have hq : q^2 = 0 := by
    by_contra hn
    have hpos : 0 < q^2 := lt_of_le_of_ne (sq_nonneg q) (Ne.symm hn)
    nlinarith [mul_pos hN hpos, sq_nonneg p]
  have hp : p^2 = 0 := by nlinarith
  exact ⟨sq_eq_zero_iff.mp hq, sq_eq_zero_iff.mp hp⟩

/-- Uniqueness of a global regular trajectory with zero initial data. -/
theorem regularSystem_zero_unique (D a q p d : ℝ → ℝ) (N s : ℝ)
    (hN : 0 < N) (hD : ∀ t, 0 < D t)
    (hd : ∀ t, HasDerivAt D (d t) t)
    (hq : ∀ t, HasDerivAt q (d t/(2*D t)*q t+(a t)^2/D t*p t) t)
    (hp : ∀ t, HasDerivAt p (d t/(2*D t)*p t-N*(a t)^2/D t*q t) t)
    (hqs : q s = 0) (hps : p s = 0) (t : ℝ) : q t = 0 ∧ p t = 0 := by
  apply regularEnergy_zero N (D t) (q t) (p t) hN (hD t)
  rw [regularEnergy_constant D a q p d N hD hd hq hp t s]
  simp [regularEnergy, hqs, hps]

/-- Uniqueness for arbitrary common initial data, by linearity and the positive invariant. -/
theorem regularSystem_unique (D a q₁ p₁ q₂ p₂ d : ℝ → ℝ) (N s : ℝ)
    (hN : 0 < N) (hD : ∀ t, 0 < D t)
    (hd : ∀ t, HasDerivAt D (d t) t)
    (hq₁ : ∀ t, HasDerivAt q₁ (d t/(2*D t)*q₁ t+(a t)^2/D t*p₁ t) t)
    (hp₁ : ∀ t, HasDerivAt p₁ (d t/(2*D t)*p₁ t-N*(a t)^2/D t*q₁ t) t)
    (hq₂ : ∀ t, HasDerivAt q₂ (d t/(2*D t)*q₂ t+(a t)^2/D t*p₂ t) t)
    (hp₂ : ∀ t, HasDerivAt p₂ (d t/(2*D t)*p₂ t-N*(a t)^2/D t*q₂ t) t)
    (hqs : q₁ s = q₂ s) (hps : p₁ s = p₂ s) (t : ℝ) : q₁ t = q₂ t ∧ p₁ t = p₂ t := by
  have hq (x : ℝ) : HasDerivAt (fun y => q₁ y-q₂ y)
      (d x/(2*D x)*(q₁ x-q₂ x)+(a x)^2/D x*(p₁ x-p₂ x)) x :=
    ((hq₁ x).sub (hq₂ x)).congr_deriv (by ring)
  have hp (x : ℝ) : HasDerivAt (fun y => p₁ y-p₂ y)
      (d x/(2*D x)*(p₁ x-p₂ x)-N*(a x)^2/D x*(q₁ x-q₂ x)) x :=
    ((hp₁ x).sub (hp₂ x)).congr_deriv (by ring)
  have hh := regularSystem_zero_unique D a (fun y => q₁ y-q₂ y) (fun y => p₁ y-p₂ y) d N s
    hN hD hd hq hp (sub_eq_zero.mpr hqs) (sub_eq_zero.mpr hps) t
  exact ⟨sub_eq_zero.mp hh.1, sub_eq_zero.mp hh.2⟩

end LemScalar

#print axioms LemScalar.regularEnergy_deriv
#print axioms LemScalar.regularEnergy_constant
#print axioms LemScalar.regularEnergy_uniform_bound
#print axioms LemScalar.regularEnergy_zero
#print axioms LemScalar.regularSystem_zero_unique
#print axioms LemScalar.regularSystem_unique

namespace LemScalar

/-! ## Package D: the invertible scalar/regular state transformation.
All identities below use a ≠ 0 only in the scalar coordinates. The regular
coordinates themselves have no pole. The matching class is defined by a global
solution of the regular system; identification with complex meromorphic germs
is a separate analytic assertion, not a consequence of differentiability. -/

noncomputable def scalarV (C lam E a : ℝ) : ℝ := 2*C/a^2-2*lam*a^2-E
noncomputable def scalarP (a v C lam D u w : ℝ) : ℝ :=
  (a*D*w+v*(C+lam*a^4)*u)/a^2
noncomputable def scalarW (a v C lam D q p : ℝ) : ℝ :=
  (a^3*p-v*(C+lam*a^4)*q)/(a^2*D)

/-- The two state maps are inverses at every regular point. -/
theorem scalar_frame_inverse (a v C lam D u w q p : ℝ)
    (ha : a ≠ 0) (hD : D ≠ 0) :
    (a*u)/a = u ∧ scalarW a v C lam D (a*u) (scalarP a v C lam D u w) = w ∧
    a*(q/a) = q ∧ scalarP a v C lam D (q/a) (scalarW a v C lam D q p) = p := by
  unfold scalarW scalarP
  constructor
  · field_simp [ha]
  constructor
  · field_simp [ha, hD]; ring
  constructor
  · field_simp [ha]
  · field_simp [ha, hD]; ring

/-- First scalar equation under the inverse state map. -/
theorem scalar_frame_q (a v C K lam E u w : ℝ) (ha : a ≠ 0)
    (hD : ampSq a v E ≠ 0) (hF : v^2 = C-K*a^2-lam*a^4) :
    v*u+a*w = ampJet a v E K lam/(2*ampSq a v E)*(a*u)
       +a^2/ampSq a v E*scalarP a v C lam (ampSq a v E) u w := by
  have hC : C = v^2+K*a^2+lam*a^4 := by linarith
  unfold scalarP
  field_simp [ha, hD]
  rw [hC]
  unfold ampSq ampJet
  ring

set_option maxHeartbeats 2000000 in
/-- Second scalar equation under the inverse state map, including all coefficient jets. -/
theorem scalar_frame_p (a v C K lam E u w : ℝ) (ha : a ≠ 0)
    (hD : ampSq a v E ≠ 0) (hF : v^2 = C-K*a^2-lam*a^4) :
    (((v*ampSq a v E+a*ampJet a v E K lam)*w+a*ampSq a v E*(scalarV C lam E a*u)
      +((-K*a-2*lam*a^3)*(C+lam*a^4)+v*(4*lam*a^3*v))*u
      +v*(C+lam*a^4)*w)*a^2
      -(a*ampSq a v E*w+v*(C+lam*a^4)*u)*(2*a*v))/(a^2)^2
      = ampJet a v E K lam/(2*ampSq a v E)*scalarP a v C lam (ampSq a v E) u w
        -phaseSq C K lam E*a^2/ampSq a v E*(a*u) := by
  have hC : C = v^2+K*a^2+lam*a^4 := by linarith
  unfold scalarP scalarV
  field_simp [ha, hD]
  rw [hC]
  unfold ampSq ampJet phaseSq
  ring

/-- Actual differential map: any scalar solution yields a regular-system solution
    at each point where the scalar equation is defined. -/
theorem scalar_to_regular (a v u w : ℝ → ℝ) (C K lam E t : ℝ)
    (ha0 : a t ≠ 0) (hD : ampSq (a t) (v t) E ≠ 0)
    (hF : (v t)^2 = C-K*(a t)^2-lam*(a t)^4)
    (ha : HasDerivAt a (v t) t)
    (hv : HasDerivAt v (-K*a t-2*lam*(a t)^3) t)
    (hu : HasDerivAt u (w t) t)
    (hw : HasDerivAt w (scalarV C lam E (a t)*u t) t) :
    HasDerivAt (fun s => a s*u s)
      (ampJet (a t) (v t) E K lam/(2*ampSq (a t) (v t) E)*(a t*u t)
       +(a t)^2/ampSq (a t) (v t) E*scalarP (a t) (v t) C lam (ampSq (a t) (v t) E) (u t) (w t)) t ∧
    HasDerivAt (fun s => scalarP (a s) (v s) C lam (ampSq (a s) (v s) E) (u s) (w s))
      (ampJet (a t) (v t) E K lam/(2*ampSq (a t) (v t) E)*scalarP (a t) (v t) C lam (ampSq (a t) (v t) E) (u t) (w t)
       -phaseSq C K lam E*(a t)^2/ampSq (a t) (v t) E*(a t*u t)) t := by
  have hd := ampSq_deriv a v E K lam t ha hv
  have hb : HasDerivAt (fun s => C+lam*(a s)^4) (4*lam*(a t)^3*v t) t :=
    ((hasDerivAt_const t C).add ((ha.pow 4).const_mul lam)).congr_deriv (by ring)
  have hnum := ((ha.mul hd).mul hw).add ((hv.mul hb).mul hu)
  constructor
  · exact (ha.mul hu).congr_deriv (scalar_frame_q (a t) (v t) C K lam E (u t) (w t) ha0 hD hF)
  · unfold scalarP
    apply (hnum.div (ha.pow 2) (pow_ne_zero 2 ha0)).congr_deriv
    have hh := scalar_frame_p (a t) (v t) C K lam E (u t) (w t) ha0 hD hF
    simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply] at *
    convert hh using 1; ring

/-- First scalar equation under the forward state map. -/
theorem regular_frame_u (a v C K lam E q p : ℝ) (ha : a ≠ 0)
    (hD : ampSq a v E ≠ 0) (hF : v^2 = C-K*a^2-lam*a^4) :
    ((ampJet a v E K lam/(2*ampSq a v E)*q+a^2/ampSq a v E*p)*a-q*v)/a^2
      = scalarW a v C lam (ampSq a v E) q p := by
  have hC : C = v^2+K*a^2+lam*a^4 := by linarith
  unfold scalarW
  field_simp [ha, hD]
  rw [hC]
  unfold ampSq ampJet
  ring

set_option maxHeartbeats 2000000 in
/-- Second scalar equation under the forward state map. -/
theorem regular_frame_w (a v C K lam E q p : ℝ) (ha : a ≠ 0)
    (hD : ampSq a v E ≠ 0) (hF : v^2 = C-K*a^2-lam*a^4) :
    let D := ampSq a v E
    let d := ampJet a v E K lam
    let N := phaseSq C K lam E
    let Q := d/(2*D)*q+a^2/D*p
    let P := d/(2*D)*p-N*a^2/D*q
    (((3*a^2*v)*p+a^3*P-(((-K*a-2*lam*a^3)*(C+lam*a^4)+v*(4*lam*a^3*v))*q+v*(C+lam*a^4)*Q))*(a^2*D)
       -(a^3*p-v*(C+lam*a^4)*q)*(2*a*v*D+a^2*d))/(a^2*D)^2
      = scalarV C lam E a*(q/a) := by
  dsimp only
  have hC : C = v^2+K*a^2+lam*a^4 := by linarith
  unfold scalarV
  field_simp [ha, hD]
  rw [hC]
  unfold ampSq ampJet phaseSq
  ring

/-- Actual differential map from the global regular state to the scalar ODE. -/
theorem regular_to_scalar (a v q p : ℝ → ℝ) (C K lam E t : ℝ)
    (ha0 : a t ≠ 0) (hD : ampSq (a t) (v t) E ≠ 0)
    (hF : (v t)^2 = C-K*(a t)^2-lam*(a t)^4)
    (ha : HasDerivAt a (v t) t)
    (hv : HasDerivAt v (-K*a t-2*lam*(a t)^3) t)
    (hq : HasDerivAt q (ampJet (a t) (v t) E K lam/(2*ampSq (a t) (v t) E)*q t
       +(a t)^2/ampSq (a t) (v t) E*p t) t)
    (hp : HasDerivAt p (ampJet (a t) (v t) E K lam/(2*ampSq (a t) (v t) E)*p t
       -phaseSq C K lam E*(a t)^2/ampSq (a t) (v t) E*q t) t) :
    HasDerivAt (fun s => q s/a s) (scalarW (a t) (v t) C lam (ampSq (a t) (v t) E) (q t) (p t)) t ∧
    HasDerivAt (fun s => scalarW (a s) (v s) C lam (ampSq (a s) (v s) E) (q s) (p s))
      (scalarV C lam E (a t)*(q t/a t)) t := by
  have hd := ampSq_deriv a v E K lam t ha hv
  have hb : HasDerivAt (fun s => C+lam*(a s)^4) (4*lam*(a t)^3*v t) t :=
    ((hasDerivAt_const t C).add ((ha.pow 4).const_mul lam)).congr_deriv (by ring)
  have hn := ((ha.pow 3).mul hp).sub ((hv.mul hb).mul hq)
  have ht := (ha.pow 2).mul hd
  constructor
  · exact (hq.div ha ha0).congr_deriv (regular_frame_u (a t) (v t) C K lam E (q t) (p t) ha0 hD hF)
  · unfold scalarW
    apply (hn.div ht (mul_ne_zero (pow_ne_zero 2 ha0) hD)).congr_deriv
    have hh := regular_frame_w (a t) (v t) C K lam E (q t) (p t) ha0 hD hF
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply] at *
    convert hh using 1; ring

/-- No division at a crossing: a zero is simple and D is exactly C. -/
theorem crossing_frame_data (a v C K lam E : ℝ) (hC : 0 < C)
    (hF : v^2 = C-K*a^2-lam*a^4) (ha : a = 0) :
    v ≠ 0 ∧ ampSq a v E = C ∧ ampJet a v E K lam = 0 := by
  subst a
  have hv : v^2 = C := by simpa using hF
  have hv0 : v ≠ 0 := by
    intro h
    rw [h] at hv
    norm_num at hv
    linarith
  exact ⟨hv0, by simpa [ampSq] using hv, by simp [ampJet]⟩

/-- The scalar state map is antisymmetric under a half-cycle background flip. -/
theorem scalar_frame_flip (a v C lam D q p : ℝ) :
    q/(-a) = -(q/a) ∧ scalarW (-a) (-v) C lam D q p = -scalarW a v C lam D q p := by
  constructor
  · exact div_neg q
  · unfold scalarW
    simp only [neg_sq]
    rw [show (-a)^3 = -(a^3) by ring]
    ring

/-- Symplectic determinant of the scalar frame (q,p) -> (u,u'). -/
theorem scalar_frame_det (a D : ℝ) (ha : a ≠ 0) (hD : D ≠ 0) :
    (1/a)*(a^3/(a^2*D)) = 1/D := by
  rw [show a^3 = a*a^2 by ring]
  field_simp [ha, hD]

end LemScalar

#print axioms LemScalar.scalar_frame_inverse
#print axioms LemScalar.scalar_frame_q
#print axioms LemScalar.scalar_frame_p
#print axioms LemScalar.scalar_to_regular
#print axioms LemScalar.regular_frame_u
#print axioms LemScalar.regular_frame_w
#print axioms LemScalar.regular_to_scalar
#print axioms LemScalar.crossing_frame_data
#print axioms LemScalar.scalar_frame_flip
#print axioms LemScalar.scalar_frame_det

namespace LemScalar

/-! ## Package E: explicit globally defined flow and exact monodromy.
The regular state uses a positive scale D and positive constant ν, with N=ν².
The angle is the actual integral, not an assumed Floquet multiplier. -/

open MeasureTheory
open scoped Matrix

noncomputable def cycleAngle (D a : ℝ → ℝ) (nu s t : ℝ) : ℝ :=
  ∫ x in s..t, nu*(a x)^2/D x

/-- The phase is constructed by integrating a continuous coefficient. -/
theorem cycleAngle_deriv (D a : ℝ → ℝ) (nu s t : ℝ)
    (hD : ∀ x, 0 < D x) (hcD : Continuous D) (hca : Continuous a) :
    HasDerivAt (cycleAngle D a nu s) (nu*(a t)^2/D t) t := by
  have hc : Continuous (fun x => nu*(a x)^2/D x) :=
    (continuous_const.mul (hca.pow 2)).div hcD (fun x => ne_of_gt (hD x))
  exact (intervalIntegral.integral_hasStrictDerivAt_right
    (hc.intervalIntegrable s t) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).hasDerivAt

/-- Construct a global trajectory from the amplitude and angle, for arbitrary coefficients. -/
theorem regular_trig_solution (D a d theta : ℝ → ℝ) (nu A B : ℝ)
    (hD : ∀ t, 0 < D t) (hd : ∀ t, HasDerivAt D (d t) t)
    (htheta : ∀ t, HasDerivAt theta (nu*(a t)^2/D t) t) (t : ℝ) :
    let q := fun x => Real.sqrt (D x)*(A*Real.cos (theta x)+B*Real.sin (theta x))
    let p := fun x => nu*Real.sqrt (D x)*(B*Real.cos (theta x)-A*Real.sin (theta x))
    HasDerivAt q (d t/(2*D t)*q t+(a t)^2/D t*p t) t ∧
    HasDerivAt p (d t/(2*D t)*p t-nu^2*(a t)^2/D t*q t) t := by
  dsimp only
  have hr := (hd t).sqrt (ne_of_gt (hD t))
  have hcos := (Real.hasDerivAt_cos (theta t)).comp t (htheta t)
  have hsin := (Real.hasDerivAt_sin (theta t)).comp t (htheta t)
  have hs : (Real.sqrt (D t))^2 = D t := Real.sq_sqrt (hD t).le
  have hs0 : Real.sqrt (D t) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (hD t))
  constructor
  · apply (hr.mul ((hcos.const_mul A).add (hsin.const_mul B))).congr_deriv
    simp only [Pi.add_apply, Function.comp_apply]
    generalize hR : Real.sqrt (D t) = R at hs hs0 ⊢
    rw [← hs]
    field_simp [hs0]
    ring
  · apply ((hr.const_mul nu).mul ((hcos.const_mul B).sub (hsin.const_mul A))).congr_deriv
    simp only [Pi.sub_apply, Function.comp_apply]
    generalize hR : Real.sqrt (D t) = R at hs hs0 ⊢
    rw [← hs]
    field_simp [hs0]
    ring

/-- Global existence with arbitrary regular initial data, not only uniqueness. -/
theorem regularFlow_exists (D a d : ℝ → ℝ) (nu s q0 p0 : ℝ)
    (hnu : 0 < nu) (hD : ∀ t, 0 < D t) (hd : ∀ t, HasDerivAt D (d t) t)
    (hca : Continuous a) :
    ∃ q p : ℝ → ℝ, q s = q0 ∧ p s = p0 ∧
      (∀ t, HasDerivAt q (d t/(2*D t)*q t+(a t)^2/D t*p t) t) ∧
      (∀ t, HasDerivAt p (d t/(2*D t)*p t-nu^2*(a t)^2/D t*q t) t) := by
  have hcD : Continuous D := continuous_iff_continuousAt.2 (fun t => (hd t).continuousAt)
  let theta := cycleAngle D a nu s
  let A := q0/Real.sqrt (D s)
  let B := p0/(nu*Real.sqrt (D s))
  let q := fun t => Real.sqrt (D t)*(A*Real.cos (theta t)+B*Real.sin (theta t))
  let p := fun t => nu*Real.sqrt (D t)*(B*Real.cos (theta t)-A*Real.sin (theta t))
  have hs0 : Real.sqrt (D s) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (hD s))
  have ht0 : theta s = 0 := by simp [theta, cycleAngle]
  have ht (t : ℝ) := cycleAngle_deriv D a nu s t hD hcD hca
  refine ⟨q,p,?_,?_,?_,?_⟩
  · dsimp only [q]
    rw [ht0, Real.cos_zero, Real.sin_zero]
    dsimp only [A, B]
    field_simp [hs0, ne_of_gt hnu]
    ring
  · dsimp only [p]
    rw [ht0, Real.cos_zero, Real.sin_zero]
    dsimp only [A, B]
    field_simp [hs0, ne_of_gt hnu]
    ring
  · intro t
    exact (regular_trig_solution D a d theta nu A B hD hd ht t).1
  · intro t
    exact (regular_trig_solution D a d theta nu A B hD hd ht t).2

/-- Every global regular solution is the explicit flow. This uses the uniqueness
    theorem of Package C and has no Floquet or spectral hypothesis. -/
theorem regularFlow_formula (D a d q p : ℝ → ℝ) (nu s t : ℝ)
    (hnu : 0 < nu) (hD : ∀ x, 0 < D x) (hd : ∀ x, HasDerivAt D (d x) x)
    (hca : Continuous a)
    (hq : ∀ x, HasDerivAt q (d x/(2*D x)*q x+(a x)^2/D x*p x) x)
    (hp : ∀ x, HasDerivAt p (d x/(2*D x)*p x-nu^2*(a x)^2/D x*q x) x) :
    q t = Real.sqrt (D t)*(q s/Real.sqrt (D s)*Real.cos (cycleAngle D a nu s t)
      +p s/(nu*Real.sqrt (D s))*Real.sin (cycleAngle D a nu s t)) ∧
    p t = nu*Real.sqrt (D t)*(p s/(nu*Real.sqrt (D s))*Real.cos (cycleAngle D a nu s t)
      -q s/Real.sqrt (D s)*Real.sin (cycleAngle D a nu s t)) := by
  have hcD : Continuous D := continuous_iff_continuousAt.2 (fun x => (hd x).continuousAt)
  let theta := cycleAngle D a nu s
  let A := q s/Real.sqrt (D s)
  let B := p s/(nu*Real.sqrt (D s))
  let Q := fun x => Real.sqrt (D x)*(A*Real.cos (theta x)+B*Real.sin (theta x))
  let P := fun x => nu*Real.sqrt (D x)*(B*Real.cos (theta x)-A*Real.sin (theta x))
  have hs0 : Real.sqrt (D s) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (hD s))
  have ht0 : theta s = 0 := by simp [theta, cycleAngle]
  have ht (x : ℝ) := cycleAngle_deriv D a nu s x hD hcD hca
  have hQ : Q s = q s := by
    dsimp only [Q]
    rw [ht0, Real.cos_zero, Real.sin_zero]
    dsimp only [A, B]
    field_simp [hs0, ne_of_gt hnu]
    ring
  have hP : P s = p s := by
    dsimp only [P]
    rw [ht0, Real.cos_zero, Real.sin_zero]
    dsimp only [A, B]
    field_simp [hs0, ne_of_gt hnu]
    ring
  exact regularSystem_unique D a q p Q P d (nu^2) s (sq_pos_of_ne_zero (ne_of_gt hnu)) hD hd hq hp
    (fun x => (regular_trig_solution D a d theta nu A B hD hd ht x).1)
    (fun x => (regular_trig_solution D a d theta nu A B hD hd ht x).2) hQ.symm hP.symm t

/-- D is half-cycle periodic when both background coordinates reverse. -/
theorem ampSq_flip (a v E : ℝ) : ampSq (-a) (-v) E = ampSq a v E := by
  unfold ampSq
  ring

/-- A periodic coefficient has a phase advance independent of the starting phase. -/
theorem cycleAngle_periodic (D a : ℝ → ℝ) (nu L s : ℝ)
    (hD : ∀ t, 0 < D t) (hcD : Continuous D) (hca : Continuous a)
    (hDp : ∀ t, D (t+L) = D t) (hap : ∀ t, a (t+L) = -a t) :
    cycleAngle D a nu s (s+L) = cycleAngle D a nu 0 L := by
  let f := cycleAngle D a nu 0
  have hf (t : ℝ) := cycleAngle_deriv D a nu 0 t hD hcD hca
  have hg (t : ℝ) : HasDerivAt (fun x => f (x+L)-f x) 0 t := by
    have hh := ((hf (t+L)).comp t ((hasDerivAt_id t).add_const L)).sub (hf t)
    apply hh.congr_deriv
    simp only [mul_one, hDp, hap, neg_sq, sub_self]
  have hconst := is_const_of_deriv_eq_zero (fun x => (hg x).differentiableAt) (fun x => (hg x).deriv) s 0
  have hsub : cycleAngle D a nu s (s+L) = f (s+L)-f s := by
    dsimp only [f, cycleAngle]
    have hc : Continuous (fun x => nu*(a x)^2/D x) :=
      (continuous_const.mul (hca.pow 2)).div hcD (fun x => ne_of_gt (hD x))
    have hh := intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (μ := volume) 0 s) (hc.intervalIntegrable (μ := volume) s (s+L))
    linarith
  rw [hsub, hconst]
  simp [f, cycleAngle]

/-- The regular state is rotated by the exact angle after a period. -/
theorem regularFlow_period (D a d q p : ℝ → ℝ) (nu L s : ℝ)
    (hnu : 0 < nu) (hD : ∀ t, 0 < D t) (hd : ∀ t, HasDerivAt D (d t) t)
    (hca : Continuous a) (hDp : ∀ t, D (t+L) = D t) (hap : ∀ t, a (t+L) = -a t)
    (hq : ∀ t, HasDerivAt q (d t/(2*D t)*q t+(a t)^2/D t*p t) t)
    (hp : ∀ t, HasDerivAt p (d t/(2*D t)*p t-nu^2*(a t)^2/D t*q t) t) :
    let T := cycleAngle D a nu 0 L
    q (s+L) = q s*Real.cos T+p s/nu*Real.sin T ∧
    p (s+L) = p s*Real.cos T-nu*q s*Real.sin T := by
  dsimp only
  have hcD : Continuous D := continuous_iff_continuousAt.2 (fun t => (hd t).continuousAt)
  have hf := regularFlow_formula D a d q p nu s (s+L) hnu hD hd hca hq hp
  rw [hDp s, cycleAngle_periodic D a nu L s hD hcD hca hDp hap] at hf
  have hs0 : Real.sqrt (D s) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (hD s))
  constructor
  · rw [hf.1]
    field_simp [hs0, ne_of_gt hnu]
  · rw [hf.2]
    field_simp [hs0, ne_of_gt hnu]

/-- The physical state, expressed in its fixed scalar frame, has the negative
    rotation as monodromy. These are actual component equalities. -/
theorem scalar_monodromy_action (a v C lam D nu T q p qnext pnext : ℝ)
    (hq : qnext = q*Real.cos T+p/nu*Real.sin T)
    (hp : pnext = p*Real.cos T-nu*q*Real.sin T) :
    qnext/(-a) = (-q*Real.cos T-p/nu*Real.sin T)/a ∧
    scalarW (-a) (-v) C lam D qnext pnext =
      scalarW a v C lam D (-q*Real.cos T-p/nu*Real.sin T) (-p*Real.cos T+nu*q*Real.sin T) := by
  rw [hq, hp]
  constructor
  · rw [div_neg, ← neg_div]
    congr 1
    ring
  · rw [(scalar_frame_flip a v C lam D _ _).2]
    unfold scalarW
    ring

/-- Negative rotation in the normalized (q,p/ν) frame. -/
noncomputable def scalarMonodromy (T : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-Real.cos T, -Real.sin T; Real.sin T, -Real.cos T]

/-- Trace and determinant of the actual normalized rotation matrix. -/
theorem scalarMonodromy_trace_det (T : ℝ) :
    Matrix.trace (scalarMonodromy T) = -2*Real.cos T ∧
    (scalarMonodromy T).det = 1 := by
  constructor
  · simp only [Matrix.trace, Fin.sum_univ_two]
    change -Real.cos T + -Real.cos T = -2*Real.cos T
    ring
  · rw [Matrix.det_fin_two]
    simp [scalarMonodromy]
    nlinarith [Real.sin_sq_add_cos_sq T]

/-- Trace bound, including the resonant values ±2. -/
theorem scalarMonodromy_trace_bound (T : ℝ) : |Matrix.trace (scalarMonodromy T)| ≤ 2 := by
  rw [(scalarMonodromy_trace_det T).1, abs_le]
  constructor <;> linarith [Real.neg_one_le_cos T, Real.cos_le_one T]

/-- At a repeated multiplier the matrix is scalar, so no Jordan block appears. -/
theorem scalarMonodromy_resonant (T : ℝ) (h : Real.cos T = 1 ∨ Real.cos T = -1) :
    scalarMonodromy T = (-Real.cos T) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hs : Real.sin T = 0 := by
    rcases h with h | h <;> nlinarith [Real.sin_sq_add_cos_sq T]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scalarMonodromy, hs]

/-- An additional invariant: normalized monodromy is exactly orthogonal. -/
theorem scalarMonodromy_orthogonal (T : ℝ) :
    (scalarMonodromy T).transpose * scalarMonodromy T = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scalarMonodromy, Matrix.mul_apply, Fin.sum_univ_two] <;>
    nlinarith [Real.sin_sq_add_cos_sq T]

end LemScalar

#print axioms LemScalar.cycleAngle_deriv
#print axioms LemScalar.regular_trig_solution
#print axioms LemScalar.regularFlow_exists
#print axioms LemScalar.regularFlow_formula
#print axioms LemScalar.ampSq_flip
#print axioms LemScalar.cycleAngle_periodic
#print axioms LemScalar.regularFlow_period
#print axioms LemScalar.scalar_monodromy_action
#print axioms LemScalar.scalarMonodromy_trace_det
#print axioms LemScalar.scalarMonodromy_trace_bound
#print axioms LemScalar.scalarMonodromy_resonant
#print axioms LemScalar.scalarMonodromy_orthogonal

namespace LemScalar

/-! ## D/E integration and additional structural results. -/

/-- An explicit uniform amplitude bound; no periodicity or compactness argument is needed. -/
theorem ampSq_explicit_bound (a v C K lam E : ℝ) (hl : 0 < lam)
    (hF : v^2 = C-K*a^2-lam*a^4) :
    ampSq a v E ≤ C+(E-K)^2/(4*lam) := by
  have h : 4*lam*(ampSq a v E-C) ≤ (E-K)^2 := by
    unfold ampSq
    nlinarith [sq_nonneg (2*lam*a^2-(E-K)), congrArg (fun x : ℝ => 4*lam*x) hF]
  have hh : ampSq a v E-C ≤ (E-K)^2/(4*lam) :=
    (le_div_iff₀ (by positivity : 0 < 4*lam)).2 (by linarith)
  linarith

/-- A conserved positive energy gives a global explicit bound even without periodicity. -/
theorem background_global_bound (a v q p : ℝ → ℝ) (C K lam E s t : ℝ)
    (hC : 0 < C) (hl : 0 < lam) (hE : 0 < E)
    (hF : ∀ x, (v x)^2 = C-K*(a x)^2-lam*(a x)^4)
    (ha : ∀ x, HasDerivAt a (v x) x)
    (hv : ∀ x, HasDerivAt v (-K*a x-2*lam*(a x)^3) x)
    (hq : ∀ x, HasDerivAt q (ampJet (a x) (v x) E K lam/(2*ampSq (a x) (v x) E)*q x
       +(a x)^2/ampSq (a x) (v x) E*p x) x)
    (hp : ∀ x, HasDerivAt p (ampJet (a x) (v x) E K lam/(2*ampSq (a x) (v x) E)*p x
       -phaseSq C K lam E*(a x)^2/ampSq (a x) (v x) E*q x) x) :
    let N := phaseSq C K lam E
    let B := C+(E-K)^2/(4*lam)
    let J := regularEnergy N (ampSq (a s) (v s) E) (q s) (p s)
    (q t)^2 ≤ J*B/N ∧ (p t)^2 ≤ J*B := by
  dsimp only
  let D := fun x => ampSq (a x) (v x) E
  let d := fun x => ampJet (a x) (v x) E K lam
  let N := phaseSq C K lam E
  have hD (x : ℝ) : 0 < D x := ampSq_pos (a x) (v x) C K lam E hC hE (hF x)
  have hd (x : ℝ) : HasDerivAt D (d x) x := ampSq_deriv a v E K lam x (ha x) (hv x)
  have hJ := regularEnergy_constant D a q p d N hD hd hq hp t s
  exact regularEnergy_uniform_bound N (D t) (q t) (p t) _ _ (phaseSq_pos C K lam E hC hl hE)
    (hD t) (ampSq_explicit_bound (a t) (v t) C K lam E hl (hF t)) hJ

/-- The velocity flip follows by differentiating the scale-factor flip. -/
theorem background_velocity_flip (a v : ℝ → ℝ) (L t : ℝ)
    (ha : ∀ x, HasDerivAt a (v x) x) (hap : ∀ x, a (x+L) = -a x) :
    v (t+L) = -v t := by
  have hh := (ha (t+L)).comp t ((hasDerivAt_id t).add_const L)
  have h1 : HasDerivAt (fun x => a (x+L)) (v (t+L)) t := by simpa using hh
  have hf : (fun x => a (x+L)) = (fun x => -a x) := funext hap
  rw [hf] at h1
  exact h1.unique ((ha t).neg)

/-- Fundamental real scalar matching theorem. Arbitrary regular scalar Cauchy data
    give a global regular state whose scalar representative solves the original ODE
    at every nonzero scale factor. The matching class is the global regular lift. -/
theorem scalar_global_lift_exists (a v : ℝ → ℝ) (C K lam E s u0 w0 : ℝ)
    (hC : 0 < C) (hl : 0 < lam) (hE : 0 < E) (has : a s ≠ 0)
    (hF : ∀ x, (v x)^2 = C-K*(a x)^2-lam*(a x)^4)
    (ha : ∀ x, HasDerivAt a (v x) x)
    (hv : ∀ x, HasDerivAt v (-K*a x-2*lam*(a x)^3) x) :
    let D := fun x => ampSq (a x) (v x) E
    let d := fun x => ampJet (a x) (v x) E K lam
    let N := phaseSq C K lam E
    ∃ q p : ℝ → ℝ,
      q s/a s = u0 ∧ scalarW (a s) (v s) C lam (D s) (q s) (p s) = w0 ∧
      (∀ x, HasDerivAt q (d x/(2*D x)*q x+(a x)^2/D x*p x) x) ∧
      (∀ x, HasDerivAt p (d x/(2*D x)*p x-N*(a x)^2/D x*q x) x) ∧
      (∀ x, a x ≠ 0 →
        HasDerivAt (fun y => q y/a y) (scalarW (a x) (v x) C lam (D x) (q x) (p x)) x ∧
        HasDerivAt (fun y => scalarW (a y) (v y) C lam (D y) (q y) (p y))
          (scalarV C lam E (a x)*(q x/a x)) x) := by
  dsimp only
  let D := fun x => ampSq (a x) (v x) E
  let d := fun x => ampJet (a x) (v x) E K lam
  let N := phaseSq C K lam E
  let nu := Real.sqrt N
  have hN : 0 < N := phaseSq_pos C K lam E hC hl hE
  have hnu : 0 < nu := Real.sqrt_pos.2 hN
  have hnu2 : nu^2 = N := Real.sq_sqrt hN.le
  have hD (x : ℝ) : 0 < D x := ampSq_pos (a x) (v x) C K lam E hC hE (hF x)
  have hd (x : ℝ) : HasDerivAt D (d x) x := ampSq_deriv a v E K lam x (ha x) (hv x)
  have hca : Continuous a := continuous_iff_continuousAt.2 (fun x => (ha x).continuousAt)
  obtain ⟨q,p,hqs,hps,hq,hp⟩ := regularFlow_exists D a d nu s (a s*u0)
    (scalarP (a s) (v s) C lam (D s) u0 w0) hnu hD hd hca
  rw [hnu2] at hp
  have hi := scalar_frame_inverse (a s) (v s) C lam (D s) u0 w0 (q s) (p s) has (ne_of_gt (hD s))
  refine ⟨q,p,?_,?_,hq,hp,?_⟩
  · rw [hqs]
    exact hi.1
  · rw [hqs,hps]
    exact hi.2.1
  · intro x hx
    exact regular_to_scalar a v q p C K lam E x hx (ne_of_gt (hD x)) (hF x) (ha x) (hv x) (hq x) (hp x)

/-- Injectivity of scalar Cauchy coordinates at a regular point; combined with
    regularSystem_unique this gives uniqueness of the global lift. -/
theorem scalar_frame_injective (a v C lam D q1 p1 q2 p2 : ℝ)
    (ha : a ≠ 0) (hD : D ≠ 0)
    (hu : q1/a = q2/a)
    (hw : scalarW a v C lam D q1 p1 = scalarW a v C lam D q2 p2) : q1=q2 ∧ p1=p2 := by
  have h1 := scalar_frame_inverse a v C lam D 0 0 q1 p1 ha hD
  have h2 := scalar_frame_inverse a v C lam D 0 0 q2 p2 ha hD
  constructor
  · calc
      q1 = a*(q1/a) := h1.2.2.1.symm
      _ = a*(q2/a) := by rw [hu]
      _ = q2 := h2.2.2.1
  · calc
      p1 = scalarP a v C lam D (q1/a) (scalarW a v C lam D q1 p1) := h1.2.2.2.symm
      _ = scalarP a v C lam D (q2/a) (scalarW a v C lam D q2 p2) := by rw [hu,hw]
      _ = p2 := h2.2.2.2

/-- Scalar-frame conjugacy preserves the trace of the actual normalized monodromy. -/
theorem scalarMonodromy_conjugate_trace (T : ℝ) (F G : Matrix (Fin 2) (Fin 2) ℝ)
    (h : G*F = 1) : Matrix.trace (F*scalarMonodromy T*G) = -2*Real.cos T := by
  calc
    Matrix.trace (F*scalarMonodromy T*G) = Matrix.trace (G*(F*scalarMonodromy T)) :=
      Matrix.trace_mul_comm _ _
    _ = Matrix.trace (scalarMonodromy T) := by rw [← mul_assoc,h,one_mul]
    _ = -2*Real.cos T := (scalarMonodromy_trace_det T).1

end LemScalar

#print axioms LemScalar.ampSq_explicit_bound
#print axioms LemScalar.background_global_bound
#print axioms LemScalar.background_velocity_flip
#print axioms LemScalar.scalar_global_lift_exists
#print axioms LemScalar.scalar_frame_injective
#print axioms LemScalar.scalarMonodromy_conjugate_trace

namespace LemScalar

/-- Explicit scalar Cauchy frame in the normalized coordinates (q,p/ν). -/
noncomputable def scalarFrame (a v C lam D nu : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1/a, 0; -v*(C+lam*a^4)/(a^2*D), a*nu/D]

/-- Explicit inverse, with no choice of an eigenvector or branch at resonances. -/
noncomputable def scalarFrameInv (a v C lam D nu : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a, 0; v*(C+lam*a^4)/(a^2*nu), D/(a*nu)]

/-- Both compositions are the identity in the nonsingular scalar frame. -/
theorem scalarFrame_inverse (a v C lam D nu : ℝ) (ha : a ≠ 0) (hD : D ≠ 0) (hn : nu ≠ 0) :
    scalarFrameInv a v C lam D nu * scalarFrame a v C lam D nu = 1 ∧
    scalarFrame a v C lam D nu * scalarFrameInv a v C lam D nu = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [scalarFrame, scalarFrameInv, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [ha,hD,hn] <;> ring

/-- Monodromy expressed in the original scalar Cauchy frame. -/
noncomputable def scalarCauchyMonodromy (a v C lam D nu T : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  scalarFrame a v C lam D nu * scalarMonodromy T * scalarFrameInv a v C lam D nu

/-- The trace is intrinsic, not merely the trace in a specially selected basis. -/
theorem scalarCauchyMonodromy_trace (a v C lam D nu T : ℝ)
    (ha : a ≠ 0) (hD : D ≠ 0) (hn : nu ≠ 0) :
    Matrix.trace (scalarCauchyMonodromy a v C lam D nu T) = -2*Real.cos T := by
  exact scalarMonodromy_conjugate_trace T _ _ (scalarFrame_inverse a v C lam D nu ha hD hn).1

/-- Connect the exact angle and the physical state update to the Friedmann data. -/
theorem background_scalar_period (a v q p : ℝ → ℝ) (C K lam E L s : ℝ)
    (hC : 0 < C) (hl : 0 < lam) (hE : 0 < E)
    (hF : ∀ x, (v x)^2 = C-K*(a x)^2-lam*(a x)^4)
    (ha : ∀ x, HasDerivAt a (v x) x)
    (hv : ∀ x, HasDerivAt v (-K*a x-2*lam*(a x)^3) x)
    (hap : ∀ x, a (x+L) = -a x)
    (hq : ∀ x, HasDerivAt q (ampJet (a x) (v x) E K lam/(2*ampSq (a x) (v x) E)*q x
       +(a x)^2/ampSq (a x) (v x) E*p x) x)
    (hp : ∀ x, HasDerivAt p (ampJet (a x) (v x) E K lam/(2*ampSq (a x) (v x) E)*p x
       -phaseSq C K lam E*(a x)^2/ampSq (a x) (v x) E*q x) x) :
    let D := fun x => ampSq (a x) (v x) E
    let nu := Real.sqrt (phaseSq C K lam E)
    let T := cycleAngle D a nu 0 L
    q (s+L)/a (s+L) = (-q s*Real.cos T-p s/nu*Real.sin T)/a s ∧
    scalarW (a (s+L)) (v (s+L)) C lam (D (s+L)) (q (s+L)) (p (s+L)) =
      scalarW (a s) (v s) C lam (D s) (-q s*Real.cos T-p s/nu*Real.sin T)
        (-p s*Real.cos T+nu*q s*Real.sin T) := by
  dsimp only
  let D := fun x => ampSq (a x) (v x) E
  let d := fun x => ampJet (a x) (v x) E K lam
  let nu := Real.sqrt (phaseSq C K lam E)
  have hN := phaseSq_pos C K lam E hC hl hE
  have hnu : 0 < nu := Real.sqrt_pos.2 hN
  have hnu2 : nu^2 = phaseSq C K lam E := Real.sq_sqrt hN.le
  have hD (x : ℝ) : 0 < D x := ampSq_pos (a x) (v x) C K lam E hC hE (hF x)
  have hd (x : ℝ) : HasDerivAt D (d x) x := ampSq_deriv a v E K lam x (ha x) (hv x)
  have hca : Continuous a := continuous_iff_continuousAt.2 (fun x => (ha x).continuousAt)
  have hvp (x : ℝ) := background_velocity_flip a v L x ha hap
  have hDp (x : ℝ) : D (x+L) = D x := by
    dsimp only [D]
    rw [hap x,hvp x]
    exact ampSq_flip (a x) (v x) E
  have hp' (x : ℝ) : HasDerivAt p (d x/(2*D x)*p x-nu^2*(a x)^2/D x*q x) x := by
    rw [hnu2]
    exact hp x
  have hh := regularFlow_period D a d q p nu L s hnu hD hd hca hDp hap hq hp'
  change q (s+L)/a (s+L) = _ ∧ scalarW (a (s+L)) (v (s+L)) C lam (D (s+L)) _ _ = _
  rw [hap s,hvp s,hDp s]
  exact scalar_monodromy_action (a s) (v s) C lam (D s) nu (cycleAngle D a nu 0 L)
    (q s) (p s) (q (s+L)) (p (s+L)) hh.1 hh.2

/-- Any two global lifts agreeing in scalar Cauchy data at a regular slice agree everywhere. -/
theorem scalar_global_lift_unique (D a d q1 p1 q2 p2 : ℝ → ℝ) (N v C lam s t : ℝ)
    (hN : 0 < N) (hD : ∀ x, 0 < D x) (hd : ∀ x, HasDerivAt D (d x) x)
    (has : a s ≠ 0)
    (hq1 : ∀ x, HasDerivAt q1 (d x/(2*D x)*q1 x+(a x)^2/D x*p1 x) x)
    (hp1 : ∀ x, HasDerivAt p1 (d x/(2*D x)*p1 x-N*(a x)^2/D x*q1 x) x)
    (hq2 : ∀ x, HasDerivAt q2 (d x/(2*D x)*q2 x+(a x)^2/D x*p2 x) x)
    (hp2 : ∀ x, HasDerivAt p2 (d x/(2*D x)*p2 x-N*(a x)^2/D x*q2 x) x)
    (hu : q1 s/a s = q2 s/a s)
    (hw : scalarW (a s) v C lam (D s) (q1 s) (p1 s) = scalarW (a s) v C lam (D s) (q2 s) (p2 s)) :
    q1 t = q2 t ∧ p1 t = p2 t := by
  have hi := scalar_frame_injective (a s) v C lam (D s) (q1 s) (p1 s) (q2 s) (p2 s)
    has (ne_of_gt (hD s)) hu hw
  exact regularSystem_unique D a q1 p1 q2 p2 d N s hN hD hd hq1 hp1 hq2 hp2 hi.1 hi.2 t

end LemScalar

#print axioms LemScalar.scalarFrame_inverse
#print axioms LemScalar.scalarCauchyMonodromy_trace
#print axioms LemScalar.background_scalar_period
#print axioms LemScalar.scalar_global_lift_unique

namespace LemScalar
open scoped Matrix

/-- The normalized monodromy matrix acts on the two coordinates by the negative rotation. -/
theorem scalarMonodromy_action_vec (T q p : ℝ) :
    scalarMonodromy T *ᵥ ![q,p] =
      ![-q*Real.cos T-p*Real.sin T, -p*Real.cos T+q*Real.sin T] := by
  funext i
  fin_cases i <;> simp [scalarMonodromy, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- The regular scalar state has zero first derivative at the crossing, not a pole. -/
theorem crossing_state_deriv (a v q p : ℝ → ℝ) (C K lam E t : ℝ)
    (hC : 0 < C) (ha0 : a t = 0)
    (hF : (v t)^2 = C-K*(a t)^2-lam*(a t)^4)
    (hq : HasDerivAt q (ampJet (a t) (v t) E K lam/(2*ampSq (a t) (v t) E)*q t
       +(a t)^2/ampSq (a t) (v t) E*p t) t)
    (hp : HasDerivAt p (ampJet (a t) (v t) E K lam/(2*ampSq (a t) (v t) E)*p t
       -phaseSq C K lam E*(a t)^2/ampSq (a t) (v t) E*q t) t) :
    HasDerivAt q 0 t ∧ HasDerivAt p 0 t := by
  have h := crossing_frame_data (a t) (v t) C K lam E hC hF ha0
  rw [h.2.2,ha0] at hq hp
  simpa using And.intro hq hp

end LemScalar

#print axioms LemScalar.scalarMonodromy_action_vec
#print axioms LemScalar.crossing_state_deriv

/-! ## F: a polynomial crossing frame valid at every real spectral parameter.
This frame avoids division by the positive-energy amplitude, which can vanish
at turning points when E <= 0. The only background constant denominator is C.
-/
namespace LemScalar

noncomputable def allEnergyF (a v C K E : ℝ) : ℝ := (E-K)*(a*v)/C
noncomputable def allEnergyB (a v C K lam E : ℝ) : ℝ :=
  2*lam-(E-K)*lam*a^2/C+(E-K)^2*v^2/C^2
noncomputable def allEnergyFJet (a v C K lam E : ℝ) : ℝ :=
  (E-K)*(v^2+a*(-K*a-2*lam*a^3))/C

/-- The new frame coefficient has the indicated actual derivative. -/
theorem allEnergyF_deriv (a v : ℝ → ℝ) (C K lam E t : ℝ)
    (ha : HasDerivAt a (v t) t)
    (hv : HasDerivAt v (-K*a t-2*lam*(a t)^3) t) :
    HasDerivAt (fun x => allEnergyF (a x) (v x) C K E)
      (allEnergyFJet (a t) (v t) C K lam E) t := by
  unfold allEnergyF allEnergyFJet
  exact (((ha.mul hv).const_mul (E-K)).div_const C).congr_deriv (by ring)

/-- Cancellation of the apparent pole, valid also at a=0 and E<=0. -/
theorem allEnergy_cancellation (a v C K lam E : ℝ) (hC : C ≠ 0)
    (hF : v^2 = C-K*a^2-lam*a^4) :
    allEnergyFJet a v C K lam E + (allEnergyF a v C K E)^2
      -2*(E-K)*v^2/C + E-K+2*lam*a^2
      = a^2*allEnergyB a v C K lam E := by
  have hCeq : C=v^2+K*a^2+lam*a^4 := by linarith
  unfold allEnergyFJet allEnergyF allEnergyB
  field_simp [hC]
  rw [hCeq]
  ring

/-- Pointwise second-order identity for q'=f q+a^2 r, r'=-B q-f r.
    No spectral sign restriction enters this identity. -/
theorem allEnergy_q_equation (a v C K lam E q r : ℝ) (hC : C ≠ 0)
    (ha : a ≠ 0) (hF : v^2 = C-K*a^2-lam*a^4) :
    let f := allEnergyF a v C K E
    let b := allEnergyB a v C K lam E
    let Q := f*q+a^2*r
    let R := -b*q-f*r
    allEnergyFJet a v C K lam E*q+f*Q+2*a*v*r+a^2*R
      -2*v/a*Q+(E-K+2*lam*a^2)*q = 0 := by
  dsimp only
  have hCeq : C=v^2+K*a^2+lam*a^4 := by linarith
  unfold allEnergyFJet allEnergyF allEnergyB
  field_simp [hC, ha]
  rw [hCeq]
  ring

/-- The all-energy state frame has determinant one and a pointwise inverse. -/
theorem allEnergy_frame_inverse (a v f u w q r : ℝ) (ha : a ≠ 0) :
    (a*u)/a = u ∧
    a*((a*w+(v-a*f)*u)/a^2)+(a*f-v)*(a*u)/a^2 = w ∧
    a*(q/a) = q ∧
    (a*(a*r+(a*f-v)*q/a^2)+(v-a*f)*(q/a))/a^2 = r := by
  constructor
  · field_simp [ha]
  constructor
  · field_simp [ha]; ring
  constructor
  · field_simp [ha]
  · field_simp [ha]; ring

/-- Actual derivative of the determinant of two all-energy trajectories. -/
theorem allEnergy_wronskian_deriv (a f b q1 r1 q2 r2 : ℝ → ℝ) (t : ℝ)
    (hq1 : HasDerivAt q1 (f t*q1 t+(a t)^2*r1 t) t)
    (hr1 : HasDerivAt r1 (-b t*q1 t-f t*r1 t) t)
    (hq2 : HasDerivAt q2 (f t*q2 t+(a t)^2*r2 t) t)
    (hr2 : HasDerivAt r2 (-b t*q2 t-f t*r2 t) t) :
    HasDerivAt (fun x => q1 x*r2 x-r1 x*q2 x) 0 t := by
  exact ((hq1.mul hr2).sub (hr1.mul hq2)).congr_deriv (by ring)

/-- At a crossing the new regular q derivative vanishes and its companion
    derivative is explicitly finite, for every E. -/
theorem allEnergy_crossing (a v C K lam E q r : ℝ) (ha : a = 0)
    (hC : C ≠ 0) (hF : v^2 = C-K*a^2-lam*a^4) :
    allEnergyF a v C K E*q+a^2*r = 0 ∧
    -allEnergyB a v C K lam E*q-allEnergyF a v C K E*r =
      -(2*lam+(E-K)^2/C)*q := by
  subst a
  have hv : v^2 = C := by simpa using hF
  unfold allEnergyF allEnergyB
  constructor
  · simp
  · rw [hv]
    field_simp [hC]
    ring

/-- The E=0 mode H=a'/a and its first two jets. -/
theorem scalar_zero_mode (a v : ℝ → ℝ) (C K lam t : ℝ)
    (ha0 : a t ≠ 0)
    (hF : (v t)^2 = C-K*(a t)^2-lam*(a t)^4)
    (ha : HasDerivAt a (v t) t)
    (hv : HasDerivAt v (-K*a t-2*lam*(a t)^3) t) :
    HasDerivAt (fun x => v x/a x) (-C/(a t)^2-lam*(a t)^2) t ∧
    HasDerivAt (fun x => -C/(a x)^2-lam*(a x)^2)
      (scalarV C lam 0 (a t)*(v t/a t)) t := by
  constructor
  · apply (hv.div ha ha0).congr_deriv
    field_simp [ha0]
    rw [hF]
    ring
  · have h := ((hasDerivAt_const t (-C)).div (ha.pow 2) (pow_ne_zero 2 ha0)).sub
        ((ha.pow 2).const_mul lam)
    apply h.congr_deriv
    simp only [Pi.pow_apply]
    unfold scalarV
    field_simp [ha0]
    ring

/-- Frobenius indicial polynomial and its only two roots. -/
theorem frobenius_indicial (r : ℝ) : r*(r-1)=2 ↔ r = -1 ∨ r = 2 := by
  constructor
  · intro h
    have hh : (r+1)*(r-2)=0 := by nlinarith
    rcases mul_eq_zero.mp hh with hh | hh
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> norm_num

/-- Coefficients of the cubic numerator derived by differentiating q'=alpha*q+beta*p
    twice at a simple crossing, for a regular branch. This is a jet algebra theorem;
    the analytic existence of the third derivative is not implied by this theorem. -/
theorem frobenius_cubic_coefficient (C v p q q1 q2 q3 alpha alpha1 alpha2 beta beta1 beta2 p1 p2 : ℝ)
    (hC : C ≠ 0) (hv : v^2=C) (hq : q=0) (ha : alpha=0)
    (hb : beta=0) (hb1 : beta1=0) (hb2 : beta2=2*v^2/C)
    (h1 : q1=alpha*q+beta*p)
    (h2 : q2=alpha1*q+alpha*q1+beta1*p+beta*p1)
    (h3 : q3=alpha2*q+2*alpha1*q1+alpha*q2+beta2*p+2*beta1*p1+beta*p2) :
    q1=0 ∧ q2=0 ∧ q3/6=p/3 := by
  have hq1 : q1=0 := by rw [h1,hq,ha,hb]; ring
  have hq2 : q2=0 := by rw [h2,hq,ha,hq1,hb1,hb]; ring
  refine ⟨hq1,hq2,?_⟩
  rw [h3,hq,hq1,hq2,ha,hb2,hb1,hb,hv]
  field_simp [hC]
  ring

end LemScalar

#print axioms LemScalar.allEnergyF_deriv
#print axioms LemScalar.allEnergy_cancellation
#print axioms LemScalar.allEnergy_q_equation
#print axioms LemScalar.allEnergy_frame_inverse
#print axioms LemScalar.allEnergy_wronskian_deriv
#print axioms LemScalar.allEnergy_crossing
#print axioms LemScalar.scalar_zero_mode
#print axioms LemScalar.frobenius_indicial
#print axioms LemScalar.frobenius_cubic_coefficient

/-! ## G: tensor squared-amplitude invariant and constructive stable region.
The spectral variable T is the constant term of v_tensor''+(T+2 lam a^2)v_tensor=0.
For K=0 use T=k^2; for K=1 use T=n^2.
-/
namespace LemScalar

noncomputable def tensorD (a K lam T : ℝ) : ℝ := T-K-lam*a^2
noncomputable def tensorD1 (a v lam : ℝ) : ℝ := (-2*lam)*(a*v)
noncomputable def tensorD2 (a v K lam : ℝ) : ℝ := -2*lam*(v^2-K*a^2-2*lam*a^4)
noncomputable def tensorN (C K lam T : ℝ) : ℝ := (T-K)*(T^2-K*T-C*lam)
noncomputable def tensorV (a lam T : ℝ) : ℝ := -T-2*lam*a^2

/-- Constant spectral discriminant of the tensor squared amplitude. -/
theorem tensor_amplitude_identity (a v C K lam T : ℝ)
    (hF : v^2=C-K*a^2-lam*a^4) :
    2*tensorD a K lam T*tensorD2 a v K lam-(tensorD1 a v lam)^2
      -4*tensorV a lam T*(tensorD a K lam T)^2=4*tensorN C K lam T := by
  unfold tensorD tensorD1 tensorD2 tensorV tensorN
  have hC : C=v^2+K*a^2+lam*a^4 := by linarith
  rw [hC]
  ring

/-- Actual derivative of the tensor amplitude. -/
theorem tensorD_deriv (a v : ℝ → ℝ) (K lam T t : ℝ)
    (ha : HasDerivAt a (v t) t) :
    HasDerivAt (fun x => tensorD (a x) K lam T) (tensorD1 (a t) (v t) lam) t := by
  unfold tensorD tensorD1
  exact ((hasDerivAt_const t (T-K)).sub ((ha.pow 2).const_mul lam)).congr_deriv (by ring)

/-- Actual second derivative of the tensor amplitude. -/
theorem tensorD1_deriv (a v : ℝ → ℝ) (K lam t : ℝ)
    (ha : HasDerivAt a (v t) t)
    (hv : HasDerivAt v (-K*a t-2*lam*(a t)^3) t) :
    HasDerivAt (fun x => tensorD1 (a x) (v x) lam) (tensorD2 (a t) (v t) K lam) t := by
  unfold tensorD1 tensorD2
  exact ((ha.mul hv).const_mul (-2*lam)).congr_deriv (by ring)

/-- Above the upper algebraic edge the tensor amplitude and discriminant are positive. -/
theorem tensor_upper_positive (a A C K lam T : ℝ) (hl : 0 < lam) (hA : 0 < A)
    (hbound : a^2 ≤ A^2) (hC : C=K*A^2+lam*A^4)
    (hK : 0 ≤ K) (hT : K+lam*A^2 < T) :
    0 < tensorD a K lam T ∧ 0 < tensorN C K lam T := by
  have hlA : 0 < lam*A^2 := mul_pos hl (sq_pos_of_ne_zero (ne_of_gt hA))
  have h1 : 0 < T-K-lam*A^2 := by linarith
  have h2 : 0 < T+lam*A^2 := by linarith
  have h3 : 0 < T-K := by linarith
  have hh : T^2-K*T-C*lam=(T-K-lam*A^2)*(T+lam*A^2) := by rw [hC]; ring
  constructor
  · unfold tensorD
    have := mul_le_mul_of_nonneg_left hbound hl.le
    linarith
  · unfold tensorN
    rw [hh]
    exact mul_pos h3 (mul_pos h1 h2)

/-- Sign of the tensor discriminant inside the candidate gap. This alone
    is not an instability theorem: a spectral/monodromy argument is required. -/
theorem tensor_gap_discriminant (A C K lam T : ℝ) (hl : 0 < lam) (hA : 0 < A)
    (hC : C=K*A^2+lam*A^4) (hK : 0 ≤ K) (hlo : K<T) (hhi : T<K+lam*A^2) :
    tensorN C K lam T < 0 := by
  have hlA : 0 < lam*A^2 := mul_pos hl (sq_pos_of_ne_zero (ne_of_gt hA))
  have hh : T^2-K*T-C*lam=(T-K-lam*A^2)*(T+lam*A^2) := by rw [hC]; ring
  unfold tensorN
  rw [hh]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr hlo)
    (mul_neg_of_neg_of_pos (by linarith) (by linarith))

/-- The actual tensor Cauchy flow transforms into the regular amplitude system
    of C/E with a=1. No Floquet assumption is used. -/
theorem tensor_to_regular (a v y w : ℝ → ℝ) (C K lam T t : ℝ)
    (hD : tensorD (a t) K lam T ≠ 0)
    (hF : (v t)^2=C-K*(a t)^2-lam*(a t)^4)
    (ha : HasDerivAt a (v t) t)
    (hv : HasDerivAt v (-K*a t-2*lam*(a t)^3) t)
    (hy : HasDerivAt y (w t) t)
    (hw : HasDerivAt w (tensorV (a t) lam T*y t) t) :
    let D := fun x => tensorD (a x) K lam T
    let d := fun x => tensorD1 (a x) (v x) lam
    let p := fun x => D x*w x-d x*y x/2
    HasDerivAt y (d t/(2*D t)*y t+p t/D t) t ∧
    HasDerivAt p (d t/(2*D t)*p t-tensorN C K lam T/D t*y t) t := by
  dsimp only
  have hd := tensorD_deriv a v K lam T t ha
  have hdd := tensorD1_deriv a v K lam t ha hv
  constructor
  · apply hy.congr_deriv
    field_simp [hD]
    ring
  · apply ((hd.mul hw).sub ((hdd.mul hy).div_const 2)).congr_deriv
    have hi := tensor_amplitude_identity (a t) (v t) C K lam T hF
    have haux : tensorD (a t) K lam T*tensorV (a t) lam T - tensorD2 (a t) (v t) K lam/2 =
        -((tensorD1 (a t) (v t) lam)^2/4+tensorN C K lam T)/tensorD (a t) K lam T := by
      apply (eq_div_iff hD).2
      linear_combination (-1/4 : ℝ)*hi
    calc
      _ = tensorD1 (a t) (v t) lam/2*w t +
          (tensorD (a t) K lam T*tensorV (a t) lam T-tensorD2 (a t) (v t) K lam/2)*y t := by ring
      _ = _ := by rw [haux]; field_simp [hD]; ring

/-- A genuine uniform tensor bound from the conserved regular-system energy,
    valid everywhere on a globally defined bounded background above the upper edge. -/
theorem tensor_global_bound (a v y w : ℝ → ℝ) (C K lam T A s t : ℝ)
    (hl : 0 < lam) (hA : 0 < A) (hC : C=K*A^2+lam*A^4)
    (hK : 0 ≤ K) (hT : K+lam*A^2<T)
    (hbound : ∀ x, (a x)^2 ≤ A^2)
    (hF : ∀ x, (v x)^2=C-K*(a x)^2-lam*(a x)^4)
    (ha : ∀ x, HasDerivAt a (v x) x)
    (hv : ∀ x, HasDerivAt v (-K*a x-2*lam*(a x)^3) x)
    (hy : ∀ x, HasDerivAt y (w x) x)
    (hw : ∀ x, HasDerivAt w (tensorV (a x) lam T*y x) x) :
    let D := fun x => tensorD (a x) K lam T
    let d := fun x => tensorD1 (a x) (v x) lam
    let p := fun x => D x*w x-d x*y x/2
    let N := tensorN C K lam T
    (y t)^2 ≤ regularEnergy N (D s) (y s) (p s)*(T-K)/N := by
  dsimp only
  let D := fun x => tensorD (a x) K lam T
  let d := fun x => tensorD1 (a x) (v x) lam
  let p := fun x => D x*w x-d x*y x/2
  let N := tensorN C K lam T
  have hD (x : ℝ) : 0 < D x := (tensor_upper_positive (a x) A C K lam T hl hA (hbound x) hC hK hT).1
  have hN : 0 < N := (tensor_upper_positive (a s) A C K lam T hl hA (hbound s) hC hK hT).2
  have hd (x : ℝ) : HasDerivAt D (d x) x := tensorD_deriv a v K lam T x (ha x)
  have hq (x : ℝ) : HasDerivAt y (d x/(2*D x)*y x+(fun _ : ℝ => (1:ℝ)) x ^2/D x*p x) x := by
    have hh := (tensor_to_regular a v y w C K lam T x (ne_of_gt (hD x)) (hF x) (ha x) (hv x) (hy x) (hw x)).1
    simpa [D, d, p, div_eq_mul_inv, mul_comm] using hh
  have hp (x : ℝ) : HasDerivAt p (d x/(2*D x)*p x-N*(fun _ : ℝ => (1:ℝ)) x ^2/D x*y x) x := by
    have hh := (tensor_to_regular a v y w C K lam T x (ne_of_gt (hD x)) (hF x) (ha x) (hv x) (hy x) (hw x)).2
    simpa [D, d, p, N] using hh
  have hB : D t ≤ T-K := by
    change T-K-lam*(a t)^2 ≤ T-K
    nlinarith [mul_nonneg hl.le (sq_nonneg (a t))]
  have hJ := regularEnergy_constant D (fun _ => 1) y p d N hD hd hq hp t s
  exact (regularEnergy_uniform_bound N (D t) (y t) (p t) _ _ hN (hD t) hB hJ).1

/-- Exact closed-universe threshold arithmetic: existence of a physical integer
    label n>=3 in the open candidate gap iff lam*A^2>8. -/
theorem closed_tensor_gap_threshold (x : ℝ) :
    (∃ n : ℕ, 3 ≤ n ∧ (n : ℝ)^2 < 1+x) ↔ 8 < x := by
  constructor
  · rintro ⟨n,hn,h⟩
    have hn' : (3:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    have hsq : (3:ℝ)*3 ≤ (n:ℝ)*(n:ℝ) := mul_le_mul hn' hn' (by norm_num) (by linarith)
    nlinarith
  · intro h
    exact ⟨3,le_rfl,by norm_num; linarith⟩

/-- At the upper threshold the n=3 mode is exactly on the algebraic edge. -/
theorem closed_tensor_threshold_edge (x : ℝ) (hx : x=8) : (3:ℝ)^2=1+x := by
  rw [hx]
  norm_num

end LemScalar

#print axioms LemScalar.tensor_amplitude_identity
#print axioms LemScalar.tensorD_deriv
#print axioms LemScalar.tensorD1_deriv
#print axioms LemScalar.tensor_upper_positive
#print axioms LemScalar.tensor_gap_discriminant
#print axioms LemScalar.tensor_to_regular
#print axioms LemScalar.tensor_global_bound
#print axioms LemScalar.closed_tensor_gap_threshold
#print axioms LemScalar.closed_tensor_threshold_edge

namespace LemScalar

noncomputable def allEnergyR (a v f u w : ℝ) : ℝ := (a*w+(v-a*f)*u)/a^2
noncomputable def allEnergyW (a v f q r : ℝ) : ℝ := a*r+(a*f-v)*q/a^2

set_option maxHeartbeats 2000000 in
/-- Actual forward frame at all spectral parameters. -/
theorem allEnergy_scalar_to_regular (a v u w : ℝ → ℝ) (C K lam E t : ℝ)
    (hC : C ≠ 0) (ha0 : a t ≠ 0)
    (hF : (v t)^2=C-K*(a t)^2-lam*(a t)^4)
    (ha : HasDerivAt a (v t) t)
    (hv : HasDerivAt v (-K*a t-2*lam*(a t)^3) t)
    (hu : HasDerivAt u (w t) t)
    (hw : HasDerivAt w (scalarV C lam E (a t)*u t) t) :
    let f := fun x => allEnergyF (a x) (v x) C K E
    let q := fun x => a x*u x
    let r := fun x => allEnergyR (a x) (v x) (f x) (u x) (w x)
    HasDerivAt q (f t*q t+(a t)^2*r t) t ∧
    HasDerivAt r (-allEnergyB (a t) (v t) C K lam E*q t-f t*r t) t := by
  dsimp only
  have hf := allEnergyF_deriv a v C K lam E t ha hv
  have hn := (ha.mul hw).add ((hv.sub (ha.mul hf)).mul hu)
  constructor
  · apply (ha.mul hu).congr_deriv
    unfold allEnergyR
    field_simp [ha0]
    ring
  · unfold allEnergyR
    apply (hn.div (ha.pow 2) (pow_ne_zero 2 ha0)).congr_deriv
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
    have hCeq : C=(v t)^2+K*(a t)^2+lam*(a t)^4 := by linarith
    unfold allEnergyF allEnergyFJet allEnergyB scalarV
    field_simp [ha0,hC]
    rw [hCeq]
    ring

set_option maxHeartbeats 2000000 in
/-- Actual inverse differential frame: the new regular system implies the
    original scalar second-order equation at every nonzero a, for any E. -/
theorem allEnergy_regular_to_scalar (a v q r : ℝ → ℝ) (C K lam E t : ℝ)
    (hC : C ≠ 0) (ha0 : a t ≠ 0)
    (hF : (v t)^2=C-K*(a t)^2-lam*(a t)^4)
    (ha : HasDerivAt a (v t) t)
    (hv : HasDerivAt v (-K*a t-2*lam*(a t)^3) t)
    (hq : HasDerivAt q (allEnergyF (a t) (v t) C K E*q t+(a t)^2*r t) t)
    (hr : HasDerivAt r (-allEnergyB (a t) (v t) C K lam E*q t-
      allEnergyF (a t) (v t) C K E*r t) t) :
    HasDerivAt (fun x => q x/a x)
      (allEnergyW (a t) (v t) (allEnergyF (a t) (v t) C K E) (q t) (r t)) t ∧
    HasDerivAt (fun x => allEnergyW (a x) (v x) (allEnergyF (a x) (v x) C K E) (q x) (r x))
      (scalarV C lam E (a t)*(q t/a t)) t := by
  have hf := allEnergyF_deriv a v C K lam E t ha hv
  have hn := ((ha.mul hf).sub hv).mul hq
  constructor
  · apply (hq.div ha ha0).congr_deriv
    unfold allEnergyW
    field_simp [ha0]
    ring
  · unfold allEnergyW
    apply ((ha.mul hr).add (hn.div (ha.pow 2) (pow_ne_zero 2 ha0))).congr_deriv
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
    have hCeq : C=(v t)^2+K*(a t)^2+lam*(a t)^4 := by linarith
    unfold allEnergyF allEnergyFJet allEnergyB scalarV
    field_simp [ha0,hC]
    rw [hCeq]
    ring

/-- Global Wronskian conservation for every real spectral parameter. -/
theorem allEnergy_wronskian_constant (a f b q1 r1 q2 r2 : ℝ → ℝ) (s t : ℝ)
    (hq1 : ∀ x, HasDerivAt q1 (f x*q1 x+(a x)^2*r1 x) x)
    (hr1 : ∀ x, HasDerivAt r1 (-b x*q1 x-f x*r1 x) x)
    (hq2 : ∀ x, HasDerivAt q2 (f x*q2 x+(a x)^2*r2 x) x)
    (hr2 : ∀ x, HasDerivAt r2 (-b x*q2 x-f x*r2 x) x) :
    q1 s*r2 s-r1 s*q2 s=q1 t*r2 t-r1 t*q2 t := by
  have h (x : ℝ) := allEnergy_wronskian_deriv a f b q1 r1 q2 r2 x (hq1 x) (hr1 x) (hq2 x) (hr2 x)
  exact is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt) (fun x => (h x).deriv) s t

end LemScalar

#print axioms LemScalar.allEnergy_scalar_to_regular
#print axioms LemScalar.allEnergy_regular_to_scalar
#print axioms LemScalar.allEnergy_wronskian_constant
namespace LemScalar
open Filter Topology

/-- Derivative at a simple zero in the exact quotient form used below. -/
theorem crossing_slope_limit (a : ℝ → ℝ) (t v : ℝ)
    (ha : HasDerivAt a v t) (ha0 : a t=0) :
    Tendsto (fun x => a x/(x-t)) (𝓝[≠] t) (𝓝 v) := by
  simpa only [slope_fun_def_field, ha0, sub_zero] using ha.tendsto_slope

/-- The pole branch: a genuine punctured-neighbourhood limit, not a jet assumption. -/
theorem frobenius_residue_limit (a q : ℝ → ℝ) (t v : ℝ)
    (ha : HasDerivAt a v t) (ha0 : a t=0) (hv : v ≠ 0)
    (hq : ContinuousAt q t) :
    Tendsto (fun x => (x-t)*(q x/a x)) (𝓝[≠] t) (𝓝 (q t/v)) := by
  have hs := crossing_slope_limit a t v ha ha0
  have hq' : Tendsto q (𝓝[≠] t) (𝓝 (q t)) := hq.mono_left nhdsWithin_le_nhds
  have h := hq'.div hs hv
  apply h.congr'
  filter_upwards with x
  change q x / (a x / (x-t)) = (x-t)*(q x/a x)
  rw [div_div_eq_mul_div, ← mul_div_assoc, mul_comm (q x) (x-t)]

/-- A primitive of a²g at a simple zero has the exact cubic coefficient.
    This uses L'Hopital on the punctured real neighbourhood. -/
theorem crossing_cubic_primitive_limit (a g X : ℝ → ℝ) (t v : ℝ)
    (ha : HasDerivAt a v t) (ha0 : a t=0) (hg : ContinuousAt g t)
    (hX : ∀ x, HasDerivAt X ((a x)^2*g x) x) (hX0 : X t=0) :
    Tendsto (fun x => X x/(x-t)^3) (𝓝[≠] t) (𝓝 (v^2*g t/3)) := by
  have hs := crossing_slope_limit a t v ha ha0
  have hg' : Tendsto g (𝓝[≠] t) (𝓝 (g t)) := hg.mono_left nhdsWithin_le_nhds
  have hratio : Tendsto (fun x => (a x)^2*g x/(3*(x-t)^2))
      (𝓝[≠] t) (𝓝 (v^2*g t/3)) := by
    have hh := ((hs.pow 2).mul hg').div tendsto_const_nhds (by norm_num : (3:ℝ) ≠ 0)
    apply hh.congr'
    filter_upwards with x
    change ((a x/(x-t))^2*g x)/3 = (a x)^2*g x/(3*(x-t)^2)
    rw [div_pow, div_mul_eq_mul_div, div_div, mul_comm ((x-t)^2) 3]
  have hf : ∀ᶠ x in 𝓝[≠] t, HasDerivAt X ((a x)^2*g x) x := Eventually.of_forall hX
  have hd (x : ℝ) : HasDerivAt (fun z : ℝ => (z-t)^3) (3*(x-t)^2) x := by
    convert ((hasDerivAt_id x).sub_const t).pow 3 using 1
    simp only [id_eq]
    ring
  have hd' : ∀ᶠ x in 𝓝[≠] t, HasDerivAt (fun z : ℝ => (z-t)^3) (3*(x-t)^2) x :=
    Eventually.of_forall hd
  have hne : ∀ᶠ x in 𝓝[≠] t, 3*(x-t)^2 ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x ≠ t := by simpa using hx
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (sub_ne_zero.mpr hx'))
  have hx : Tendsto X (𝓝[≠] t) (𝓝 0) := by
    rw [← hX0]
    exact (hX t).continuousAt.mono_left nhdsWithin_le_nhds
  have hz : Tendsto (fun z : ℝ => (z-t)^3) (𝓝[≠] t) (𝓝 0) := by
    have hh : ContinuousAt (fun z : ℝ => (z-t)^3) t := ((continuous_id.sub continuous_const).pow 3).continuousAt
    simpa using hh.mono_left (show 𝓝[≠] t ≤ 𝓝 t from nhdsWithin_le_nhds)
  exact HasDerivAt.lhopital_zero_nhdsNE hf hd' hne hx hz hratio

/-- Normalized regular state: derivative of q/sqrt D loses the amplitude jet. -/
theorem regular_normalized_q_deriv (D a d q p : ℝ → ℝ) (t : ℝ)
    (hD : 0 < D t) (hd : HasDerivAt D (d t) t)
    (hq : HasDerivAt q (d t/(2*D t)*q t+(a t)^2/D t*p t) t) :
    HasDerivAt (fun x => q x/Real.sqrt (D x))
      ((a t)^2*(p t/(D t*Real.sqrt (D t)))) t := by
  have hr := hd.sqrt (ne_of_gt hD)
  have hR2 : (Real.sqrt (D t))^2=D t := Real.sq_sqrt hD.le
  have hR0 : Real.sqrt (D t) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hD)
  apply (hq.div hr hR0).congr_deriv
  generalize hR : Real.sqrt (D t)=R at hR2 hR0 ⊢
  rw [← hR2]
  field_simp [hR0]
  ring

/-- Exact real Frobenius regular-branch coefficient, with no assumed Taylor jet.
    The limit is two-sided on the punctured real line. -/
theorem frobenius_regular_limit (a D d q p : ℝ → ℝ) (t v C : ℝ)
    (ha : HasDerivAt a v t) (ha0 : a t=0) (hC : 0<C) (hv : v^2=C)
    (hD0 : D t=C) (hD : ∀ x, 0<D x) (hd : ∀ x, HasDerivAt D (d x) x)
    (hq : ∀ x, HasDerivAt q (d x/(2*D x)*q x+(a x)^2/D x*p x) x)
    (hp : ContinuousAt p t) (hq0 : q t=0) :
    Tendsto (fun x => (q x/a x)/(x-t)^2) (𝓝[≠] t) (𝓝 (p t/(3*v))) := by
  let R := fun x => Real.sqrt (D x)
  let X := fun x => q x/R x
  let g := fun x => p x/(D x*R x)
  have hv0 : v ≠ 0 := by
    intro hh
    rw [hh] at hv
    norm_num at hv
    linarith
  have hR (x : ℝ) : R x ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (hD x))
  have hcr : ContinuousAt R t := Real.continuous_sqrt.continuousAt.comp (hd t).continuousAt
  have hcg : ContinuousAt g t := hp.div ((hd t).continuousAt.mul hcr)
    (mul_ne_zero (ne_of_gt (hD t)) (hR t))
  have hX (x : ℝ) : HasDerivAt X ((a x)^2*g x) x :=
    regular_normalized_q_deriv D a d q p x (hD x) (hd x) (hq x)
  have hX0 : X t=0 := by simp [X,hq0]
  have hlim := crossing_cubic_primitive_limit a g X t v ha ha0 hcg hX hX0
  have hr' : Tendsto R (𝓝[≠] t) (𝓝 (R t)) := hcr.mono_left nhdsWithin_le_nhds
  have hs := crossing_slope_limit a t v ha ha0
  have hh := (hlim.mul hr').div hs hv0
  have hvalue : (v^2*g t/3)*R t/v=p t/(3*v) := by
    dsimp [g]
    rw [hv,← hD0]
    field_simp [ne_of_gt (hD t),hR t,hv0]
  rw [hvalue] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : x ≠ t := by simpa using hx
  dsimp [X]
  by_cases hax : a x=0
  · simp [hax]
  · field_simp [hax,hR x,sub_ne_zero.mpr hx']

end LemScalar

#print axioms LemScalar.crossing_slope_limit
#print axioms LemScalar.frobenius_residue_limit
#print axioms LemScalar.crossing_cubic_primitive_limit
#print axioms LemScalar.regular_normalized_q_deriv
#print axioms LemScalar.frobenius_regular_limit
namespace LemScalar
open scoped Matrix

/-! The homogeneous scalar mode has a regular second solution even at a turning
point. M is the squared maximal scale factor, not the monodromy matrix. -/
noncomputable def zeroScalarG (a K lam M : ℝ) : ℝ :=
  -(K+lam*(M-a^2))/((K+2*lam*M)*(K+lam*(M+a^2)))
noncomputable def zeroScalarGJet (a v K lam M : ℝ) : ℝ :=
  4*lam*a*v*(K+lam*M)/((K+2*lam*M)*(K+lam*(M+a^2))^2)

/-- Both denominators of the zero-mode primitive are strictly positive. -/
theorem zeroScalar_denominators (a C K lam M : ℝ) (hC : 0<C) (hl : 0<lam)
    (hM : 0<M) (hF : C=M*(K+lam*M)) :
    0<K+2*lam*M ∧ 0<K+lam*(M+a^2) := by
  have h : 0<K+lam*M := by
    by_contra! hn
    have hh := mul_nonpos_of_nonneg_of_nonpos hM.le hn
    linarith
  constructor
  · linarith [mul_pos hl hM]
  · nlinarith [mul_nonneg hl.le (sq_nonneg a)]

/-- Differentiation of the zero-mode primitive integrand. -/
theorem zeroScalarG_deriv (a v : ℝ → ℝ) (K lam M t : ℝ)
    (hS : K+2*lam*M ≠ 0) (hB : K+lam*(M+(a t)^2) ≠ 0)
    (ha : HasDerivAt a (v t) t) :
    HasDerivAt (fun x => zeroScalarG (a x) K lam M)
      (zeroScalarGJet (a t) (v t) K lam M) t := by
  unfold zeroScalarG zeroScalarGJet
  have hn := ((hasDerivAt_const t K).add (((hasDerivAt_const t M).sub (ha.pow 2)).const_mul lam)).neg
  have hd := ((hasDerivAt_const t K).add (((ha.pow 2).const_add M).const_mul lam)).const_mul (K+2*lam*M)
  apply (hn.div hd (mul_ne_zero hS hB)).congr_deriv
  simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.neg_apply]
  field_simp [hS,hB]
  ring

/-- The exact Wronskian of H and c+H times the new primitive is one. -/
theorem zeroScalar_wronskian (a v C K lam M : ℝ) (ha : a≠0)
    (hS : K+2*lam*M≠0) (hB : K+lam*(M+a^2)≠0)
    (hC : C=M*(K+lam*M)) (hF : v^2=C-K*a^2-lam*a^4) :
    (v/a)^2*zeroScalarG a K lam M-(1/(K+2*lam*M))*(-C/a^2-lam*a^2)=1 := by
  have hv : v^2 = (M-a^2)*(K+lam*(M+a^2)) := by rw [hF,hC]; ring
  unfold zeroScalarG
  rw [div_pow, hv, hC]
  have hS' : M * lam * 2 + K ≠ 0 := by
    rw [show M * lam * 2 + K = K + 2 * lam * M by ring]
    exact hS
  field_simp [ha,hS,hB,hS']
  ring_nf
  linear_combination a^2 * (mul_inv_cancel₀ hS')

/-- The second derivative identity is valid even at v=0 (a!=0). -/
theorem zeroScalar_second_identity (a v C K lam M : ℝ) (ha : a≠0)
    (hS : K+2*lam*M≠0) (hB : K+lam*(M+a^2)≠0)
    (hC : C=M*(K+lam*M)) (hF : v^2=C-K*a^2-lam*a^4) :
    2*(-C/a^2-lam*a^2)*zeroScalarG a K lam M+(v/a)*zeroScalarGJet a v K lam M =
      scalarV C lam 0 a/(K+2*lam*M) := by
  unfold zeroScalarG zeroScalarGJet scalarV
  field_simp [ha,hS,hB]
  ring_nf
  rw [hF,hC]
  ring

/-- The second zero-energy solution, for any primitive of the regular integrand. -/
theorem zeroScalar_second_solution (a v I : ℝ → ℝ) (C K lam M t : ℝ)
    (ha0 : a t≠0) (hS : K+2*lam*M≠0) (hB : K+lam*(M+(a t)^2)≠0)
    (hC : C=M*(K+lam*M)) (hF : (v t)^2=C-K*(a t)^2-lam*(a t)^4)
    (ha : HasDerivAt a (v t) t) (hv : HasDerivAt v (-K*a t-2*lam*(a t)^3) t)
    (hI : HasDerivAt I (zeroScalarG (a t) K lam M) t) :
    let H := fun x => v x/a x
    let J := fun x => -C/(a x)^2-lam*(a x)^2
    let G := fun x => zeroScalarG (a x) K lam M
    let u := fun x => 1/(K+2*lam*M)+H x*I x
    let w := fun x => J x*I x+H x*G x
    HasDerivAt u (w t) t ∧ HasDerivAt w (scalarV C lam 0 (a t)*u t) t := by
  dsimp only
  have h := scalar_zero_mode a v C K lam t ha0 hF ha hv
  have hg := zeroScalarG_deriv a v K lam M t hS hB ha
  constructor
  · exact ((h.1.mul hI).const_add (1/(K+2*lam*M)))
  · apply ((h.2.mul hI).add (h.1.mul hg)).congr_deriv
    have hh := zeroScalar_second_identity (a t) (v t) C K lam M ha0 hS hB hC hF
    calc
      _ = scalarV C lam 0 (a t)*(v t/a t)*I t +
        (2*(-C/(a t)^2-lam*(a t)^2)*zeroScalarG (a t) K lam M+
        (v t/a t)*zeroScalarGJet (a t) (v t) K lam M) := by ring
      _ = _ := by rw [hh]; ring

/-- The primitive's derivative is strictly negative for K>=0 and a²<M. -/
theorem zeroScalarG_negative (a K lam M : ℝ) (hK : 0≤K) (hl : 0<lam)
    (hM : 0<M) (ha : a^2<M) : zeroScalarG a K lam M<0 := by
  unfold zeroScalarG
  have hn : 0<K+lam*(M-a^2) := by nlinarith [mul_pos hl (sub_pos.mpr ha)]
  have hS : 0<K+2*lam*M := by nlinarith [mul_pos hl hM]
  have hB : 0<K+lam*(M+a^2) := by nlinarith [mul_pos hl (by linarith [sq_nonneg a] : 0<M+a^2)]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hn) (mul_pos hS hB)

/-! Tensor gap: a direct Wronskian comparison avoids complex elliptic functions.
The following formal results cover the differential identity and the transfer
matrix sign implication. The interval comparison and reflection-to-flow proof
are in the analytic notes and are not implied by these separate lemmas. -/

/-- Actual comparison identity for two tensor solutions at spectral values T,U. -/
theorem tensor_comparison_wronskian (a y w z r : ℝ → ℝ) (lam T U t : ℝ)
    (hy : HasDerivAt y (w t) t) (hw : HasDerivAt w (tensorV (a t) lam T*y t) t)
    (hz : HasDerivAt z (r t) t) (hr : HasDerivAt r (tensorV (a t) lam U*z t) t) :
    HasDerivAt (fun x => w x*z x-y x*r x) ((U-T)*y t*z t) t := by
  apply ((hw.mul hz).sub (hy.mul hr)).congr_deriv
  unfold tensorV
  ring

/-- The lower tensor band-edge solution is a itself. -/
theorem tensor_lower_edge_solution (a v : ℝ → ℝ) (K lam t : ℝ)
    (ha : HasDerivAt a (v t) t)
    (hv : HasDerivAt v (-K*a t-2*lam*(a t)^3) t) :
    HasDerivAt a (v t) t ∧ HasDerivAt v (tensorV (a t) lam K*a t) t := by
  exact ⟨ha,hv.congr_deriv (by unfold tensorV; ring)⟩

/-- Factorisation used to construct the upper-edge solution. -/
theorem tensor_turning_factor (a v C K lam M : ℝ)
    (hC : C=M*(K+lam*M)) (hF : v^2=C-K*a^2-lam*a^4) :
    v^2=(M-a^2)*(K+lam*(M+a^2)) := by rw [hF,hC]; ring

/-- Upper-edge solution on the open quarter-cycle, where the square root
    is nonzero. Its endpoint derivative is obtained separately by extension. -/
theorem tensor_upper_edge_jet (a v : ℝ → ℝ) (C K lam M t : ℝ)
    (hM : 0<M-(a t)^2) (hC : C=M*(K+lam*M))
    (hF : (v t)^2=C-K*(a t)^2-lam*(a t)^4)
    (ha : HasDerivAt a (v t) t) (hv : HasDerivAt v (-K*a t-2*lam*(a t)^3) t) :
    let z := fun x => Real.sqrt (M-(a x)^2)
    let r := fun x => -(a x*v x)/z x
    HasDerivAt z (r t) t ∧ HasDerivAt r (tensorV (a t) lam (K+lam*M)*z t) t := by
  dsimp only
  have hz0 : Real.sqrt (M-(a t)^2)≠0 := ne_of_gt (Real.sqrt_pos.2 hM)
  have hzs : (Real.sqrt (M-(a t)^2))^2=M-(a t)^2 := Real.sq_sqrt hM.le
  have hd := (hasDerivAt_const t M).sub (ha.pow 2)
  have hz : HasDerivAt (fun x => Real.sqrt (M-(a x)^2)) (-(a t*v t)/Real.sqrt (M-(a t)^2)) t := by
    apply (hd.sqrt (ne_of_gt hM)).congr_deriv
    simp only [Pi.sub_apply, Pi.pow_apply]
    field_simp [hz0]
    ring
  constructor
  · exact hz
  · apply (((ha.mul hv).neg).div hz hz0).congr_deriv
    simp only [Pi.neg_apply, Pi.mul_apply]
    have hfac := tensor_turning_factor (a t) (v t) C K lam M hC hF
    generalize hR : Real.sqrt (M-(a t)^2)=R at hzs hz0 ⊢
    have hM' : M=R^2+(a t)^2 := by linarith
    rw [hM'] at hfac ⊢
    unfold tensorV
    field_simp [hz0]
    ring_nf
    rw [hfac]
    ring

/-- Reflection through a turning point gives this full-period transfer
    matrix when the quarter-cycle transfer has determinant one. -/
noncomputable def tensorReflectedTransfer (c s cp sp : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![c*sp+s*cp,2*s*sp;2*c*cp,c*sp+s*cp]

/-- The sign of the two comparison data implies a strictly hyperbolic trace. -/
theorem tensor_reflected_trace_gap (c s cp sp : ℝ) (hdet : c*sp-s*cp=1)
    (hc : 0<c) (hsp : sp<0) :
    Matrix.trace (tensorReflectedTransfer c s cp sp)< -2 := by
  have hp : c*sp<0 := mul_neg_of_pos_of_neg hc hsp
  simp [tensorReflectedTransfer,Matrix.trace,Fin.sum_univ_two]
  linarith

/-- At the upper edge the reflected transfer has trace -2 and a nonzero
    off-diagonal term if the comparison derivative does not vanish. -/
theorem tensor_upper_edge_jordan (c s cp sp : ℝ) (hdet : c*sp-s*cp=1)
    (hc : c=0) (hs : s≠0) (hsp : sp≠0) :
    Matrix.trace (tensorReflectedTransfer c s cp sp) = -2 ∧
    tensorReflectedTransfer c s cp sp 0 1 ≠ 0 := by
  constructor
  · simp [tensorReflectedTransfer,Matrix.trace,Fin.sum_univ_two,hc] at *
    linarith
  · simpa [tensorReflectedTransfer] using mul_ne_zero (mul_ne_zero (by norm_num : (2:ℝ)≠0) hs) hsp

end LemScalar

#print axioms LemScalar.zeroScalar_denominators
#print axioms LemScalar.zeroScalarG_deriv
#print axioms LemScalar.zeroScalar_wronskian
#print axioms LemScalar.zeroScalar_second_identity
#print axioms LemScalar.zeroScalar_second_solution
#print axioms LemScalar.zeroScalarG_negative
#print axioms LemScalar.tensor_comparison_wronskian
#print axioms LemScalar.tensor_lower_edge_solution
#print axioms LemScalar.tensor_turning_factor
#print axioms LemScalar.tensor_upper_edge_jet
#print axioms LemScalar.tensor_reflected_trace_gap
#print axioms LemScalar.tensor_upper_edge_jordan
namespace LemScalar

/-! A conserved quadratic form without division by D, valid at all energies.
Its determinant is the scalar spectral polynomial N. -/
noncomputable def allEnergyL (a v C K lam E : ℝ) : ℝ :=
  a*v*((E-K)*(E-K-lam*a^2)/C+2*lam)
noncomputable def allEnergyLJet (a v C K lam E : ℝ) : ℝ :=
  (v^2+a*(-K*a-2*lam*a^3))*((E-K)*(E-K-lam*a^2)/C+2*lam)
    +a*v*(-2*(E-K)*lam*a*v/C)
noncomputable def allEnergyQ0 (C K lam E : ℝ) : ℝ := E*(4*lam+(E-K)^2/C)
noncomputable def allEnergyQ1 (C K lam E : ℝ) : ℝ :=
  4*lam^2-4*K*(E-K)*lam/C-K*(E-K)^3/C^2
noncomputable def allEnergyQ2 (C K lam E : ℝ) : ℝ :=
  -4*(E-K)*lam^2/C+lam*(E-K)^2*(K-(E-K))/C^2
noncomputable def allEnergyQ3 (C K lam E : ℝ) : ℝ := (E-K)^2*lam^2/C^2
noncomputable def allEnergyQ (a C K lam E : ℝ) : ℝ :=
  allEnergyQ0 C K lam E + a^2*allEnergyQ1 C K lam E +
    a^4*allEnergyQ2 C K lam E + a^6*allEnergyQ3 C K lam E
noncomputable def allEnergyQJet (a v C K lam E : ℝ) : ℝ :=
  2*a*v*allEnergyQ1 C K lam E + 4*a^3*v*allEnergyQ2 C K lam E +
    6*a^5*v*allEnergyQ3 C K lam E

set_option maxHeartbeats 4000000 in
/-- The determinant is exactly N, with no restriction on the sign of D or E. -/
theorem allEnergy_form_det (a v C K lam E : ℝ) (hC : C≠0)
    (hF : v^2=C-K*a^2-lam*a^4) :
    ampSq a v E*allEnergyQ a C K lam E-(allEnergyL a v C K lam E)^2=phaseSq C K lam E := by
  have hc : C=v^2+K*a^2+lam*a^4 := by linarith
  unfold ampSq allEnergyQ allEnergyQ0 allEnergyQ1 allEnergyQ2 allEnergyQ3 allEnergyL phaseSq
  field_simp [hC]
  rw [hc]
  ring

set_option maxHeartbeats 4000000 in
/-- All coefficient equations for conservation of the nonsingular quadratic form. -/
theorem allEnergy_form_identities (a v C K lam E : ℝ) (hC : C≠0)
    (hF : v^2=C-K*a^2-lam*a^4) :
    let D := ampSq a v E
    let d := ampJet a v E K lam
    let f := allEnergyF a v C K E
    let B := allEnergyB a v C K lam E
    let L := allEnergyL a v C K lam E
    let Q := allEnergyQ a C K lam E
    d-2*f*D+2*a^2*L=0 ∧
    allEnergyLJet a v C K lam E+a^2*Q-B*D=0 ∧
    allEnergyQJet a v C K lam E+2*f*Q-2*B*L=0 := by
  dsimp only
  have hc : C=v^2+K*a^2+lam*a^4 := by linarith
  constructor
  · unfold ampSq ampJet allEnergyF allEnergyL
    field_simp [hC]
    rw [hc]
    ring
  constructor
  · unfold allEnergyLJet allEnergyQ allEnergyQ0 allEnergyQ1 allEnergyQ2 allEnergyQ3 allEnergyB ampSq
    field_simp [hC]
    rw [hc]
    ring
  · unfold allEnergyQJet allEnergyQ allEnergyQ0 allEnergyQ1 allEnergyQ2 allEnergyQ3 allEnergyF allEnergyB allEnergyL
    field_simp [hC]
    rw [hc]
    ring

/-- Actual derivative of the off-diagonal coefficient. -/
theorem allEnergyL_deriv (a v : ℝ → ℝ) (C K lam E t : ℝ)
    (ha : HasDerivAt a (v t) t) (hv : HasDerivAt v (-K*a t-2*lam*(a t)^3) t) :
    HasDerivAt (fun x => allEnergyL (a x) (v x) C K lam E)
      (allEnergyLJet (a t) (v t) C K lam E) t := by
  unfold allEnergyL allEnergyLJet
  have h := (((hasDerivAt_const t (E-K)).sub ((ha.pow 2).const_mul lam)).const_mul (E-K)).div_const C
  apply ((ha.mul hv).mul (h.add_const (2*lam))).congr_deriv
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
  ring

/-- Actual derivative of the diagonal coefficient. -/
theorem allEnergyQ_deriv (a v : ℝ → ℝ) (C K lam E t : ℝ)
    (ha : HasDerivAt a (v t) t) :
    HasDerivAt (fun x => allEnergyQ (a x) C K lam E)
      (allEnergyQJet (a t) (v t) C K lam E) t := by
  unfold allEnergyQ allEnergyQJet
  have hh := ((((ha.pow 2).mul_const (allEnergyQ1 C K lam E)).const_add (allEnergyQ0 C K lam E)).add
    ((ha.pow 4).mul_const (allEnergyQ2 C K lam E))).add
      ((ha.pow 6).mul_const (allEnergyQ3 C K lam E))
  exact hh.congr_deriv (by ring)

noncomputable def allEnergyInvariant (a v C K lam E q r : ℝ) : ℝ :=
  ampSq a v E*r^2+2*allEnergyL a v C K lam E*q*r+allEnergyQ a C K lam E*q^2

/-- Actual derivative of the global quadratic form; no division by D. -/
theorem allEnergyInvariant_deriv (a v q r : ℝ → ℝ) (C K lam E t : ℝ)
    (hC : C≠0) (hF : (v t)^2=C-K*(a t)^2-lam*(a t)^4)
    (ha : HasDerivAt a (v t) t) (hv : HasDerivAt v (-K*a t-2*lam*(a t)^3) t)
    (hq : HasDerivAt q (allEnergyF (a t) (v t) C K E*q t+(a t)^2*r t) t)
    (hr : HasDerivAt r (-allEnergyB (a t) (v t) C K lam E*q t-allEnergyF (a t) (v t) C K E*r t) t) :
    HasDerivAt (fun x => allEnergyInvariant (a x) (v x) C K lam E (q x) (r x)) 0 t := by
  unfold allEnergyInvariant
  have hd := ampSq_deriv a v E K lam t ha hv
  have hL := allEnergyL_deriv a v C K lam E t ha hv
  have hQ := allEnergyQ_deriv a v C K lam E t ha
  apply (((hd.mul (hr.pow 2)).add (((hL.const_mul 2).mul hq).mul hr)).add (hQ.mul (hq.pow 2))).congr_deriv
  simp only [Pi.pow_apply, Pi.mul_apply]
  have h := allEnergy_form_identities (a t) (v t) C K lam E hC hF
  dsimp only at h
  linear_combination (r t)^2*h.1+2*q t*r t*h.2.1+(q t)^2*h.2.2

/-- Global conservation, including turning points and zeros of the scale factor. -/
theorem allEnergyInvariant_constant (a v q r : ℝ → ℝ) (C K lam E s t : ℝ)
    (hC : C≠0) (hF : ∀ x, (v x)^2=C-K*(a x)^2-lam*(a x)^4)
    (ha : ∀ x, HasDerivAt a (v x) x) (hv : ∀ x, HasDerivAt v (-K*a x-2*lam*(a x)^3) x)
    (hq : ∀ x, HasDerivAt q (allEnergyF (a x) (v x) C K E*q x+(a x)^2*r x) x)
    (hr : ∀ x, HasDerivAt r (-allEnergyB (a x) (v x) C K lam E*q x-allEnergyF (a x) (v x) C K E*r x) x) :
    allEnergyInvariant (a s) (v s) C K lam E (q s) (r s)=
    allEnergyInvariant (a t) (v t) C K lam E (q t) (r t) := by
  have h (x : ℝ) := allEnergyInvariant_deriv a v q r C K lam E x hC (hF x) (ha x) (hv x) (hq x) (hr x)
  exact is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt) (fun x => (h x).deriv) s t

/-- At a zero the form is diagonal with entries N/C and C. -/
theorem allEnergyInvariant_at_zero (v C K lam E q r : ℝ) (hC : C≠0) (hv : v^2=C) :
    allEnergyInvariant 0 v C K lam E q r=C*r^2+phaseSq C K lam E/C*q^2 := by
  unfold allEnergyInvariant ampSq allEnergyL allEnergyQ allEnergyQ0 phaseSq
  rw [hv]
  simp
  field_simp [hC]
  exact Or.inl (by ring)

/-- Negative E has a strictly negative scalar spectral determinant. -/
theorem scalar_negative_discriminant (C K lam E : ℝ) (hC : 0<C) (hl : 0<lam) (hE : E<0) :
    phaseSq C K lam E<0 := by
  unfold phaseSq
  exact mul_neg_of_neg_of_pos hE (by nlinarith [sq_nonneg (E-K),mul_pos hC hl])

/-- Algebra of an orientation-preserving Lorentz matrix. Trace magnitude
    cannot be below two, and a repeated eigenvalue gives a scalar matrix. -/
theorem negative_minkowski_trace (a b c d : ℝ) (h1 : a^2-c^2=1)
    (h2 : d^2-b^2=1) (hdet : a*d-b*c=1) :
    a=d ∧ b=c ∧ 4≤(a+d)^2 ∧ ((a+d)^2=4 → b=0 ∧ c=0) := by
  have hcross2 : (a*b-c*d)^2=0 := by
    calc
      (a*b-c*d)^2=(a*d-b*c)^2-(a^2-c^2)*(d^2-b^2) := by ring
      _=0 := by rw [hdet,h1,h2]; norm_num
  have hcross : a*b-c*d=0 := sq_eq_zero_iff.mp hcross2
  have had : a=d := by linear_combination d*h1-c*hcross-a*hdet
  have hbc : b=c := by linear_combination -b*h1+a*hcross+c*hdet
  have ht : 4≤(a+d)^2 := by rw [← had]; nlinarith [sq_nonneg c]
  refine ⟨had,hbc,ht,?_⟩
  intro hh
  rw [← had] at hh
  have hc2 : c^2=0 := by nlinarith
  have hc := sq_eq_zero_iff.mp hc2
  exact ⟨hbc.trans hc,hc⟩

end LemScalar

#print axioms LemScalar.allEnergy_form_det
#print axioms LemScalar.allEnergy_form_identities
#print axioms LemScalar.allEnergyL_deriv
#print axioms LemScalar.allEnergyQ_deriv
#print axioms LemScalar.allEnergyInvariant_deriv
#print axioms LemScalar.allEnergyInvariant_constant
#print axioms LemScalar.allEnergyInvariant_at_zero
#print axioms LemScalar.scalar_negative_discriminant
#print axioms LemScalar.negative_minkowski_trace
namespace LemScalar
open MeasureTheory

noncomputable def zeroScalarPrimitive (a : ℝ → ℝ) (K lam M t : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..t, zeroScalarG (a x) K lam M

/-- Construction of the primitive required by the homogeneous-mode solution. -/
theorem zeroScalarPrimitive_deriv (a v : ℝ → ℝ) (C K lam M t : ℝ)
    (hC : 0<C) (hl : 0<lam) (hM : 0<M) (hF : C=M*(K+lam*M))
    (ha : ∀ x, HasDerivAt a (v x) x) :
    HasDerivAt (zeroScalarPrimitive a K lam M) (zeroScalarG (a t) K lam M) t := by
  have hc : Continuous (fun x => zeroScalarG (a x) K lam M) :=
    continuous_iff_continuousAt.2 (fun x =>
      let h := zeroScalar_denominators (a x) C K lam M hC hl hM hF
      (zeroScalarG_deriv a v K lam M x (ne_of_gt h.1) (ne_of_gt h.2) (ha x)).continuousAt)
  exact (intervalIntegral.integral_hasStrictDerivAt_right
    (hc.intervalIntegrable (μ := volume) 0 t) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).hasDerivAt

/-- The homogeneous-mode primitive acquires an exact additive period. -/
theorem zeroScalarPrimitive_period (a v : ℝ → ℝ) (C K lam M L t : ℝ)
    (hC : 0<C) (hl : 0<lam) (hM : 0<M) (hF : C=M*(K+lam*M))
    (ha : ∀ x, HasDerivAt a (v x) x) (hap : ∀ x, a (x+L) = -a x) :
    zeroScalarPrimitive a K lam M (t+L)=zeroScalarPrimitive a K lam M t+zeroScalarPrimitive a K lam M L := by
  let I := zeroScalarPrimitive a K lam M
  have hi (x : ℝ) := zeroScalarPrimitive_deriv a v C K lam M x hC hl hM hF ha
  have hd (x : ℝ) : HasDerivAt (fun y => I (y+L)-I y) 0 x := by
    have hh := ((hi (x+L)).comp x ((hasDerivAt_id x).add_const L)).sub (hi x)
    apply hh.congr_deriv
    simp [zeroScalarG,hap x]
  have hc := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) t 0
  have h0 : I 0=0 := by simp [I,zeroScalarPrimitive]
  change I (t+L)=I t+I L
  change I (t+L)-I t=I (0+L)-I 0 at hc
  rw [zero_add,h0,sub_zero] at hc
  linarith

/-- The two homogeneous scalar solutions have a triangular period update.
    The secular coefficient is the actual integral, not a stipulated multiplier. -/
theorem zeroScalar_basis_period (a v : ℝ → ℝ) (C K lam M L t : ℝ)
    (hC : 0<C) (hl : 0<lam) (hM : 0<M) (hF : C=M*(K+lam*M))
    (ha : ∀ x, HasDerivAt a (v x) x) (hap : ∀ x, a (x+L) = -a x) :
    let I := zeroScalarPrimitive a K lam M
    let u1 := fun x => v x/a x
    let u2 := fun x => 1/(K+2*lam*M)+u1 x*I x
    u1 (t+L)=u1 t ∧ u2 (t+L)=u2 t+I L*u1 t := by
  dsimp only
  have hvp := background_velocity_flip a v L t ha hap
  rw [hvp,hap t,zeroScalarPrimitive_period a v C K lam M L t hC hl hM hF ha hap]
  simp only [neg_div_neg_eq]
  constructor
  · trivial
  · ring

end LemScalar

#print axioms LemScalar.zeroScalarPrimitive_deriv
#print axioms LemScalar.zeroScalarPrimitive_period
#print axioms LemScalar.zeroScalar_basis_period


/-! ## F/G1: explicit nonsingular real Bloch bases.
The following construction is independent of the Hermite and interval-comparison
approaches. S>0 and C=S*(lam*S-K-h²) parametrize the negative scalar spectral
parameter -h² and the tensor spectral parameter K+C/S. The same real primitive
appears in both sectors. No division by the vanishing amplitude D occurs. -/
namespace LemScalar
open MeasureTheory

noncomputable def blochKernel (a S : ℝ) : ℝ := a^2/(a^2+S)
noncomputable def blochPrimitive (a : ℝ → ℝ) (S t : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..t, blochKernel (a x) S

/-- The positive root provides the parameter for every negative energy. -/
theorem bloch_parameter_exists (C K lam h : ℝ) (hC : 0<C) (hl : 0<lam) :
    ∃ S : ℝ, 0<S ∧ C=S*(lam*S-K-h^2) := by
  let d := Real.sqrt ((K+h^2)^2+4*C*lam)
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hd2 : d^2=(K+h^2)^2+4*C*lam := Real.sq_sqrt (by positivity)
  have hd : K+h^2+d>0 := by
    by_contra! hh
    have hn : d ≤ -(K+h^2) := by linarith
    have hnn : 0 ≤ -(K+h^2) := le_trans hd0 hn
    have hsq := mul_le_mul hn hn hd0 hnn
    nlinarith [mul_pos hC hl]
  refine ⟨(K+h^2+d)/(2*lam),div_pos hd (by positivity),?_⟩
  have heq : lam*((K+h^2+d)/(2*lam))=(K+h^2+d)/2 := by
    field_simp [ne_of_gt hl]
  rw [heq]
  calc
    C = (d^2-(K+h^2)^2)/(4*lam) := by rw [hd2]; field_simp [ne_of_gt hl]; ring
    _ = _ := by field_simp [ne_of_gt hl]; ring

/-- The tensor parameter has a positive real Bloch rate throughout the open gap. -/
theorem bloch_tensor_parameter (C K lam M T : ℝ) (hC : 0<C) (hl : 0<lam)
    (hM : 0<M) (hF : C=M*(K+lam*M)) (hlo : K<T) (hhi : T<K+lam*M)
    (hK : 0≤K) :
    ∃ S h : ℝ, 0<S ∧ 0<h ∧ C=S*(lam*S-K-h^2) ∧ T=K+C/S := by
  let R := (T-K)/lam
  have hR : 0<R := div_pos (sub_pos.mpr hlo) hl
  have hRM : R<M := (div_lt_iff₀ hl).2 (by linarith)
  let S := C/(lam*R)
  have hS : 0<S := div_pos hC (mul_pos hl hR)
  have hf : C-K*R-lam*R^2=(M-R)*(K+lam*(M+R)) := by rw [hF]; ring
  have hx : 0<C-K*R-lam*R^2 := by
    rw [hf]
    exact mul_pos (sub_pos.mpr hRM) (by positivity)
  let h := Real.sqrt ((C-K*R-lam*R^2)/R)
  have hh : 0<h := Real.sqrt_pos.2 (div_pos hx hR)
  have hh2 : h^2=(C-K*R-lam*R^2)/R := Real.sq_sqrt (div_pos hx hR).le
  have hTR : T=K+lam*R := by dsimp [R]; field_simp [ne_of_gt hl]; ring
  have hSR : C/S=lam*R := by dsimp [S]; field_simp [ne_of_gt hC,ne_of_gt hl,ne_of_gt hR]
  refine ⟨S,h,hS,hh,?_,by rw [hSR]; exact hTR⟩
  rw [hh2]
  dsimp [S]
  field_simp [ne_of_gt hl,ne_of_gt hR]
  ring

/-- A continuous, globally regular phase integrand. -/
theorem blochKernel_continuous (a : ℝ → ℝ) (S : ℝ) (hS : 0<S) (ha : Continuous a) :
    Continuous (fun x => blochKernel (a x) S) := by
  unfold blochKernel
  exact (ha.pow 2).div ((ha.pow 2).add continuous_const) (fun x => ne_of_gt (by positivity))

/-- Construct the primitive rather than assuming its existence. -/
theorem blochPrimitive_deriv (a : ℝ → ℝ) (S t : ℝ) (hS : 0<S) (ha : Continuous a) :
    HasDerivAt (blochPrimitive a S) (blochKernel (a t) S) t := by
  have hc := blochKernel_continuous a S hS ha
  exact (intervalIntegral.integral_hasStrictDerivAt_right
    (hc.intervalIntegrable (μ := volume) 0 t) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).hasDerivAt

/-- Translation formula for the actual integral. -/
theorem blochPrimitive_period (a : ℝ → ℝ) (S L t : ℝ) (hS : 0<S) (ha : Continuous a)
    (hap : ∀ x, a (x+L) = -a x) :
    blochPrimitive a S (t+L)=blochPrimitive a S t+blochPrimitive a S L := by
  let P := blochPrimitive a S
  have hp (x : ℝ) := blochPrimitive_deriv a S x hS ha
  have hd (x : ℝ) : HasDerivAt (fun y => P (y+L)-P y) 0 x := by
    apply (((hp (x+L)).comp x ((hasDerivAt_id x).add_const L)).sub (hp x)).congr_deriv
    simp [blochKernel,hap x]
  have hc := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) t 0
  have h0 : P 0=0 := by simp [P,blochPrimitive]
  change P (t+L)-P t=P (0+L)-P 0 at hc
  rw [zero_add,h0,sub_zero] at hc
  change P (t+L)=P t+P L
  linarith

/-- Strict positivity of the tensor exponent on any nontrivial cycle. -/
theorem blochPrimitive_pos (a : ℝ → ℝ) (S L : ℝ) (hS : 0<S) (hL : 0<L)
    (ha : Continuous a) (hnz : ∃ t ∈ Set.Icc 0 L, a t≠0) : 0<blochPrimitive a S L := by
  unfold blochPrimitive
  apply intervalIntegral.integral_pos hL (blochKernel_continuous a S hS ha).continuousOn
  · intro x _
    unfold blochKernel
    positivity
  · rcases hnz with ⟨t,ht,ht0⟩
    refine ⟨t,ht,?_⟩
    unfold blochKernel
    exact div_pos (sq_pos_of_ne_zero ht0) (by positivity)

/-- Strict decrease of the normalized negative-scalar exponent with the root S. -/
theorem blochPrimitive_strict_decrease (a : ℝ → ℝ) (S1 S2 L : ℝ)
    (hS1 : 0<S1) (hS2 : S1<S2) (hL : 0<L) (ha : Continuous a)
    (hnz : ∃ t ∈ Set.Icc 0 L, a t≠0) :
    blochPrimitive a S2 L < blochPrimitive a S1 L := by
  have hS2' : 0<S2 := lt_trans hS1 hS2
  unfold blochPrimitive
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hL
    (blochKernel_continuous a S2 hS2' ha).continuousOn
    (blochKernel_continuous a S1 hS1 ha).continuousOn
  · intro x _
    unfold blochKernel
    apply (div_le_div_iff₀ (by positivity : 0<(a x)^2+S2) (by positivity : 0<(a x)^2+S1)).2
    nlinarith [mul_nonneg (sq_nonneg (a x)) (sub_nonneg.mpr hS2.le)]
  · rcases hnz with ⟨t,ht,ht0⟩
    refine ⟨t,ht,?_⟩
    unfold blochKernel
    apply (div_lt_div_iff₀ (by positivity : 0<(a t)^2+S2) (by positivity : 0<(a t)^2+S1)).2
    nlinarith [mul_pos (sq_pos_of_ne_zero ht0) (sub_pos.mpr hS2)]

/-- The root S is strictly increasing in h² (h positive). -/
theorem bloch_parameter_order (C K lam h1 h2 S1 S2 : ℝ) (hC : 0<C) (hl : 0<lam)
    (hS1 : 0<S1) (hS2 : 0<S2) (hh1 : 0<h1) (hh2 : h1<h2)
    (hr1 : C=S1*(lam*S1-K-h1^2)) (hr2 : C=S2*(lam*S2-K-h2^2)) : S1<S2 := by
  -- The direct comparison avoids differentiating the root formula.
  have h1' : C/S1=lam*S1-K-h1^2 := (div_eq_iff (ne_of_gt hS1)).2 (by linarith [hr1])
  have h2' : C/S2=lam*S2-K-h2^2 := (div_eq_iff (ne_of_gt hS2)).2 (by linarith [hr2])
  by_contra! hh
  have hd : C/S1≤C/S2 := (div_le_div_iff₀ hS1 hS2).2 (mul_le_mul_of_nonneg_left hh hC.le)
  have hs : h1^2<h2^2 := by nlinarith [mul_pos (sub_pos.mpr hh2) (by linarith : 0<h1+h2)]
  rw [h1',h2'] at hd
  nlinarith [mul_nonneg hl.le (sub_nonneg.mpr hh)]

/-- At most one negative exceptional energy, characterized without zeta functions. -/
theorem negative_exception_unique (a : ℝ → ℝ) (C K lam h1 h2 S1 S2 L : ℝ)
    (hC : 0<C) (hl : 0<lam) (hS1 : 0<S1) (hS2 : 0<S2)
    (hh1 : 0<h1) (hh2 : h1<h2) (hL : 0<L) (ha : Continuous a)
    (hnz : ∃ t ∈ Set.Icc 0 L, a t≠0)
    (hr1 : C=S1*(lam*S1-K-h1^2)) (hr2 : C=S2*(lam*S2-K-h2^2))
    (he1 : 2*blochPrimitive a S1 L-L=0) : 2*blochPrimitive a S2 L-L<0 := by
  have hs := bloch_parameter_order C K lam h1 h2 S1 S2 hC hl hS1 hS2 hh1 hh2 hr1 hr2
  have hp := blochPrimitive_strict_decrease a S1 S2 L hS1 hs hL ha hnz
  linarith

noncomputable def scalarBlochRate (a h S : ℝ) : ℝ := h*((a^2-S)/(a^2+S))
noncomputable def scalarBlochRFactor (a v C K lam h S : ℝ) : ℝ :=
  a*(-2*lam+(-h^2-K)*(K+lam*a^2)/C)-(-h^2-K)*h*v/C+2*h*((v+h*a)/(a^2+S))
noncomputable def scalarBlochRJet (a v C K lam h S : ℝ) : ℝ :=
  v*(-2*lam+(-h^2-K)*(K+lam*a^2)/C)+a*((-h^2-K)*(2*lam*a*v)/C)
  -(-h^2-K)*h*(-K*a-2*lam*a^3)/C+
  2*h*((((-K*a-2*lam*a^3)+h*v)*(a^2+S)-(v+h*a)*(2*a*v))/(a^2+S)^2)

/-- Actual derivative of the globally nonsingular scalar prefactor. -/
theorem scalarBlochRFactor_deriv (a v : ℝ → ℝ) (C K lam h S t : ℝ) (hS : 0<S)
    (ha : HasDerivAt a (v t) t) (hv : HasDerivAt v (-K*a t-2*lam*(a t)^3) t) :
    HasDerivAt (fun x => scalarBlochRFactor (a x) (v x) C K lam h S)
      (scalarBlochRJet (a t) (v t) C K lam h S) t := by
  have hb : HasDerivAt (fun x => -2*lam+(-h^2-K)*(K+lam*(a x)^2)/C)
      ((-h^2-K)*(2*lam*a t*v t)/C) t := by
    have hh := (((((ha.pow 2).const_mul lam).const_add K).const_mul (-h^2-K)).div_const C).const_add (-2*lam)
    exact hh.congr_deriv (by ring)
  have hn : HasDerivAt (fun x => v x+h*a x) (-K*a t-2*lam*(a t)^3+h*v t) t := hv.add (ha.const_mul h)
  have hd : HasDerivAt (fun x => (a x)^2+S) (2*a t*v t) t := ((ha.pow 2).add_const S).congr_deriv (by ring)
  have hden : (a t)^2+S≠0 := ne_of_gt (by positivity)
  unfold scalarBlochRFactor scalarBlochRJet
  exact (((ha.mul hb).sub ((hv.const_mul ((-h^2-K)*h)).div_const C)).add
    ((hn.div hd hden).const_mul (2*h))).congr_deriv (by ring)

set_option maxHeartbeats 4000000 in
/-- Polynomial certificates for the actual regular scalar Bloch equation. -/
theorem scalarBloch_equations (a v C K lam h S : ℝ) (hC : C≠0) (hS : 0<S)
    (hF : v^2=C-K*a^2-lam*a^4) (hr : C=S*(lam*S-K-h^2)) :
    let q := v+h*a
    let r := scalarBlochRFactor a v C K lam h S
    let f := allEnergyF a v C K (-h^2)
    let b := allEnergyB a v C K lam (-h^2);
    (-K*a-2*lam*a^3+h*v+scalarBlochRate a h S*q=f*q+a^2*r) ∧
    (scalarBlochRJet a v C K lam h S+scalarBlochRate a h S*r= -b*q-f*r) := by
  dsimp only
  have hden : a^2+S≠0 := ne_of_gt (by positivity)
  have hf0 : v^2-C+K*a^2+lam*a^4=0 := by linarith
  have hr0 : C-S*(lam*S-K-h^2)=0 := sub_eq_zero.mpr hr
  constructor
  · apply sub_eq_zero.mp
    calc
      _ = (a*(K+h^2)/C)*(v^2-C+K*a^2+lam*a^4) := by
        unfold scalarBlochRate scalarBlochRFactor allEnergyF
        field_simp [hC,hden]
        ring
      _ = 0 := by rw [hf0,mul_zero]
  · apply sub_eq_zero.mp
    calc
      _ = ((K+h^2)^2*v/C^2-2*a*h*(2*C+(K+h^2)*(S+a^2))/(C*(S+a^2)^2))*(v^2-C+K*a^2+lam*a^4)
          -4*a*h/(S+a^2)^2*(C-S*(lam*S-K-h^2)) := by
        unfold scalarBlochRJet scalarBlochRate scalarBlochRFactor allEnergyB allEnergyF
        have hd' : S+a^2≠0 := ne_of_gt (by positivity)
        field_simp [hC,hden,hd']
        ring
      _ = 0 := by rw [hf0,hr0]; ring

noncomputable def scalarBlochQ (a v : ℝ → ℝ) (h S t : ℝ) : ℝ :=
  Real.exp (h*(2*blochPrimitive a S t-t))*(v t+h*a t)
noncomputable def scalarBlochR (a v : ℝ → ℝ) (C K lam h S t : ℝ) : ℝ :=
  Real.exp (h*(2*blochPrimitive a S t-t))*scalarBlochRFactor (a t) (v t) C K lam h S

/-- The explicit negative-energy solutions solve the regular equations at every
    time, including all zeros of a and D. h is signed; use h and -h for the pair. -/
theorem scalarBloch_regular_jet (a v : ℝ → ℝ) (C K lam h S t : ℝ)
    (hC : C≠0) (hS : 0<S) (hr : C=S*(lam*S-K-h^2))
    (hF : (v t)^2=C-K*(a t)^2-lam*(a t)^4) (hca : Continuous a)
    (ha : HasDerivAt a (v t) t) (hv : HasDerivAt v (-K*a t-2*lam*(a t)^3) t) :
    let q := scalarBlochQ a v h S
    let r := scalarBlochR a v C K lam h S
    let f := allEnergyF (a t) (v t) C K (-h^2)
    let b := allEnergyB (a t) (v t) C K lam (-h^2)
    HasDerivAt q (f*q t+(a t)^2*r t) t ∧ HasDerivAt r (-b*q t-f*r t) t := by
  dsimp only
  let Z := fun x => Real.exp (h*(2*blochPrimitive a S x-x))
  have hz : HasDerivAt Z (Z t*scalarBlochRate (a t) h S) t := by
    have hh := ((((blochPrimitive_deriv a S t hS hca).const_mul 2).sub (hasDerivAt_id t)).const_mul h).exp
    apply hh.congr_deriv
    change Real.exp (h*(2*blochPrimitive a S t-t))*(h*(2*blochKernel (a t) S-1))=Z t*scalarBlochRate (a t) h S
    dsimp [Z]
    unfold blochKernel scalarBlochRate
    have hd : (a t)^2+S≠0 := ne_of_gt (by positivity)
    field_simp [hd]
    ring
  have hq := hv.add (ha.const_mul h)
  have hR := scalarBlochRFactor_deriv a v C K lam h S t hS ha hv
  have he := scalarBloch_equations (a t) (v t) C K lam h S hC hS hF hr
  dsimp only at he
  constructor
  · unfold scalarBlochQ scalarBlochR
    apply (hz.mul hq).congr_deriv
    change Z t*scalarBlochRate (a t) h S*(v t+h*a t)+Z t*(-K*a t-2*lam*(a t)^3+h*v t)=_
    change _ = allEnergyF (a t) (v t) C K (-h^2)*(Z t*(v t+h*a t))+(a t)^2*(Z t*scalarBlochRFactor (a t) (v t) C K lam h S)
    linear_combination Z t*he.1
  · unfold scalarBlochQ scalarBlochR
    apply (hz.mul hR).congr_deriv
    change Z t*scalarBlochRate (a t) h S*scalarBlochRFactor (a t) (v t) C K lam h S+Z t*scalarBlochRJet (a t) (v t) C K lam h S = _
    change _ = -allEnergyB (a t) (v t) C K lam (-h^2)*(Z t*(v t+h*a t))-allEnergyF (a t) (v t) C K (-h^2)*(Z t*scalarBlochRFactor (a t) (v t) C K lam h S)
    linear_combination Z t*he.2

/-- Initial determinant of the two actual regular scalar solutions. -/
theorem scalarBloch_wronskian_zero (a v : ℝ → ℝ) (C K lam h S : ℝ)
    (hC : C≠0) (hS : 0<S) (ha0 : a 0=0) (hv0 : (v 0)^2=C)
    (hr : C=S*(lam*S-K-h^2)) :
    scalarBlochQ a v h S 0*scalarBlochR a v C K lam (-h) S 0-
      scalarBlochR a v C K lam h S 0*scalarBlochQ a v (-h) S 0= -2*h*(C/S+lam*S) := by
  have hj : C/S=lam*S-K-h^2 := (div_eq_iff (ne_of_gt hS)).2 (by rw [hr]; ring)
  unfold scalarBlochQ scalarBlochR scalarBlochRFactor blochPrimitive
  rw [ha0]
  simp
  calc
    _ = 2*h*((-h^2-K)*((v 0)^2/C)-2*((v 0)^2/S)) := by ring
    _ = _ := by rw [hv0,div_self hC,hj]; ring

/-- The scalar multiplier is positive: the sign of a cancels that of v+h*a. -/
theorem scalarBloch_period (a v : ℝ → ℝ) (h S L t : ℝ) (hS : 0<S)
    (ha : ∀ x, HasDerivAt a (v x) x) (hap : ∀ x, a (x+L) = -a x) :
    scalarBlochQ a v h S (t+L)/a (t+L) =
      Real.exp (h*(2*blochPrimitive a S L-L))*(scalarBlochQ a v h S t/a t) := by
  have hca : Continuous a := continuous_iff_continuousAt.2 (fun x => (ha x).continuousAt)
  have hvp := background_velocity_flip a v L t ha hap
  unfold scalarBlochQ
  rw [hvp,hap t,blochPrimitive_period a S L t hS hca hap]
  have he : h*(2*(blochPrimitive a S t+blochPrimitive a S L)-(t+L)) =
      h*(2*blochPrimitive a S L-L)+h*(2*blochPrimitive a S t-t) := by ring
  rw [he,Real.exp_add]
  rw [show -v t+h*(-a t)=-(v t+h*a t) by ring]
  have hneg (x y : ℝ) : (-x) / (-y) = x / y := by simp
  rw [mul_neg, hneg]
  ring

noncomputable def tensorBlochRate (a v h S : ℝ) : ℝ := (h*a^2-a*v)/(a^2+S)
noncomputable def tensorBlochRateJet (a v K lam h S : ℝ) : ℝ :=
  ((2*h*a*v-(v^2+a*(-K*a-2*lam*a^3)))*(a^2+S)-(h*a^2-a*v)*(2*a*v))/(a^2+S)^2
noncomputable def tensorBlochWFactor (a v K lam h S : ℝ) : ℝ :=
  -K*a-2*lam*a^3+h*v+tensorBlochRate a v h S*(v+h*a)
noncomputable def tensorBlochWJet (a v K lam h S : ℝ) : ℝ :=
  -(K+6*lam*a^2)*v+h*(-K*a-2*lam*a^3)+tensorBlochRateJet a v K lam h S*(v+h*a)+
    tensorBlochRate a v h S*(-K*a-2*lam*a^3+h*v)

/-- Derivative of the nonsingular tensor jet factor. -/
theorem tensorBlochWFactor_deriv (a v : ℝ → ℝ) (K lam h S t : ℝ) (hS : 0<S)
    (ha : HasDerivAt a (v t) t) (hv : HasDerivAt v (-K*a t-2*lam*(a t)^3) t) :
    HasDerivAt (fun x => tensorBlochWFactor (a x) (v x) K lam h S)
      (tensorBlochWJet (a t) (v t) K lam h S) t := by
  have hacc : HasDerivAt (fun x => -K*a x-2*lam*(a x)^3) (-(K+6*lam*(a t)^2)*v t) t := by
    exact ((ha.const_mul (-K)).sub ((ha.pow 3).const_mul (2*lam))).congr_deriv (by ring)
  have hq := hv.add (ha.const_mul h)
  have hn : HasDerivAt (fun x => h*(a x)^2-a x*v x)
      (2*h*a t*v t-((v t)^2+a t*(-K*a t-2*lam*(a t)^3))) t := by
    exact (((ha.pow 2).const_mul h).sub (ha.mul hv)).congr_deriv (by ring)
  have hd : HasDerivAt (fun x => (a x)^2+S) (2*a t*v t) t := ((ha.pow 2).add_const S).congr_deriv (by ring)
  have hden : (a t)^2+S≠0 := ne_of_gt (by positivity)
  have hm : HasDerivAt (fun x => tensorBlochRate (a x) (v x) h S)
      (tensorBlochRateJet (a t) (v t) K lam h S) t := hn.div hd hden
  unfold tensorBlochWFactor tensorBlochWJet
  exact ((hacc.add (hv.const_mul h)).add (hm.mul hq)).congr_deriv (by simp only [Pi.add_apply]; ring)

set_option maxHeartbeats 4000000 in
/-- Exact tensor differential identity; certificate uses only the two background equations. -/
theorem tensorBloch_equation (a v C K lam h S : ℝ) (hS : 0<S)
    (hF : v^2=C-K*a^2-lam*a^4) (hr : C=S*(lam*S-K-h^2)) :
    tensorBlochWJet a v K lam h S+tensorBlochRate a v h S*tensorBlochWFactor a v K lam h S =
      tensorV a lam (K+C/S)*(v+h*a) := by
  have hd : a^2+S≠0 := ne_of_gt (by positivity)
  have hd' : S+a^2≠0 := ne_of_gt (by positivity)
  have hf0 : v^2-C+K*a^2+lam*a^4=0 := by linarith
  have hr0 : C-S*(lam*S-K-h^2)=0 := sub_eq_zero.mpr hr
  apply sub_eq_zero.mp
  calc
    _ = (-S*a*h-S*v-2*a^3*h+2*a^2*v)/(S+a^2)^2*(v^2-C+K*a^2+lam*a^4)+
      a^2*(4*S*v+a^3*h+a^2*v)/(S*(S+a^2)^2)*(C-S*(lam*S-K-h^2)) := by
      unfold tensorBlochWJet tensorBlochWFactor tensorBlochRate tensorBlochRateJet tensorV
      field_simp [hd,hd',ne_of_gt hS]
      ring
    _ = 0 := by rw [hf0,hr0]; ring

noncomputable def tensorBlochScale (a : ℝ → ℝ) (h S t : ℝ) : ℝ :=
  Real.exp (h*blochPrimitive a S t)/Real.sqrt ((a t)^2+S)
noncomputable def tensorBlochY (a v : ℝ → ℝ) (h S t : ℝ) : ℝ :=
  tensorBlochScale a h S t*(v t+h*a t)
noncomputable def tensorBlochW (a v : ℝ → ℝ) (K lam h S t : ℝ) : ℝ :=
  tensorBlochScale a h S t*tensorBlochWFactor (a t) (v t) K lam h S

/-- The scale's logarithmic derivative is regular throughout the cycle. -/
theorem tensorBlochScale_deriv (a v : ℝ → ℝ) (h S t : ℝ) (hS : 0<S)
    (hca : Continuous a) (ha : HasDerivAt a (v t) t) :
    HasDerivAt (tensorBlochScale a h S) (tensorBlochScale a h S t*tensorBlochRate (a t) (v t) h S) t := by
  have hd : HasDerivAt (fun x => (a x)^2+S) (2*a t*v t) t := ((ha.pow 2).add_const S).congr_deriv (by ring)
  have hp : 0<(a t)^2+S := by positivity
  have hr0 : Real.sqrt ((a t)^2+S)≠0 := ne_of_gt (Real.sqrt_pos.2 hp)
  have hr2 := Real.sq_sqrt hp.le
  have he := ((blochPrimitive_deriv a S t hS hca).const_mul h).exp
  unfold tensorBlochScale
  apply (he.div (hd.sqrt (ne_of_gt hp)) hr0).congr_deriv
  unfold blochKernel tensorBlochRate
  generalize hR : Real.sqrt ((a t)^2+S)=R at hr0 hr2 ⊢
  rw [← hr2]
  field_simp [hr0]

/-- Actual tensor Bloch solution, valid even at the zeros of D_T. -/
theorem tensorBloch_jet (a v : ℝ → ℝ) (C K lam h S t : ℝ) (hS : 0<S)
    (hr : C=S*(lam*S-K-h^2)) (hF : (v t)^2=C-K*(a t)^2-lam*(a t)^4)
    (hca : Continuous a) (ha : HasDerivAt a (v t) t) (hv : HasDerivAt v (-K*a t-2*lam*(a t)^3) t) :
    HasDerivAt (tensorBlochY a v h S) (tensorBlochW a v K lam h S t) t ∧
    HasDerivAt (tensorBlochW a v K lam h S) (tensorV (a t) lam (K+C/S)*tensorBlochY a v h S t) t := by
  have hs := tensorBlochScale_deriv a v h S t hS hca ha
  have hq := hv.add (ha.const_mul h)
  have hw := tensorBlochWFactor_deriv a v K lam h S t hS ha hv
  constructor
  · unfold tensorBlochY tensorBlochW tensorBlochWFactor
    exact (hs.mul hq).congr_deriv (by simp only [Pi.add_apply]; ring)
  · unfold tensorBlochY tensorBlochW
    apply (hs.mul hw).congr_deriv
    have hh := tensorBloch_equation (a t) (v t) C K lam h S hS hF hr
    change tensorBlochScale a h S t*tensorBlochRate (a t) (v t) h S*tensorBlochWFactor (a t) (v t) K lam h S+
      tensorBlochScale a h S t*tensorBlochWJet (a t) (v t) K lam h S = _
    linear_combination tensorBlochScale a h S t*hh

/-- The Bloch multiplier in the tensor gap is negative with modulus >1 for h>0. -/
theorem tensorBloch_period (a v : ℝ → ℝ) (h S L t : ℝ) (hS : 0<S)
    (ha : ∀ x, HasDerivAt a (v x) x) (hap : ∀ x, a (x+L) = -a x) :
    tensorBlochY a v h S (t+L)= -Real.exp (h*blochPrimitive a S L)*tensorBlochY a v h S t := by
  have hca : Continuous a := continuous_iff_continuousAt.2 (fun x => (ha x).continuousAt)
  have hvp := background_velocity_flip a v L t ha hap
  unfold tensorBlochY tensorBlochScale
  rw [hvp,hap t,blochPrimitive_period a S L t hS hca hap,neg_sq]
  have he : h*(blochPrimitive a S t+blochPrimitive a S L) =
      h*blochPrimitive a S t+h*blochPrimitive a S L := by ring
  rw [he, Real.exp_add]
  ring

/-- Actual eigenmode at the lower tensor edge and its independent secular partner. -/
theorem tensor_lower_edge_pair (a v I : ℝ → ℝ) (K lam t : ℝ)
    (ha : HasDerivAt a (v t) t) (hv : HasDerivAt v (-K*a t-2*lam*(a t)^3) t)
    (hI : HasDerivAt I ((a t)^2) t) :
    let y := fun x => v x+lam*a x*I x
    let w := fun x => -K*a x-2*lam*(a x)^3+lam*(v x*I x+a x*(a x)^2)
    HasDerivAt y (w t) t ∧ HasDerivAt w (tensorV (a t) lam K*y t) t := by
  dsimp only
  have hacc : HasDerivAt (fun x => -K*a x-2*lam*(a x)^3) (-(K+6*lam*(a t)^2)*v t) t := by
    exact ((ha.const_mul (-K)).sub ((ha.pow 3).const_mul (2*lam))).congr_deriv (by ring)
  constructor
  · exact (hv.add ((ha.const_mul lam).mul hI)).congr_deriv (by ring)
  · apply (hacc.add (((hv.mul hI).add (ha.mul (ha.pow 2))).const_mul lam)).congr_deriv
    simp only [Pi.pow_apply]
    unfold tensorV
    ring

/-- Genuine iterate theorem, not just the trace of a stipulated matrix. -/
theorem bloch_iterates (y : ℝ → ℝ) (L m t : ℝ) (hp : ∀ x, y (x+L)=m*y x) :
    ∀ n : ℕ, y (t+(n:ℝ)*L)=m^n*y t := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,show t+((n:ℝ)+1)*L=t+(n:ℝ)*L+L by ring,hp,ih,pow_succ]
    ring

/-- A conserved nonzero determinant gives the full global solution-space representation. -/
theorem allEnergy_basis_spans (a f b q r q1 r1 q2 r2 : ℝ → ℝ) (s t : ℝ)
    (hq : ∀ x, HasDerivAt q (f x*q x+(a x)^2*r x) x)
    (hr : ∀ x, HasDerivAt r (-b x*q x-f x*r x) x)
    (hq1 : ∀ x, HasDerivAt q1 (f x*q1 x+(a x)^2*r1 x) x)
    (hr1 : ∀ x, HasDerivAt r1 (-b x*q1 x-f x*r1 x) x)
    (hq2 : ∀ x, HasDerivAt q2 (f x*q2 x+(a x)^2*r2 x) x)
    (hr2 : ∀ x, HasDerivAt r2 (-b x*q2 x-f x*r2 x) x) :
    let d := q1 s*r2 s-r1 s*q2 s
    let A := q s*r2 s-r s*q2 s
    let B := q1 s*r s-r1 s*q s
    q t*d=A*q1 t+B*q2 t ∧ r t*d=A*r1 t+B*r2 t := by
  dsimp only
  have hd := allEnergy_wronskian_constant a f b q1 r1 q2 r2 s t hq1 hr1 hq2 hr2
  have hA := allEnergy_wronskian_constant a f b q r q2 r2 s t hq hr hq2 hr2
  have hB := allEnergy_wronskian_constant a f b q1 r1 q r s t hq1 hr1 hq hr
  rw [hd,hA,hB]
  constructor <;> ring

end LemScalar


/-! ## Closure of the background construction by a global phase inverse.
The positive turning amplitude and anti-periodicity are constructed, rather
than imposed, using a strictly increasing quadrature with a uniform lower slope. -/
namespace LemScalar
open MeasureTheory Filter Topology

/-- A differentiable real clock with a uniformly positive derivative admits a
    continuous, differentiable inverse on the entire real line. -/
theorem clock_global_inverse (F g : ℝ → ℝ) (lowerBound : ℝ) (hm : 0 < lowerBound)
    (hF : ∀ x, HasDerivAt F (g x) x) (hg : ∀ x, lowerBound ≤ g x) (h0 : F 0=0) :
    ∃ θ : ℝ → ℝ, (∀ t, F (θ t)=t) ∧ (∀ x, θ (F x)=x) ∧ StrictMono θ ∧
      (∀ t, HasDerivAt θ ((g (θ t))⁻¹) t) := by
  have hmono : StrictMono F := strictMono_of_deriv_pos (fun x => by rw [(hF x).deriv]; exact lt_of_lt_of_le hm (hg x))
  have hlin : Monotone (fun x => F x-lowerBound*x) := by
    have hd (x : ℝ) : HasDerivAt (fun t => F t-lowerBound*t) (g x-lowerBound) x :=
      ((hF x).sub ((hasDerivAt_id x).const_mul lowerBound)).congr_deriv (by ring)
    exact monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt)
      (fun x => by rw [(hd x).deriv]; exact sub_nonneg.mpr (hg x))
  have hcont : Continuous F := continuous_iff_continuousAt.2 (fun x => (hF x).continuousAt)
  have hsurj : Function.Surjective F := by
    intro y
    let R := |y|/lowerBound+1
    have hR : 0<R := by dsimp [R]; positivity
    have hRm : lowerBound*R=|y|+lowerBound := by
      dsimp [R]
      calc
        lowerBound * (|y| / lowerBound + 1) = (|y| / lowerBound) * lowerBound + lowerBound := by ring
        _ = |y| + lowerBound := by rw [div_mul_cancel₀ _ (ne_of_gt hm)]
    have hhi := hlin (show (0:ℝ)≤R from hR.le)
    have hlo := hlin (show -R≤(0:ℝ) by linarith)
    dsimp only at hhi hlo
    rw [h0] at hhi hlo
    have hy : y ∈ Set.Icc (F (-R)) (F R) := by
      constructor <;> linarith [le_abs_self y,neg_abs_le y]
    obtain ⟨x,_,hx⟩ := intermediate_value_Icc (show -R≤R by linarith) hcont.continuousOn hy
    exact ⟨x,hx⟩
  let e : ℝ ≃o ℝ :=
    { toEquiv := Equiv.ofBijective F ⟨hmono.injective, hsurj⟩
      map_rel_iff' := by
        intro x y
        exact hmono.le_iff_le }
  let θ : ℝ → ℝ := e.symm
  have hright (t : ℝ) : F (θ t)=t := e.apply_symm_apply t
  have hleft (x : ℝ) : θ (F x)=x := e.symm_apply_apply x
  have hc : Continuous θ := e.symm.continuous
  refine ⟨θ,hright,hleft,e.symm.strictMono,?_⟩
  intro t
  exact HasDerivAt.of_local_left_inverse hc.continuousAt (hF (θ t))
    (ne_of_gt (lt_of_lt_of_le hm (hg (θ t)))) (Eventually.of_forall hright)

noncomputable def phaseSpeed (K lam M x : ℝ) : ℝ :=
  Real.sqrt (K+lam*M*(1+(Real.sin x)^2))
noncomputable def phaseClock (K lam M x : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..x, (phaseSpeed K lam M t)⁻¹

/-- All parameters C>0, lam>0 and real curvature possess a positive turning amplitude. -/
theorem background_turning_amplitude (C K lam : ℝ) (hC : 0<C) (hl : 0<lam) :
    ∃ M : ℝ, 0<M ∧ C=M*(K+lam*M) := by
  obtain ⟨M,hM,h⟩ := bloch_parameter_exists C (-K) lam 0 hC hl
  refine ⟨M,hM,?_⟩
  calc C = M*(lam*M-(-K)-(0:ℝ)^2) := h
       _ = M*(K+lam*M) := by ring

/-- Actual background solution, with its real anti-period and positive half-cycle,
    for all curvatures. No existence, periodicity or turning-point hypothesis is assumed. -/
theorem background_periodic_exists (C K lam : ℝ) (hC : 0<C) (hl : 0<lam) :
    ∃ a v : ℝ → ℝ, ∃ M L : ℝ, 0<M ∧ 0<L ∧ C=M*(K+lam*M) ∧
      a 0=0 ∧ v 0=Real.sqrt C ∧
      (∀ t, HasDerivAt a (v t) t) ∧
      (∀ t, HasDerivAt v (-K*a t-2*lam*(a t)^3) t) ∧
      (∀ t, (v t)^2=C-K*(a t)^2-lam*(a t)^4) ∧
      (∀ t, a (t+L)= -a t) ∧
      (∀ t, (a t)^2≤M) ∧ (∀ t ∈ Set.Ioo 0 L, 0<a t) := by
  obtain ⟨M,hM,hrel⟩ := background_turning_amplitude C K lam hC hl
  have hbase : 0<K+lam*M := by
    by_contra! h
    have hn := mul_nonpos_of_nonneg_of_nonpos hM.le h
    linarith
  let A := Real.sqrt M
  have hA : 0<A := Real.sqrt_pos.2 hM
  have hA2 : A^2=M := Real.sq_sqrt hM.le
  let b := phaseSpeed K lam M
  let F := phaseClock K lam M
  have hrad (x : ℝ) : 0<K+lam*M*(1+(Real.sin x)^2) := by
    nlinarith [mul_nonneg (mul_nonneg hl.le hM.le) (sq_nonneg (Real.sin x))]
  have hb (x : ℝ) : 0<b x := Real.sqrt_pos.2 (hrad x)
  have hb2 (x : ℝ) : (b x)^2=K+lam*M*(1+(Real.sin x)^2) := Real.sq_sqrt (hrad x).le
  have hcB : Continuous b := by
    change Continuous (fun x : ℝ => Real.sqrt (K+lam*M*(1+(Real.sin x)^2)))
    fun_prop
  have hc : Continuous (fun x => (b x)⁻¹) := hcB.inv₀ (fun x => ne_of_gt (hb x))
  have hF (x : ℝ) : HasDerivAt F ((b x)⁻¹) x :=
    (intervalIntegral.integral_hasStrictDerivAt_right (hc.intervalIntegrable (μ := volume) 0 x)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).hasDerivAt
  have hF0 : F 0=0 := by simp [F,phaseClock]
  let B := Real.sqrt (K+2*lam*M)
  have hB0 : 0<K+2*lam*M := by nlinarith [mul_pos hl hM]
  have hB : 0<B := Real.sqrt_pos.2 hB0
  have hB2 : B^2=K+2*lam*M := Real.sq_sqrt hB0.le
  have hbB (x : ℝ) : b x≤B := by
    have hs : (Real.sin x)^2≤1 := by nlinarith [Real.sin_sq_add_cos_sq x,sq_nonneg (Real.cos x)]
    have hh : (b x)^2≤B^2 := by rw [hb2,hB2]; nlinarith [mul_nonneg (mul_nonneg hl.le hM.le) (sub_nonneg.mpr hs)]
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (add_pos (hb x) hB)]
  have hmin (x : ℝ) : B⁻¹ ≤ (b x)⁻¹ := (inv_le_inv₀ hB (hb x)).2 (hbB x)
  obtain ⟨θ,hright,hleft,hθmono,hθ'⟩ := clock_global_inverse F (fun x => (b x)⁻¹) B⁻¹ (inv_pos.mpr hB) hF hmin hF0
  have hθ (t : ℝ) : HasDerivAt θ (b (θ t)) t := by simpa using hθ' t
  let L := F Real.pi
  have hFmono : StrictMono F := strictMono_of_deriv_pos (fun x => by rw [(hF x).deriv]; exact inv_pos.mpr (hb x))
  have hL : 0<L := by have h := hFmono Real.pi_pos; rw [hF0] at h; exact h
  have hθ0 : θ 0=0 := calc
    θ 0 = θ (F 0) := congrArg θ hF0.symm
    _ = 0 := hleft 0
  have hθL : θ L=Real.pi := hleft Real.pi
  have hbp (x : ℝ) : b (x+Real.pi)=b x := by simp [b,phaseSpeed,Real.sin_add_pi]
  have hperiod (x : ℝ) : F (x+Real.pi)=F x+L := by
    have hd (t : ℝ) : HasDerivAt (fun y => F (y+Real.pi)-F y) 0 t := by
      apply (((hF (t+Real.pi)).comp t ((hasDerivAt_id t).add_const Real.pi)).sub (hF t)).congr_deriv
      simp [hbp]
    have hh := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) x 0
    change F (x+Real.pi)-F x=F (0+Real.pi)-F 0 at hh
    rw [zero_add,hF0,sub_zero] at hh
    change F (x+Real.pi)=F x+F Real.pi
    linarith
  have hθp (t : ℝ) : θ (t+L)=θ t+Real.pi := by
    apply hFmono.injective
    rw [hright,hperiod,hright]
  let a := fun t => A*Real.sin (θ t)
  let v := fun t => A*Real.cos (θ t)*b (θ t)
  have ha (t : ℝ) : HasDerivAt a (v t) t := by
    exact ((hθ t).sin.const_mul A).congr_deriv (by dsimp [v]; ring)
  have hv (t : ℝ) : HasDerivAt v (-K*a t-2*lam*(a t)^3) t := by
    have hrad' : HasDerivAt (fun t => K+lam*M*(1+(Real.sin (θ t))^2))
        (2*lam*M*Real.sin (θ t)*Real.cos (θ t)*b (θ t)) t := by
      have hh := ((((hθ t).sin.pow 2).const_add 1).const_mul (lam*M)).const_add K
      exact hh.congr_deriv (by ring)
    have hB' : HasDerivAt (fun t => b (θ t)) (lam*M*Real.sin (θ t)*Real.cos (θ t)) t := by
      apply (hrad'.sqrt (ne_of_gt (hrad (θ t)))).congr_deriv
      change _ / (2*b (θ t)) = _
      field_simp [ne_of_gt (hb (θ t))]
    apply (((hθ t).cos.const_mul A).mul hB').congr_deriv
    change A*(-Real.sin (θ t)*b (θ t))*b (θ t)+A*Real.cos (θ t)*(lam*M*Real.sin (θ t)*Real.cos (θ t)) = _
    dsimp [a]
    calc
      _ = -A*Real.sin (θ t)*(b (θ t))^2+A*lam*M*Real.sin (θ t)*(Real.cos (θ t))^2 := by ring
      _ = _ := by
        rw [hb2, ← hA2]
        have hs := Real.sin_sq_add_cos_sq (θ t)
        linear_combination (A^3*lam*Real.sin (θ t))*hs
  have hFried (t : ℝ) : (v t)^2=C-K*(a t)^2-lam*(a t)^4 := by
    have hc2 : (Real.cos (θ t))^2=1-(Real.sin (θ t))^2 := by linarith [Real.sin_sq_add_cos_sq (θ t)]
    change (A*Real.cos (θ t)*b (θ t))^2=C-K*(A*Real.sin (θ t))^2-lam*(A*Real.sin (θ t))^4
    calc
      _ = A^2*(Real.cos (θ t))^2*(b (θ t))^2 := by ring
      _ = M*(1-(Real.sin (θ t))^2)*(K+lam*M*(1+(Real.sin (θ t))^2)) := by rw [hA2,hc2,hb2]
      _ = _ := by rw [hrel,← hA2]; ring
  have ha0 : a 0=0 := by simp [a,hθ0]
  have hv0p : 0<v 0 := by dsimp [v]; rw [hθ0,Real.cos_zero,mul_one]; exact mul_pos hA (hb 0)
  have hv02 : (v 0)^2=C := by simpa [ha0] using hFried 0
  have hv0 : v 0=Real.sqrt C := by
    have hh := Real.sq_sqrt hC.le
    have hp := Real.sqrt_pos.2 hC
    have he : (v 0-Real.sqrt C)*(v 0+Real.sqrt C)=0 := by nlinarith [hv02,hh]
    rcases mul_eq_zero.mp he with h | h
    · linarith
    · linarith
  refine ⟨a,v,M,L,hM,hL,hrel,ha0,hv0,ha,hv,hFried,?_,?_,?_⟩
  · intro t
    simp [a,hθp,Real.sin_add_pi]
  · intro t
    dsimp [a]
    rw [mul_pow,hA2]
    have hh : (Real.sin (θ t))^2≤1 := by nlinarith [Real.sin_sq_add_cos_sq (θ t),sq_nonneg (Real.cos (θ t))]
    nlinarith [mul_nonneg hM.le (sub_nonneg.mpr hh)]
  · intro t ht
    have h1 := hθmono ht.1
    have h2 := hθmono ht.2
    rw [hθ0] at h1
    rw [hθL] at h2
    exact mul_pos hA (Real.sin_pos_of_pos_of_lt_pi h1 h2)

end LemScalar


namespace LemScalar
open MeasureTheory

/-- Differentiation of the common nonsingular phase kernel. -/
theorem blochKernel_deriv (a v : ℝ → ℝ) (S t : ℝ) (hS : 0<S)
    (ha : HasDerivAt a (v t) t) :
    HasDerivAt (fun x => blochKernel (a x) S) (2*S*a t*v t/((a t)^2+S)^2) t := by
  have hd : HasDerivAt (fun x => (a x)^2) (2*a t*v t) t := (ha.pow 2).congr_deriv (by ring)
  have hden : (a t)^2+S≠0 := ne_of_gt (by positivity)
  unfold blochKernel
  apply (hd.div (hd.add_const S) hden).congr_deriv
  field_simp [hden]
  ring

/-- The derivative of the regular logarithmic tensor amplitude at the edge. -/
theorem tensorBlochRate_deriv (a v : ℝ → ℝ) (K lam h S t : ℝ) (hS : 0<S)
    (ha : HasDerivAt a (v t) t) (hv : HasDerivAt v (-K*a t-2*lam*(a t)^3) t) :
    HasDerivAt (fun x => tensorBlochRate (a x) (v x) h S)
      (tensorBlochRateJet (a t) (v t) K lam h S) t := by
  have hn : HasDerivAt (fun x => h*(a x)^2-a x*v x)
      (2*h*a t*v t-((v t)^2+a t*(-K*a t-2*lam*(a t)^3))) t := by
    exact (((ha.pow 2).const_mul h).sub (ha.mul hv)).congr_deriv (by ring)
  have hd : HasDerivAt (fun x => (a x)^2+S) (2*a t*v t) t := ((ha.pow 2).add_const S).congr_deriv (by ring)
  exact hn.div hd (ne_of_gt (by positivity))

/-- Actual upper-edge second solution: unlike the square-root branch it has no
    singularity at the turning point. -/
theorem tensor_upper_edge_pair (a v : ℝ → ℝ) (C K lam S t : ℝ)
    (hS : 0<S) (hr : C=S*(lam*S-K)) (hF : (v t)^2=C-K*(a t)^2-lam*(a t)^4)
    (hca : Continuous a) (ha : HasDerivAt a (v t) t) (hv : HasDerivAt v (-K*a t-2*lam*(a t)^3) t) :
    let Z := tensorBlochScale a 0 S
    let Y := tensorBlochY a v 0 S
    let W := tensorBlochW a v K lam 0 S
    let P := blochPrimitive a S
    let z := fun x => Z x*a x+Y x*P x
    let w := fun x => Z x*(v x+tensorBlochRate (a x) (v x) 0 S*a x)+W x*P x+Y x*blochKernel (a x) S
    HasDerivAt z (w t) t ∧ HasDerivAt w (tensorV (a t) lam (K+C/S)*z t) t := by
  dsimp only
  let Z := tensorBlochScale a 0 S
  let Y := tensorBlochY a v 0 S
  let W := tensorBlochW a v K lam 0 S
  let P := blochPrimitive a S
  let m := fun x => tensorBlochRate (a x) (v x) 0 S
  let g := fun x => blochKernel (a x) S
  let V := tensorV (a t) lam (K+C/S)
  have hZ := tensorBlochScale_deriv a v 0 S t hS hca ha
  have hzero : C=S*(lam*S-K-(0:ℝ)^2) := by simpa using hr
  have hY := tensorBloch_jet a v C K lam 0 S t hS hzero hF hca ha hv
  have hP := blochPrimitive_deriv a S t hS hca
  have hm := tensorBlochRate_deriv a v K lam 0 S t hS ha hv
  have hg := blochKernel_deriv a v S t hS ha
  have hz : HasDerivAt (fun x => Z x*a x) (Z t*(v t+m t*a t)) t := (hZ.mul ha).congr_deriv (by dsimp [m]; ring)
  have hfactor : HasDerivAt (fun x => v x+m x*a x)
      (-K*a t-2*lam*(a t)^3+tensorBlochRateJet (a t) (v t) K lam 0 S*a t+m t*v t) t := (hv.add (hm.mul ha)).congr_deriv (by ring)
  have h1 : HasDerivAt (fun x => Z x*(v x+m x*a x))
      (Z t*m t*(v t+m t*a t)+Z t*(-K*a t-2*lam*(a t)^3+tensorBlochRateJet (a t) (v t) K lam 0 S*a t+m t*v t)) t := hZ.mul hfactor
  constructor
  · exact (hz.add (hY.1.mul hP)).congr_deriv (by ring)
  · apply ((h1.add (hY.2.mul hP)).add (hY.1.mul hg)).congr_deriv
    have he : m t*(v t+m t*a t)-K*a t-2*lam*(a t)^3+
      tensorBlochRateJet (a t) (v t) K lam 0 S*a t+m t*v t-V*a t+
      2*tensorBlochWFactor (a t) (v t) K lam 0 S*g t+
      v t*(2*S*a t*v t/((a t)^2+S)^2)=0 := by
      have hd : (a t)^2+S≠0 := ne_of_gt (by positivity)
      have hd' : S+(a t)^2≠0 := ne_of_gt (by positivity)
      have hf0 : (v t)^2-C+K*(a t)^2+lam*(a t)^4=0 := by linarith
      have hr0 : C-S*(lam*S-K)=0 := sub_eq_zero.mpr hr
      calc
        _ = -(a t)*(S+2*(a t)^2)/(S+(a t)^2)^2*((v t)^2-C+K*(a t)^2+lam*(a t)^4)+
          (a t)^5/(S*(S+(a t)^2)^2)*(C-S*(lam*S-K)) := by
            dsimp [m,g,V]
            unfold tensorBlochRateJet tensorBlochWFactor tensorV blochKernel
            unfold tensorBlochRate
            field_simp [hd,hd',ne_of_gt hS]
            ring
        _ = 0 := by rw [hf0,hr0]; ring
    change Z t*m t*(v t+m t*a t)+Z t*(-K*a t-2*lam*(a t)^3+tensorBlochRateJet (a t) (v t) K lam 0 S*a t+m t*v t)+
      (V*Y t*P t+W t*g t)+(W t*g t+Y t*(2*S*a t*v t/((a t)^2+S)^2)) = V*(Z t*a t+Y t*P t)
    have hyt : Y t=Z t*v t := by simp [Y,Z,tensorBlochY]
    have hwt : W t=Z t*tensorBlochWFactor (a t) (v t) K lam 0 S := rfl
    rw [hyt,hwt]
    linear_combination Z t*he

/-- Upper-edge solutions have a nontrivial triangular period update. -/
theorem tensor_upper_edge_period (a v : ℝ → ℝ) (S L t : ℝ) (hS : 0<S)
    (ha : ∀ x, HasDerivAt a (v x) x) (hap : ∀ x, a (x+L) = -a x) :
    let Y := tensorBlochY a v 0 S
    let Z := tensorBlochScale a 0 S
    let P := blochPrimitive a S
    let y := fun x => Z x*a x+Y x*P x
    Y (t+L)= -Y t ∧ y (t+L)= -y t-P L*Y t := by
  dsimp only
  have hca : Continuous a := continuous_iff_continuousAt.2 (fun x => (ha x).continuousAt)
  have hY := tensorBloch_period a v 0 S L t hS ha hap
  simp at hY
  refine ⟨hY,?_⟩
  rw [hY,blochPrimitive_period a S L t hS hca hap,hap t]
  have hZ : tensorBlochScale a 0 S (t+L)=tensorBlochScale a 0 S t := by simp [tensorBlochScale,hap t]
  rw [hZ]
  ring

/-- A triangular update iterates with an exact linear drift. -/
theorem triangular_iterates (y z : ℝ → ℝ) (L b t : ℝ)
    (hy : ∀ x, y (x+L)= -y x) (hz : ∀ x, z (x+L)= -z x-b*y x) :
    ∀ n : ℕ, z (t+(n:ℝ)*L)=(-1:ℝ)^n*(z t+(n:ℝ)*b*y t) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,show t+((n:ℝ)+1)*L=t+(n:ℝ)*L+L by ring,hz,ih,
      bloch_iterates y L (-1) t (fun x => by simpa using hy x) n,pow_succ]
    ring

/-- Holomorphic numerator and denominator give a meromorphic quotient; this is
    the final local analytic implication, not an analytic-ODE existence theorem. -/
theorem crossing_meromorphic_quotient (a q : ℂ → ℂ) (t : ℂ)
    (ha : AnalyticAt ℂ a t) (hq : AnalyticAt ℂ q t) :
    MeromorphicAt (fun z => q z/a z) t := by
  exact hq.meromorphicAt.div ha.meromorphicAt

end LemScalar


namespace LemScalar

/-- Actual tensor determinant at the initial zero; the two Bloch solutions
    are independent for nonzero h. -/
theorem tensorBloch_wronskian_zero (a v : ℝ → ℝ) (C K lam h S : ℝ)
    (hS : 0<S) (ha0 : a 0=0) (hv0 : (v 0)^2=C) :
    tensorBlochY a v h S 0*tensorBlochW a v K lam (-h) S 0-
      tensorBlochW a v K lam h S 0*tensorBlochY a v (-h) S 0= -2*h*C/S := by
  unfold tensorBlochY tensorBlochW tensorBlochScale tensorBlochWFactor tensorBlochRate blochPrimitive
  rw [ha0]
  simp
  calc
    _ = -2*h*(v 0)^2/(Real.sqrt S)^2 := by ring
    _ = _ := by rw [hv0,Real.sq_sqrt hS.le]; ring

/-- An actual exponentially growing tensor solution at every point of the open
    gap, with no assumed spectral transfer or interval comparison. -/
theorem tensor_gap_actual_mode (a v : ℝ → ℝ) (C K lam M T L : ℝ)
    (hC : 0<C) (hl : 0<lam) (hM : 0<M) (hK : 0≤K) (hL : 0<L)
    (hrel : C=M*(K+lam*M)) (hlo : K<T) (hhi : T<K+lam*M)
    (ha0 : a 0=0) (hv0 : (v 0)^2=C)
    (ha : ∀ x, HasDerivAt a (v x) x) (hv : ∀ x, HasDerivAt v (-K*a x-2*lam*(a x)^3) x)
    (hF : ∀ x, (v x)^2=C-K*(a x)^2-lam*(a x)^4)
    (hap : ∀ x, a (x+L)= -a x) (hnz : ∃ t ∈ Set.Icc 0 L, a t≠0) :
    ∃ y w : ℝ → ℝ, ∃ m : ℝ, m< -1 ∧ y 0≠0 ∧
      (∀ t, HasDerivAt y (w t) t) ∧
      (∀ t, HasDerivAt w (tensorV (a t) lam T*y t) t) ∧
      (∀ t, y (t+L)=m*y t) ∧ (∀ n : ℕ, y ((n:ℝ)*L)=m^n*y 0) := by
  obtain ⟨S,h,hS,hh,hr,hT⟩ := bloch_tensor_parameter C K lam M T hC hl hM hrel hlo hhi hK
  have hca : Continuous a := continuous_iff_continuousAt.2 (fun x => (ha x).continuousAt)
  let y := tensorBlochY a v h S
  let w := tensorBlochW a v K lam h S
  let m := -Real.exp (h*blochPrimitive a S L)
  have hm : m< -1 := by
    have hp := blochPrimitive_pos a S L hS hL hca hnz
    have he := Real.one_lt_exp_iff.mpr (mul_pos hh hp)
    dsimp [m]
    linarith
  have hvn : v 0≠0 := by intro hz; rw [hz] at hv0; norm_num at hv0; linarith
  have hy0 : y 0≠0 := by
    have hval : y 0=(Real.sqrt S)⁻¹*v 0 := by simp [y,tensorBlochY,tensorBlochScale,blochPrimitive,ha0]
    rw [hval]
    exact mul_ne_zero (ne_of_gt (inv_pos.mpr (Real.sqrt_pos.2 hS))) hvn
  have hj (t : ℝ) := tensorBloch_jet a v C K lam h S t hS hr (hF t) hca (ha t) (hv t)
  have hp (t : ℝ) : y (t+L)=m*y t := tensorBloch_period a v h S L t hS ha hap
  refine ⟨y,w,m,hm,hy0,fun t => (hj t).1,?_,hp,?_⟩
  · intro t
    rw [hT]
    exact (hj t).2
  · intro n
    simpa using bloch_iterates y L m 0 hp n

/-- Construction of solutions for arbitrary initial data from a certified
    independent global basis of the regular system. -/
theorem allEnergy_basis_initial_data (a f b q1 r1 q2 r2 : ℝ → ℝ) (s q0 r0 : ℝ)
    (hq1 : ∀ x, HasDerivAt q1 (f x*q1 x+(a x)^2*r1 x) x)
    (hr1 : ∀ x, HasDerivAt r1 (-b x*q1 x-f x*r1 x) x)
    (hq2 : ∀ x, HasDerivAt q2 (f x*q2 x+(a x)^2*r2 x) x)
    (hr2 : ∀ x, HasDerivAt r2 (-b x*q2 x-f x*r2 x) x)
    (hd : q1 s*r2 s-r1 s*q2 s≠0) :
    ∃ q r : ℝ → ℝ, q s=q0 ∧ r s=r0 ∧
      (∀ x, HasDerivAt q (f x*q x+(a x)^2*r x) x) ∧
      (∀ x, HasDerivAt r (-b x*q x-f x*r x) x) := by
  let d := q1 s*r2 s-r1 s*q2 s
  let A := (q0*r2 s-r0*q2 s)/d
  let B := (q1 s*r0-r1 s*q0)/d
  let q := fun x => A*q1 x+B*q2 x
  let r := fun x => A*r1 x+B*r2 x
  refine ⟨q,r,?_,?_,?_,?_⟩
  · dsimp [q,A,B]
    field_simp [show d≠0 from hd]
    dsimp [d]
    ring
  · dsimp [r,A,B]
    field_simp [show d≠0 from hd]
    dsimp [d]
    ring
  · intro x
    exact (((hq1 x).const_mul A).add ((hq2 x).const_mul B)).congr_deriv (by dsimp [q,r]; ring)
  · intro x
    exact (((hr1 x).const_mul A).add ((hr2 x).const_mul B)).congr_deriv (by dsimp [q,r]; ring)

/-- Negative energies admit a global nonsingular regular solution for arbitrary
    initial data, constructed from the explicit independent signed-h pair. -/
theorem negative_regular_global_exists (a v : ℝ → ℝ) (C K lam E s q0 r0 : ℝ)
    (hC : 0<C) (hl : 0<lam) (hE : E<0) (ha0 : a 0=0) (hv0 : (v 0)^2=C)
    (ha : ∀ x, HasDerivAt a (v x) x) (hv : ∀ x, HasDerivAt v (-K*a x-2*lam*(a x)^3) x)
    (hF : ∀ x, (v x)^2=C-K*(a x)^2-lam*(a x)^4) :
    ∃ q r : ℝ → ℝ, q s=q0 ∧ r s=r0 ∧
      (∀ x, HasDerivAt q (allEnergyF (a x) (v x) C K E*q x+(a x)^2*r x) x) ∧
      (∀ x, HasDerivAt r (-allEnergyB (a x) (v x) C K lam E*q x-allEnergyF (a x) (v x) C K E*r x) x) := by
  let h := Real.sqrt (-E)
  have hh : 0<h := Real.sqrt_pos.2 (neg_pos.mpr hE)
  have hh2 : h^2= -E := Real.sq_sqrt (neg_nonneg.mpr hE.le)
  have hE' : E= -h^2 := by linarith
  obtain ⟨S,hS,hr⟩ := bloch_parameter_exists C K lam h hC hl
  have hr' : C=S*(lam*S-K-(-h)^2) := by simpa using hr
  have hca : Continuous a := continuous_iff_continuousAt.2 (fun x => (ha x).continuousAt)
  let f := fun x => allEnergyF (a x) (v x) C K E
  let b := fun x => allEnergyB (a x) (v x) C K lam E
  let q1 := scalarBlochQ a v h S
  let r1 := scalarBlochR a v C K lam h S
  let q2 := scalarBlochQ a v (-h) S
  let r2 := scalarBlochR a v C K lam (-h) S
  have h1 (x : ℝ) := scalarBloch_regular_jet a v C K lam h S x (ne_of_gt hC) hS hr (hF x) hca (ha x) (hv x)
  have h2 (x : ℝ) := scalarBloch_regular_jet a v C K lam (-h) S x (ne_of_gt hC) hS hr' (hF x) hca (ha x) (hv x)
  have hq1 (x : ℝ) : HasDerivAt q1 (f x*q1 x+(a x)^2*r1 x) x := by simpa [f,hE'] using (h1 x).1
  have hr1 (x : ℝ) : HasDerivAt r1 (-b x*q1 x-f x*r1 x) x := by simpa [f,b,hE'] using (h1 x).2
  have hq2 (x : ℝ) : HasDerivAt q2 (f x*q2 x+(a x)^2*r2 x) x := by simpa [f,hE',neg_sq] using (h2 x).1
  have hr2 (x : ℝ) : HasDerivAt r2 (-b x*q2 x-f x*r2 x) x := by simpa [f,b,hE',neg_sq] using (h2 x).2
  have hdet := allEnergy_wronskian_constant a f b q1 r1 q2 r2 0 s hq1 hr1 hq2 hr2
  have hdet0 := scalarBloch_wronskian_zero a v C K lam h S (ne_of_gt hC) hS ha0 hv0 hr
  have hd : q1 s*r2 s-r1 s*q2 s≠0 := by
    rw [← hdet]
    change scalarBlochQ a v h S 0*scalarBlochR a v C K lam (-h) S 0-
      scalarBlochR a v C K lam h S 0*scalarBlochQ a v (-h) S 0≠0
    rw [hdet0]
    have hp : 0<C/S+lam*S := by positivity
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt hh)) (ne_of_gt hp)
  exact allEnergy_basis_initial_data a f b q1 r1 q2 r2 s q0 r0 hq1 hr1 hq2 hr2 hd

end LemScalar

#print axioms LemScalar.bloch_parameter_exists
#print axioms LemScalar.bloch_tensor_parameter
#print axioms LemScalar.blochKernel_continuous
#print axioms LemScalar.blochPrimitive_deriv
#print axioms LemScalar.blochPrimitive_period
#print axioms LemScalar.blochPrimitive_pos
#print axioms LemScalar.blochPrimitive_strict_decrease
#print axioms LemScalar.bloch_parameter_order
#print axioms LemScalar.negative_exception_unique
#print axioms LemScalar.scalarBlochRFactor_deriv
#print axioms LemScalar.scalarBloch_equations
#print axioms LemScalar.scalarBloch_regular_jet
#print axioms LemScalar.scalarBloch_wronskian_zero
#print axioms LemScalar.scalarBloch_period
#print axioms LemScalar.tensorBlochWFactor_deriv
#print axioms LemScalar.tensorBloch_equation
#print axioms LemScalar.tensorBlochScale_deriv
#print axioms LemScalar.tensorBloch_jet
#print axioms LemScalar.tensorBloch_period
#print axioms LemScalar.tensor_lower_edge_pair
#print axioms LemScalar.bloch_iterates
#print axioms LemScalar.allEnergy_basis_spans
#print axioms LemScalar.clock_global_inverse
#print axioms LemScalar.background_turning_amplitude
#print axioms LemScalar.background_periodic_exists
#print axioms LemScalar.blochKernel_deriv
#print axioms LemScalar.tensorBlochRate_deriv
#print axioms LemScalar.tensor_upper_edge_pair
#print axioms LemScalar.tensor_upper_edge_period
#print axioms LemScalar.triangular_iterates
#print axioms LemScalar.crossing_meromorphic_quotient
#print axioms LemScalar.tensorBloch_wronskian_zero
#print axioms LemScalar.tensor_gap_actual_mode
#print axioms LemScalar.allEnergy_basis_initial_data
#print axioms LemScalar.negative_regular_global_exists
