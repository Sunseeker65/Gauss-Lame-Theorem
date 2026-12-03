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
  simp only [Pi.add_apply, Pi.mul_apply]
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
  · field_simp [ha, hD] <;> ring
  constructor
  · field_simp [ha]
  · field_simp [ha, hD] <;> ring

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

/-- Second scalar equation under the inverse state map, including all coefficient jets. -/
set_option maxHeartbeats 2000000 in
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
    simp only [Pi.mul_apply, Pi.add_apply] at *
    convert hh using 1 <;> ring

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

/-- Second scalar equation under the forward state map. -/
set_option maxHeartbeats 2000000 in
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
    simp only [Pi.mul_apply, Pi.add_apply] at *
    dsimp only at hh
    convert hh using 1 <;> ring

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
  · exact div_neg q a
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
    simp only [Pi.mul_apply, Pi.add_apply, Function.comp_apply]
    generalize hR : Real.sqrt (D t) = R at hs hs0 ⊢
    rw [← hs]
    field_simp [hs0]
    ring
  · apply ((hr.const_mul nu).mul ((hcos.const_mul B).sub (hsin.const_mul A))).congr_deriv
    simp only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply]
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
  · dsimp only [p]
    rw [ht0, Real.cos_zero, Real.sin_zero]
    dsimp only [A, B]
    field_simp [hs0, ne_of_gt hnu]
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
  have hP : P s = p s := by
    dsimp only [P]
    rw [ht0, Real.cos_zero, Real.sin_zero]
    dsimp only [A, B]
    field_simp [hs0, ne_of_gt hnu]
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
    simp only [id_eq, mul_one, hDp, hap, neg_sq, sub_self]
  have hconst := is_const_of_deriv_eq_zero (fun x => (hg x).differentiableAt) (fun x => (hg x).deriv) s 0
  have hsub : cycleAngle D a nu s (s+L) = f (s+L)-f s := by
    dsimp only [f, cycleAngle]
    have hc : Continuous (fun x => nu*(a x)^2/D x) :=
      (continuous_const.mul (hca.pow 2)).div hcD (fun x => ne_of_gt (hD x))
    have hh := intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 s) (hc.intervalIntegrable s (s+L))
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
  fin_cases i <;> fin_cases j <;> simp [scalarMonodromy, hs, Matrix.one_apply]

/-- An additional invariant: normalized monodromy is exactly orthogonal. -/
theorem scalarMonodromy_orthogonal (T : ℝ) :
    (scalarMonodromy T).transpose * scalarMonodromy T = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scalarMonodromy, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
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
    simp [scalarFrame, scalarFrameInv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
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
