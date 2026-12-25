import Lemniscatic
import Mathlib

/-! First rigidity module: algebraic reconstruction from a stationary KdV
first integral with a zero at the origin. No cosmological field equation is
assumed in the reconstruction. The analytic derivation of the first integral
and the justification of the quadratic potential ansatz are separate goals. -/
namespace GLTRigidity

theorem kdv_energy_forward (a v C K lam : ℝ)
    (h : v^2 = C - K*a^2 - lam*a^4) :
    (-4*lam*a*v)^2 = 2*(-2*lam*a^2)^3 - 4*K*(-2*lam*a^2)^2
      - 8*lam*C*(-2*lam*a^2) := by
  calc
    (-4*lam*a*v)^2 = 16*lam^2*a^2*v^2 := by ring
    _ = 16*lam^2*a^2*(C-K*a^2-lam*a^4) := by rw [h]
    _ = _ := by ring

theorem kdv_energy_reverse (a v C K lam : ℝ)
    (ha : a ≠ 0) (hl : lam ≠ 0)
    (h : (-4*lam*a*v)^2 = 2*(-2*lam*a^2)^3 - 4*K*(-2*lam*a^2)^2
      - 8*lam*C*(-2*lam*a^2)) :
    v^2 = C-K*a^2-lam*a^4 := by
  have hz : (16*lam^2*a^2)*(v^2-(C-K*a^2-lam*a^4)) = 0 := by
    calc
      _ = (-4*lam*a*v)^2 - (2*(-2*lam*a^2)^3 - 4*K*(-2*lam*a^2)^2
          - 8*lam*C*(-2*lam*a^2)) := by ring
      _ = 0 := sub_eq_zero.mpr h
  have hn : (16:ℝ)*lam^2*a^2 ≠ 0 := by exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hl)) (pow_ne_zero 2 ha)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hn)

theorem kdv_energy_iff (a v C K lam : ℝ) (ha : a ≠ 0) (hl : lam ≠ 0) :
    ((-4*lam*a*v)^2 = 2*(-2*lam*a^2)^3 - 4*K*(-2*lam*a^2)^2
      - 8*lam*C*(-2*lam*a^2)) ↔ v^2 = C-K*a^2-lam*a^4 := by
  exact ⟨kdv_energy_reverse a v C K lam ha hl, kdv_energy_forward a v C K lam⟩

/-! R02: inverse rigidity of the normalized stationary KdV spectral cubic.
The coefficients determine curvature and the product of radiation and
cosmological parameters, not their individual normalization. -/

def spectralCubic (K P q : ℝ) : ℝ := 2*q^3 - 4*K*q^2 - 8*P*q

theorem spectral_cubic_two_point_rigidity (K P J Q x y : ℝ)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y)
    (h₁ : spectralCubic K P x = spectralCubic J Q x)
    (h₂ : spectralCubic K P y = spectralCubic J Q y) : K = J ∧ P = Q := by
  have hx0 : x * (4*(K-J)*x + 8*(P-Q)) = 0 := by
    unfold spectralCubic at h₁
    linear_combination -h₁
  have hy0 : y * (4*(K-J)*y + 8*(P-Q)) = 0 := by
    unfold spectralCubic at h₂
    linear_combination -h₂
  have hx1 := (mul_eq_zero.mp hx0).resolve_left hx
  have hy1 := (mul_eq_zero.mp hy0).resolve_left hy
  have hz : (K-J)*(x-y) = 0 := by linear_combination hx1/4 - hy1/4
  have hk : K = J := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hxy))
  subst J
  constructor
  · rfl
  · simp at hx1
    linarith

theorem spectral_cubic_identifiability (K P J Q : ℝ) :
    (∀ q : ℝ, spectralCubic K P q = spectralCubic J Q q) ↔ K = J ∧ P = Q := by
  constructor
  · intro h
    exact spectral_cubic_two_point_rigidity K P J Q 1 2 (by norm_num) (by norm_num) (by norm_num) (h 1) (h 2)
  · rintro ⟨rfl, rfl⟩ q
    rfl

theorem spectral_cosmological_identifiability (C K lam D J mu : ℝ) :
    (∀ q : ℝ, spectralCubic K (C*lam) q = spectralCubic J (D*mu) q) ↔
      K = J ∧ C*lam = D*mu := by
  exact spectral_cubic_identifiability K (C*lam) J (D*mu)

theorem spectral_scale_invariance (C K lam s : ℝ) (hs : s ≠ 0) (q : ℝ) :
    spectralCubic K ((C/s)* (lam*s)) q = spectralCubic K (C*lam) q := by
  have h : (C/s)*(lam*s) = C*lam := by field_simp [hs]
  rw [h]

theorem spectral_normalized_uniqueness (C K lam D J mu : ℝ) (hC : C ≠ 0)
    (hCD : C = D)
    (h : ∀ q : ℝ, spectralCubic K (C*lam) q = spectralCubic J (D*mu) q) :
    K = J ∧ lam = mu := by
  obtain ⟨hk, hp⟩ := (spectral_cosmological_identifiability C K lam D J mu).mp h
  subst D
  have hz : C*(lam-mu) = 0 := by linear_combination hp
  exact ⟨hk, sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hC)⟩

theorem spectral_reconstruction_from_samples (K P : ℝ) :
    K = (2*spectralCubic K P 1 - spectralCubic K P 2 + 12)/8 ∧
    P = (spectralCubic K P 2 - 4*spectralCubic K P 1 - 8)/16 := by
  constructor <;> unfold spectralCubic <;> ring

theorem spectral_cubic_crossing_jet (K P q w z : ℝ)
    (h : 2*w*z = (6*q^2-8*K*q-8*P)*w) (hw : w ≠ 0) :
    z = 3*q^2-4*K*q-4*P := by
  have hz : w*(2*z-(6*q^2-8*K*q-8*P)) = 0 := by linear_combination h
  have hh := (mul_eq_zero.mp hz).resolve_left hw
  linarith

theorem spectral_energy_reconstruction (a v C K lam : ℝ) (ha : a ≠ 0) (hl : lam ≠ 0)
    (h : (-4*lam*a*v)^2 = spectralCubic K (C*lam) (-2*lam*a^2)) :
    v^2 = C-K*a^2-lam*a^4 := by
  apply kdv_energy_reverse a v C K lam ha hl
  unfold spectralCubic at h
  linear_combination h

/-! R03: reconstruct the normalization from a nonzero scale-factor
sample, and remove the zero-constant assumption using a boundary jet.
All jet identities below are algebraic; no analytic regularity is assumed. -/

theorem potential_normalization_unique (a lam mu : ℝ) (ha : a ≠ 0)
    (h : -2*lam*a^2 = -2*mu*a^2) : lam = mu := by
  have hz : a^2*(lam-mu) = 0 := by linear_combination -h/2
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 ha))

theorem full_parameter_rigidity (C K lam D J mu a : ℝ)
    (ha : a ≠ 0) (hl : lam ≠ 0)
    (hpot : -2*lam*a^2 = -2*mu*a^2)
    (hs : ∀ q : ℝ, spectralCubic K (C*lam) q = spectralCubic J (D*mu) q) :
    C = D ∧ K = J ∧ lam = mu := by
  have hm := potential_normalization_unique a lam mu ha hpot
  obtain ⟨hk, hp⟩ := (spectral_cosmological_identifiability C K lam D J mu).mp hs
  subst mu
  have hz : (C-D)*lam = 0 := by linear_combination hp
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hl), hk, rfl⟩

theorem boundary_constant_vanishes (K P B q w : ℝ)
    (hq : q = 0) (hw : w = 0)
    (h : w^2 = spectralCubic K P q + B) : B = 0 := by
  subst q
  subst w
  unfold spectralCubic at h
  linarith

theorem boundary_product_reconstruction (K P z : ℝ)
    (h : z = 3*(0:ℝ)^2-4*K*0-4*P) : P = -z/4 := by
  linarith

theorem general_cubic_three_point_rigidity (K P B J Q A : ℝ)
    (h0 : spectralCubic K P 0 + B = spectralCubic J Q 0 + A)
    (h1 : spectralCubic K P 1 + B = spectralCubic J Q 1 + A)
    (h2 : spectralCubic K P 2 + B = spectralCubic J Q 2 + A) :
    K = J ∧ P = Q ∧ B = A := by
  unfold spectralCubic at h0 h1 h2
  constructor
  · linarith
  constructor
  · linarith
  · linarith

theorem potential_acceleration_reconstruction (a v b C K lam : ℝ)
    (ha : a ≠ 0) (hl : lam ≠ 0)
    (he : v^2 = C-K*a^2-lam*a^4)
    (hj : -4*lam*(v^2+a*b) = 3*(-2*lam*a^2)^2-4*K*(-2*lam*a^2)-4*C*lam) :
    b = -K*a-2*lam*a^3 := by
  have hz : (lam*a)*(b+K*a+2*lam*a^3) = 0 := by
    linear_combination -hj/4 - lam*he
  have hh := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hl ha)
  linarith

theorem friedmann_acceleration_forward (a v b C K lam : ℝ)
    (he : v^2 = C-K*a^2-lam*a^4)
    (hb : b = -K*a-2*lam*a^3) :
    -4*lam*(v^2+a*b) = 3*(-2*lam*a^2)^2-4*K*(-2*lam*a^2)-4*C*lam := by
  rw [he, hb]
  ring

theorem potential_acceleration_iff (a v b C K lam : ℝ)
    (ha : a ≠ 0) (hl : lam ≠ 0)
    (he : v^2 = C-K*a^2-lam*a^4) :
    (-4*lam*(v^2+a*b) = 3*(-2*lam*a^2)^2-4*K*(-2*lam*a^2)-4*C*lam) ↔
    b = -K*a-2*lam*a^3 := by
  exact ⟨potential_acceleration_reconstruction a v b C K lam ha hl he,
    friedmann_acceleration_forward a v b C K lam he⟩

/-! R04: inverse square-root jets and independent scalar-curvature coupling.
These are pointwise identities, not assertions of analytic existence or uniqueness.
The geometric coupling q = a''/a + K is specific to the relevant mode potential.
The constant scalar curvature condition is an independent geometric hypothesis. -/

theorem curvature_coupling_forces_potential (a b K lam q : ℝ)
    (hgeom : b + K*a = -2*lam*a^3)
    (hmode : a*q = b + K*a) (ha : a ≠ 0) :
    q = -2*lam*a^2 := by
  have hz : a*(q+2*lam*a^2) = 0 := by
    linear_combination hmode + hgeom
  have h := (mul_eq_zero.mp hz).resolve_left ha
  linarith

theorem inverse_square_root_energy (a v q w K P lam : ℝ)
    (ha : a ≠ 0) (hl : lam ≠ 0)
    (hq : q = -2*lam*a^2) (hw : w = -4*lam*a*v)
    (he : w^2 = spectralCubic K P q) :
    lam*v^2 = P-lam*K*a^2-lam^2*a^4 := by
  rw [hq, hw] at he
  unfold spectralCubic at he
  have hz : (16*lam*a^2)*(lam*v^2-(P-lam*K*a^2-lam^2*a^4)) = 0 := by
    linear_combination he
  have hn : (16:ℝ)*lam*a^2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hl) (pow_ne_zero 2 ha)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hn)

theorem inverse_square_root_acceleration (a v b q z K P lam : ℝ)
    (ha : a ≠ 0) (hl : lam ≠ 0)
    (hq : q = -2*lam*a^2) (hz : z = -4*lam*(v^2+a*b))
    (he : lam*v^2 = P-lam*K*a^2-lam^2*a^4)
    (hk : z = 3*q^2-4*K*q-4*P) :
    b = -K*a-2*lam*a^3 := by
  rw [hq, hz] at hk
  have hzero : (lam*a)*(b+K*a+2*lam*a^3) = 0 := by
    linear_combination -hk/4 - he
  have h := (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero hl ha)
  linarith

theorem boundary_normalization_from_jet (v z P lam : ℝ)
    (hz : z = -4*lam*v^2) (hp : z = -4*P) : P = lam*v^2 := by
  linarith

theorem energy_identity_alone_not_acceleration :
    ∃ q w z K P : ℝ, w^2 = spectralCubic K P q ∧
      z ≠ 3*q^2-4*K*q-4*P := by
  refine ⟨0, 0, 0, 0, 1, ?_, ?_⟩
  · norm_num [spectralCubic]
  · norm_num

theorem stationary_kdv_zero_boundary_not_quadratic_for_arbitrary_geometry :
    ∃ a q w z K P lam : ℝ, a ≠ 0 ∧ lam ≠ 0 ∧
      w^2 = spectralCubic K P q ∧ z = 3*q^2-4*K*q-4*P ∧
      q ≠ -2*lam*a^2 := by
  refine ⟨1, 0, 0, 0, 0, 0, 1, ?_⟩
  norm_num [spectralCubic]

/-! R05: Wronskian route to geometric rigidity. The square-root jet is
constructed from the spectral potential, not from the physical scale factor.
The conserved Wronskian and its boundary value are separate analytic goals. -/

theorem spectral_square_root_linear_equation (q w z K P : ℝ)
    (he : w^2 = spectralCubic K P q)
    (hz : z = 3*q^2-4*K*q-4*P) :
    2*q*z-w^2 = 4*q^2*(q-K) := by
  unfold spectralCubic at he
  linear_combination 2*q*hz-he

theorem spectral_root_acceleration_without_curvature (r u b q w z K P s : ℝ)
    (hr : r ≠ 0) (hs : s ≠ 0)
    (hq : q = s*r^2) (hw : w = 2*s*r*u)
    (hj : z = 2*s*(u^2+r*b))
    (he : w^2 = spectralCubic K P q)
    (hz : z = 3*q^2-4*K*q-4*P) : b = (q-K)*r := by
  have h := spectral_square_root_linear_equation q w z K P he hz
  rw [hq, hw, hj] at h
  have hzero : (4*s^2*r^3)*(b-(s*r^2-K)*r) = 0 := by
    linear_combination h
  have hn : (4:ℝ)*s^2*r^3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hs)) (pow_ne_zero 3 hr)
  rw [hq]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hn)

theorem wronskian_derivative_cancels (a r b d q K : ℝ)
    (ha : b = (q-K)*a) (hr : d = (q-K)*r) : a*d-b*r = 0 := by
  rw [ha, hr]
  ring

theorem wronskian_zero_at_common_boundary (a r v u : ℝ)
    (ha : a = 0) (hr : r = 0) : a*u-v*r = 0 := by
  simp [ha, hr]

theorem wronskian_zero_ratio_jet (a r v u : ℝ) (_hr : r ≠ 0)
    (h : a*u-v*r = 0) : (v*r-a*u)/r^2 = 0 := by
  have hn : v*r-a*u = 0 := by linarith
  rw [hn, zero_div]

theorem proportional_root_forces_potential (a r q s c : ℝ) (hc : c ≠ 0)
    (ha : a = c*r) (hq : q = s*r^2) : q = (s/c^2)*a^2 := by
  rw [ha, hq]
  field_simp [hc]

theorem spectral_root_simple_boundary (s P u z : ℝ) (hs : s ≠ 0)
    (hz : z = 2*s*u^2) (hp : z = -4*P) : u^2 = -2*P/s := by
  apply (eq_div_iff hs).2
  linear_combination -hz/2 + hp/2

theorem spectral_nondegenerate_root_boundary (s P u z : ℝ) (hP : P ≠ 0)
    (hz : z = 2*s*u^2) (hp : z = -4*P) : u ≠ 0 := by
  intro hu
  rw [hu] at hz
  apply hP
  linarith

/-- Actual differentiation of the Wronskian, not merely a jet identity. -/
theorem wronskian_hasDerivAt_zero (a r v u : ℝ → ℝ) (t q K : ℝ)
    (ha : HasDerivAt a (v t) t) (hr : HasDerivAt r (u t) t)
    (hv : HasDerivAt v ((q-K)*a t) t)
    (hu : HasDerivAt u ((q-K)*r t) t) :
    HasDerivAt (fun x => a x*u x-v x*r x) 0 t := by
  have h := (ha.mul hu).sub (hv.mul hr)
  convert h using 1
  ring

/-- Actual quotient differentiation on the nonzero-root region. -/
theorem ratio_hasDerivAt_zero (a r : ℝ → ℝ) (t v u : ℝ)
    (ha : HasDerivAt a v t) (hr : HasDerivAt r u t)
    (hn : r t ≠ 0) (hw : a t*u-v*r t = 0) :
    HasDerivAt (fun x => a x/r x) 0 t := by
  have h := ha.div hr hn
  rw [wronskian_zero_ratio_jet (a t) (r t) v u hn hw] at h
  exact h

/-- A zero derivative on a closed interval forces equal endpoint values. -/
theorem rigidity_interval_const (f : ℝ → ℝ) (x y : ℝ) (hxy : x < y)
    (hc : ContinuousOn f (Set.Icc x y))
    (hd : ∀ t ∈ Set.Ioo x y, HasDerivAt f 0 t) : f x = f y := by
  have hdiff : DifferentiableOn ℝ f (Set.Ioo x y) := by
    intro t ht
    exact (hd t ht).differentiableAt.differentiableWithinAt
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope f hxy hc hdiff
  rw [(hd t ht).deriv] at he
  have hz : f y - f x = 0 := by
    apply (div_eq_zero_iff.mp he.symm).resolve_right
    exact sub_ne_zero.mpr (ne_of_gt hxy)
  linarith

/-- Global constancy of a differentiable scalar function with zero derivative. -/
theorem rigidity_global_const (f : ℝ → ℝ)
    (hd : ∀ t, HasDerivAt f 0 t) (x y : ℝ) : f x = f y := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr
    (fun t => (hd t).continuousAt)
  rcases lt_trichotomy x y with h | h | h
  · exact rigidity_interval_const f x y h hc.continuousOn (fun t _ => hd t)
  · rw [h]
  · exact (rigidity_interval_const f y x h hc.continuousOn (fun t _ => hd t)).symm

/-- The Wronskian is globally constant for two solutions of the same equation. -/
theorem wronskian_global_const (a r v u q : ℝ → ℝ) (K : ℝ)
    (ha : ∀ t, HasDerivAt a (v t) t) (hr : ∀ t, HasDerivAt r (u t) t)
    (hv : ∀ t, HasDerivAt v ((q t-K)*a t) t)
    (hu : ∀ t, HasDerivAt u ((q t-K)*r t) t) (x y : ℝ) :
    a x*u x-v x*r x = a y*u y-v y*r y := by
  exact rigidity_global_const (fun t => a t*u t-v t*r t)
    (fun t => wronskian_hasDerivAt_zero a r v u t (q t) K (ha t) (hr t) (hv t) (hu t)) x y

/-- A common zero fixes the Wronskian on the entire domain. -/
theorem wronskian_global_zero (a r v u q : ℝ → ℝ) (K b : ℝ)
    (ha : ∀ t, HasDerivAt a (v t) t) (hr : ∀ t, HasDerivAt r (u t) t)
    (hv : ∀ t, HasDerivAt v ((q t-K)*a t) t)
    (hu : ∀ t, HasDerivAt u ((q t-K)*r t) t)
    (hab : a b = 0) (hrb : r b = 0) (t : ℝ) : a t*u t-v t*r t = 0 := by
  rw [wronskian_global_const a r v u q K ha hr hv hu t b, hab, hrb]
  ring

/-- Proportionality on any interval on which the spectral root does not vanish. -/
theorem ratio_interval_const (a r v u : ℝ → ℝ) (x y : ℝ) (hxy : x < y)
    (ha : ∀ t, HasDerivAt a (v t) t) (hr : ∀ t, HasDerivAt r (u t) t)
    (hn : ∀ t ∈ Set.Icc x y, r t ≠ 0)
    (hw : ∀ t ∈ Set.Ioo x y, a t*u t-v t*r t = 0) :
    a x/r x = a y/r y := by
  apply rigidity_interval_const (fun t => a t/r t) x y hxy
  · intro t ht
    exact ((ha t).div (hr t) (hn t ht)).continuousAt.continuousWithinAt
  · intro t ht
    exact ratio_hasDerivAt_zero a r t (v t) (u t) (ha t) (hr t)
      (hn t ⟨le_of_lt ht.1, le_of_lt ht.2⟩) (hw t ht)

/-- Cross multiplication removes the quotient from the proportionality result. -/
theorem ratio_cross_rigidity (a b r s : ℝ) (hr : r ≠ 0) (hs : s ≠ 0)
    (h : a/r = b/s) : a*s = b*r := by
  exact (div_eq_div_iff hr hs).mp h

/-- The proportionality coefficient is fixed by a nondegenerate boundary jet. -/
theorem boundary_scale_unique (v u c d : ℝ) (hu : u ≠ 0)
    (hc : v = c*u) (hd : v = d*u) : c = d := by
  have h : (c-d)*u = 0 := by linear_combination hd-hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hu)


/-! R07: phase-space normalization removes division by the root itself.
The nonvanishing phase-space jet is an explicit hypothesis. -/

theorem phase_norm_nonzero (r u : ℝ) (h : r ≠ 0 ∨ u ≠ 0) :
    r^2+u^2 ≠ 0 := by
  rcases h with hr | hu
  · have hp := sq_pos_of_ne_zero hr
    nlinarith [sq_nonneg u]
  · have hp := sq_pos_of_ne_zero hu
    nlinarith [sq_nonneg r]

theorem phase_projection_identity (a r v u : ℝ)
    (hw : a*u-v*r = 0) :
    a*(r^2+u^2) = (a*r+v*u)*r := by
  linear_combination u*hw

theorem phase_projection_velocity (a r v u : ℝ)
    (hw : a*u-v*r = 0) :
    v*(r^2+u^2) = (a*r+v*u)*u := by
  linear_combination -r*hw

theorem phase_quotient_jet (a r v u Q : ℝ)
    (hw : a*u-v*r = 0) :
    ((1+Q)*(v*r+a*u))*(r^2+u^2) -
      (a*r+v*u)*(2*(1+Q)*r*u) = 0 := by
  linear_combination ((1+Q)*(u^2-r^2))*hw

theorem phase_quotient_hasDerivAt_zero (a r v u : ℝ → ℝ) (t Q : ℝ)
    (ha : HasDerivAt a (v t) t) (hr : HasDerivAt r (u t) t)
    (hv : HasDerivAt v (Q*a t) t) (hu : HasDerivAt u (Q*r t) t)
    (hn : r t^2+u t^2 ≠ 0) (hw : a t*u t-v t*r t = 0) :
    HasDerivAt (fun x => (a x*r x+v x*u x)/(r x^2+u x^2)) 0 t := by
  have hnum : HasDerivAt (fun x => a x*r x+v x*u x)
      ((1+Q)*(v t*r t+a t*u t)) t := by
    convert (ha.mul hr).add (hv.mul hu) using 1
    ring
  have hden : HasDerivAt (fun x => r x^2+u x^2)
      (2*(1+Q)*r t*u t) t := by
    convert (hr.pow 2).add (hu.pow 2) using 1
    ring
  have h := hnum.div hden hn
  rw [phase_quotient_jet (a t) (r t) (v t) (u t) Q hw, zero_div] at h
  exact h

theorem phase_global_proportionality (a r v u q : ℝ → ℝ) (K b : ℝ)
    (ha : ∀ t, HasDerivAt a (v t) t) (hr : ∀ t, HasDerivAt r (u t) t)
    (hv : ∀ t, HasDerivAt v ((q t-K)*a t) t)
    (hu : ∀ t, HasDerivAt u ((q t-K)*r t) t)
    (hn : ∀ t, r t ≠ 0 ∨ u t ≠ 0)
    (hab : a b = 0) (hrb : r b = 0) :
    ∃ c : ℝ, ∀ t, a t = c*r t ∧ v t = c*u t := by
  let f : ℝ → ℝ := fun t => (a t*r t+v t*u t)/(r t^2+u t^2)
  have hw := wronskian_global_zero a r v u q K b ha hr hv hu hab hrb
  have hd : ∀ t, HasDerivAt f 0 t := fun t =>
    phase_quotient_hasDerivAt_zero a r v u t (q t-K) (ha t) (hr t)
      (hv t) (hu t) (phase_norm_nonzero _ _ (hn t)) (hw t)
  refine ⟨f b, fun t => ?_⟩
  rw [← rigidity_global_const f hd t b]
  dsimp [f]
  constructor
  · have h := phase_projection_identity (a t) (r t) (v t) (u t) (hw t)
    field_simp [phase_norm_nonzero _ _ (hn t)]
    linear_combination h
  · have h := phase_projection_velocity (a t) (r t) (v t) (u t) (hw t)
    field_simp [phase_norm_nonzero _ _ (hn t)]
    linear_combination h

/-- Nonzero spectral product excludes a simultaneous zero of root and velocity. -/
theorem spectral_phase_nondegenerate (r u d s P K : ℝ)
    (hP : P ≠ 0)
    (hz : 2*s*(u^2+r*d) = 3*(s*r^2)^2-4*K*(s*r^2)-4*P) :
    r ≠ 0 ∨ u ≠ 0 := by
  by_cases hr : r = 0
  · right
    intro hu
    rw [hr, hu] at hz
    apply hP
    linarith
  · exact Or.inl hr

/-- Global quadratic rigidity, including zeros, given a regular spectral root. -/
theorem global_quadratic_rigidity (a r v u q : ℝ → ℝ) (K b s : ℝ)
    (ha : ∀ t, HasDerivAt a (v t) t) (hr : ∀ t, HasDerivAt r (u t) t)
    (hv : ∀ t, HasDerivAt v ((q t-K)*a t) t)
    (hu : ∀ t, HasDerivAt u ((q t-K)*r t) t)
    (hn : ∀ t, r t ≠ 0 ∨ u t ≠ 0)
    (hab : a b = 0) (hrb : r b = 0) (hvb : v b ≠ 0)
    (hq : ∀ t, q t = s*(r t)^2) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ t, q t = (s/c^2)*(a t)^2 := by
  obtain ⟨c, hc⟩ := phase_global_proportionality a r v u q K b ha hr hv hu hn hab hrb
  have hcn : c ≠ 0 := by
    intro hzero
    apply hvb
    rw [(hc b).2, hzero, zero_mul]
  refine ⟨c, hcn, fun t => ?_⟩
  exact proportional_root_forces_potential (a t) (r t) (q t) s c hcn (hc t).1 (hq t)

/-! R08: square-root-free rigidity via a conserved symmetric-square form. -/

noncomputable def spectralB (q K P : ℝ) : ℝ := q^2/2-K*q-2*P

noncomputable def rigidityInvariant (a v q w K P : ℝ) : ℝ :=
  q*v^2-w*a*v+spectralB q K P*a^2

theorem spectralB_energy (q w K P : ℝ) (h : w^2 = spectralCubic K P q) :
    w^2 = 4*q*spectralB q K P := by
  unfold spectralCubic at h
  unfold spectralB
  linear_combination h

theorem spectralB_deriv (q : ℝ → ℝ) (t w K P : ℝ)
    (h : HasDerivAt q w t) :
    HasDerivAt (fun x => spectralB (q x) K P) ((q t-K)*w) t := by
  unfold spectralB
  convert (((h.pow 2).div_const 2).sub (h.const_mul K)).sub_const (2*P) using 1
  ring

theorem invariant_jet (a v q w K P : ℝ) :
    w*v^2+q*(2*v*((q-K)*a))-
      ((3*q^2-4*K*q-4*P)*a*v+w*v*v+w*a*((q-K)*a))+
      ((q-K)*w*a^2+spectralB q K P*(2*a*v)) = 0 := by
  unfold spectralB
  ring

theorem invariant_hasDerivAt_zero (a v q w : ℝ → ℝ) (t K P : ℝ)
    (ha : HasDerivAt a (v t) t) (hv : HasDerivAt v ((q t-K)*a t) t)
    (hq : HasDerivAt q (w t) t)
    (hw : HasDerivAt w (3*q t^2-4*K*q t-4*P) t) :
    HasDerivAt (fun x => rigidityInvariant (a x) (v x) (q x) (w x) K P) 0 t := by
  have hb := spectralB_deriv q t (w t) K P hq
  have h := ((hq.mul (hv.pow 2)).sub ((hw.mul ha).mul hv)).add (hb.mul (ha.pow 2))
  have hf : (fun x => rigidityInvariant (a x) (v x) (q x) (w x) K P) =
      (fun x => q x * v x ^ 2 - w x * a x * v x + spectralB (q x) K P * a x ^ 2) := rfl
  rw [hf]
  convert h using 1
  norm_num [spectralB]
  ring

theorem invariant_global_zero (a v q w : ℝ → ℝ) (K P b : ℝ)
    (ha : ∀ t, HasDerivAt a (v t) t) (hv : ∀ t, HasDerivAt v ((q t-K)*a t) t)
    (hq : ∀ t, HasDerivAt q (w t) t)
    (hw : ∀ t, HasDerivAt w (3*q t^2-4*K*q t-4*P) t)
    (hab : a b = 0) (hqb : q b = 0) (t : ℝ) :
    rigidityInvariant (a t) (v t) (q t) (w t) K P = 0 := by
  rw [rigidity_global_const (fun x => rigidityInvariant (a x) (v x) (q x) (w x) K P)
    (fun x => invariant_hasDerivAt_zero a v q w x K P (ha x) (hv x) (hq x) (hw x)) t b]
  simp [rigidityInvariant, hab, hqb]

theorem invariant_square_identity (a v q w K P : ℝ)
    (he : w^2 = spectralCubic K P q) :
    (a*w-2*v*q)^2 = 4*q*rigidityInvariant a v q w K P := by
  have h := spectralB_energy q w K P he
  unfold rigidityInvariant
  linear_combination a^2*h

theorem invariant_alignment (a v q w K P : ℝ)
    (he : w^2 = spectralCubic K P q)
    (hi : rigidityInvariant a v q w K P = 0) : a*w = 2*v*q := by
  have h := invariant_square_identity a v q w K P he
  rw [hi, mul_zero] at h
  nlinarith

theorem invariant_second_alignment (a v q w K P : ℝ)
    (he : w^2 = spectralCubic K P q)
    (hi : rigidityInvariant a v q w K P = 0)
    (hn : a ≠ 0 ∨ v ≠ 0) : 2*a*spectralB q K P = w*v := by
  have h := invariant_alignment a v q w K P he hi
  by_cases ha : a = 0
  · have hv := hn.resolve_left (fun h => h ha)
    have hq : q = 0 := by
      rw [ha, zero_mul] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (mul_ne_zero (by norm_num) hv)
    have hw : w = 0 := by
      rw [hq] at he
      unfold spectralCubic at he
      nlinarith
    simp [ha, hw]
  · unfold rigidityInvariant at hi
    have hz : a*(2*a*spectralB q K P-w*v) = 0 := by
      linear_combination 2*hi+v*h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left ha)

theorem invariant_projection (a v q w K P : ℝ)
    (he : w^2 = spectralCubic K P q)
    (hi : rigidityInvariant a v q w K P = 0)
    (hn : a ≠ 0 ∨ v ≠ 0) :
    q*(a^2+v^2) = (q+spectralB q K P)*a^2 := by
  have h1 := invariant_alignment a v q w K P he hi
  have h2 := invariant_second_alignment a v q w K P he hi hn
  linear_combination -(v/2)*h1-(a/2)*h2

theorem invariant_trace_alignment (a v q w K P : ℝ)
    (he : w^2 = spectralCubic K P q)
    (hi : rigidityInvariant a v q w K P = 0)
    (hn : a ≠ 0 ∨ v ≠ 0) :
    w*(a^2+v^2) = 2*a*v*(q+spectralB q K P) := by
  have h1 := invariant_alignment a v q w K P he hi
  have h2 := invariant_second_alignment a v q w K P he hi hn
  linear_combination a*h1-v*h2

theorem invariant_trace_ratio_deriv (a v q w : ℝ → ℝ) (t K P : ℝ)
    (ha : HasDerivAt a (v t) t) (hv : HasDerivAt v ((q t-K)*a t) t)
    (hq : HasDerivAt q (w t) t)
    (he : w t^2 = spectralCubic K P (q t))
    (hi : rigidityInvariant (a t) (v t) (q t) (w t) K P = 0)
    (hn : a t ≠ 0 ∨ v t ≠ 0) :
    HasDerivAt (fun x => (q x+spectralB (q x) K P)/(a x^2+v x^2)) 0 t := by
  have hnum : HasDerivAt (fun x => q x+spectralB (q x) K P)
      (w t+(q t-K)*w t) t :=
    hq.add (spectralB_deriv q t (w t) K P hq)
  have hden : HasDerivAt (fun x => a x^2+v x^2)
      (2*a t*v t+2*v t*((q t-K)*a t)) t := by
    convert (ha.pow 2).add (hv.pow 2) using 1
    ring
  have h := hnum.div hden (phase_norm_nonzero _ _ hn)
  have hz : (w t+(q t-K)*w t)*(a t^2+v t^2)-
      (q t+spectralB (q t) K P)*
        (2*a t*v t+2*v t*((q t-K)*a t)) = 0 := by
    linear_combination (1+q t-K)*invariant_trace_alignment (a t) (v t) (q t) (w t) K P he hi hn
  convert h using 1
  simp [hz]

theorem square_root_free_global_rigidity (a v q w : ℝ → ℝ) (K P b : ℝ)
    (ha : ∀ t, HasDerivAt a (v t) t) (hv : ∀ t, HasDerivAt v ((q t-K)*a t) t)
    (hq : ∀ t, HasDerivAt q (w t) t)
    (hw : ∀ t, HasDerivAt w (3*q t^2-4*K*q t-4*P) t)
    (he : ∀ t, w t^2 = spectralCubic K P (q t))
    (hn : ∀ t, a t ≠ 0 ∨ v t ≠ 0)
    (hab : a b = 0) (hqb : q b = 0) :
    ∃ s : ℝ, ∀ t, q t = s*a t^2 := by
  let f : ℝ → ℝ := fun t => (q t+spectralB (q t) K P)/(a t^2+v t^2)
  have hi := invariant_global_zero a v q w K P b ha hv hq hw hab hqb
  have hd : ∀ t, HasDerivAt f 0 t := fun t =>
    invariant_trace_ratio_deriv a v q w t K P (ha t) (hv t) (hq t) (he t) (hi t) (hn t)
  refine ⟨f b, fun t => ?_⟩
  rw [← rigidity_global_const f hd t b]
  dsimp [f]
  have h := invariant_projection (a t) (v t) (q t) (w t) K P (he t) (hi t) (hn t)
  field_simp [phase_norm_nonzero _ _ (hn t)]
  linear_combination h

theorem square_root_free_boundary_coefficient (v K P : ℝ) (_hv : v ≠ 0) :
    (0+spectralB 0 K P)/(0^2+v^2) = -2*P/v^2 := by
  simp [spectralB]


/-! R09: normalization and reconstruction of the geometric first integral. -/

theorem invariant_normalized_trace (a v q w : ℝ → ℝ) (K P b : ℝ)
    (ha : ∀ t, HasDerivAt a (v t) t) (hv : ∀ t, HasDerivAt v ((q t-K)*a t) t)
    (hq : ∀ t, HasDerivAt q (w t) t)
    (hw : ∀ t, HasDerivAt w (3*q t^2-4*K*q t-4*P) t)
    (he : ∀ t, w t^2 = spectralCubic K P (q t))
    (hn : ∀ t, a t ≠ 0 ∨ v t ≠ 0)
    (hab : a b = 0) (hqb : q b = 0) (t : ℝ) :
    (q t+spectralB (q t) K P)/(a t^2+v t^2) = -2*P/(v b)^2 := by
  have hi := invariant_global_zero a v q w K P b ha hv hq hw hab hqb
  have hd : ∀ x, HasDerivAt (fun y => (q y+spectralB (q y) K P)/(a y^2+v y^2)) 0 x :=
    fun x => invariant_trace_ratio_deriv a v q w x K P (ha x) (hv x) (hq x) (he x) (hi x) (hn x)
  rw [rigidity_global_const _ hd t b]
  simp [hab, hqb, spectralB]

theorem normalized_trace_energy (a v q K lam C : ℝ)
    (hl : lam ≠ 0) (hn : a^2+v^2 ≠ 0)
    (hq : q = -2*lam*a^2)
    (ht : (q+spectralB q K (lam*C))/(a^2+v^2) = -2*lam) :
    v^2 = C-K*a^2-lam*a^4 := by
  have h := (div_eq_iff hn).mp ht
  rw [hq] at h
  unfold spectralB at h
  have hz : (2*lam)*(v^2-(C-K*a^2-lam*a^4)) = 0 := by
    linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num) hl))

theorem normalized_potential_acceleration (a q K P C : ℝ)
    (hq : q = (-2*P/C)*a^2) :
    (q-K)*a = -K*a-2*(P/C)*a^3 := by
  rw [hq]
  ring

theorem normalized_product_recovery (P C : ℝ) (hC : C ≠ 0) :
    (P/C)*C = P := by
  exact div_mul_cancel₀ P hC


/-! R10: independent first-integral closure and normalized reconstruction. -/
theorem friedmann_first_integral_deriv (a v : ℝ → ℝ) (K L t : ℝ)
    (ha : HasDerivAt a (v t) t)
    (hv : HasDerivAt v (-K*a t-2*L*a t^3) t) :
    HasDerivAt (fun x => v x^2+K*a x^2+L*a x^4) 0 t := by
  have h := ((hv.pow 2).add ((ha.pow 2).const_mul K)).add ((ha.pow 4).const_mul L)
  convert h using 1
  ring

theorem friedmann_first_integral_global (a v : ℝ → ℝ) (K L b : ℝ)
    (ha : ∀ t, HasDerivAt a (v t) t)
    (hv : ∀ t, HasDerivAt v (-K*a t-2*L*a t^3) t)
    (hb : a b = 0) (t : ℝ) : v t^2 = v b^2-K*a t^2-L*a t^4 := by
  have h := rigidity_global_const (fun x => v x^2+K*a x^2+L*a x^4)
    (fun x => friedmann_first_integral_deriv a v K L x (ha x) (hv x)) t b
  rw [hb] at h
  linear_combination h

theorem normalized_geometry_reconstruction (a v q w : ℝ → ℝ) (K P b : ℝ)
    (ha : ∀ t, HasDerivAt a (v t) t) (hv : ∀ t, HasDerivAt v ((q t-K)*a t) t)
    (hq : ∀ t, HasDerivAt q (w t) t)
    (hw : ∀ t, HasDerivAt w (3*q t^2-4*K*q t-4*P) t)
    (he : ∀ t, w t^2 = spectralCubic K P (q t))
    (hn : ∀ t, a t ≠ 0 ∨ v t ≠ 0)
    (hab : a b = 0) (hqb : q b = 0) :
    ∀ t, q t = (-2*P/(v b)^2)*a t^2 ∧
      v t^2 = (v b)^2-K*a t^2-(P/(v b)^2)*a t^4 := by
  have hi := invariant_global_zero a v q w K P b ha hv hq hw hab hqb
  have hpot : ∀ t, q t = (-2*P/(v b)^2)*a t^2 := by
    intro t
    have hp := invariant_projection (a t) (v t) (q t) (w t) K P (he t) (hi t) (hn t)
    have ht := invariant_normalized_trace a v q w K P b ha hv hq hw he hn hab hqb t
    have hh := (div_eq_iff (phase_norm_nonzero _ _ (hn t))).mp ht
    have hz : (a t^2+v t^2)*(q t-(-2*P/(v b)^2)*a t^2) = 0 := by
      linear_combination hp + a t^2*hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (phase_norm_nonzero _ _ (hn t)))
  have hv' : ∀ t, HasDerivAt v (-K*a t-2*(P/(v b)^2)*a t^3) t := by
    intro t
    rw [← normalized_potential_acceleration (a t) (q t) K P ((v b)^2) (hpot t)]
    exact hv t
  intro t
  exact ⟨hpot t, friedmann_first_integral_global a v K (P/(v b)^2) b ha hv' hab t⟩


/-! R11: converse spectral construction from geometric dynamics. -/
theorem friedmann_spectral_second_jet (a v K L C : ℝ)
    (he : v^2 = C-K*a^2-L*a^4) :
    -4*L*(v^2+a*(-K*a-2*L*a^3)) =
      3*(-2*L*a^2)^2-4*K*(-2*L*a^2)-4*(L*C) := by
  linear_combination -4*L*he

theorem friedmann_spectral_first_deriv (a v : ℝ → ℝ) (L t : ℝ)
    (ha : HasDerivAt a (v t) t) :
    HasDerivAt (fun x => -2*L*a x^2) (-4*L*a t*v t) t := by
  convert (ha.pow 2).const_mul (-2*L) using 1
  ring

theorem friedmann_spectral_second_deriv (a v : ℝ → ℝ) (K L C t : ℝ)
    (ha : HasDerivAt a (v t) t)
    (hv : HasDerivAt v (-K*a t-2*L*a t^3) t)
    (he : v t^2 = C-K*a t^2-L*a t^4) :
    HasDerivAt (fun x => -4*L*a x*v x)
      (3*(-2*L*a t^2)^2-4*K*(-2*L*a t^2)-4*(L*C)) t := by
  have h := (ha.mul hv).const_mul (-4*L)
  have hj := friedmann_spectral_second_jet (a t) (v t) K L C he
  have hf : (fun x => -4*L*a x*v x) = (fun x => (-4*L)*(a x*v x)) := by
    funext x
    ring
  rw [hf, ← hj]
  convert h using 1
  ring

theorem friedmann_spectral_global_converse (a v : ℝ → ℝ) (K L C : ℝ)
    (ha : ∀ t, HasDerivAt a (v t) t)
    (hv : ∀ t, HasDerivAt v (-K*a t-2*L*a t^3) t)
    (he : ∀ t, v t^2 = C-K*a t^2-L*a t^4) :
    ∃ q w : ℝ → ℝ, ∀ t, q t = -2*L*a t^2 ∧
      HasDerivAt q (w t) t ∧ HasDerivAt w (3*q t^2-4*K*q t-4*(L*C)) t ∧
      w t^2 = spectralCubic K (L*C) (q t) := by
  refine ⟨fun t => -2*L*a t^2, fun t => -4*L*a t*v t, fun t => ?_⟩
  refine ⟨rfl, friedmann_spectral_first_deriv a v L t (ha t),
    friedmann_spectral_second_deriv a v K L C t (ha t) (hv t) (he t), ?_⟩
  change (-4*L*a t*v t)^2 = spectralCubic K (L*C) (-2*L*a t^2)
  unfold spectralCubic
  linear_combination kdv_energy_forward (a t) (v t) C K L (he t)


/-! R12: normalization obstruction and geometric observables. -/
theorem boundary_velocity_nonzero (a v : ℝ) (ha : a = 0)
    (hn : a ≠ 0 ∨ v ≠ 0) : v ≠ 0 := by
  exact hn.resolve_left (fun h => h ha)

theorem friedmann_positive_radiation (a v K L C : ℝ)
    (ha : a = 0) (hv : v ≠ 0)
    (he : v^2 = C-K*a^2-L*a^4) : 0 < C := by
  rw [ha] at he
  have hp : 0 < v^2 := sq_pos_of_ne_zero hv
  nlinarith

theorem friedmann_phase_nondegenerate (a v K L C : ℝ) (hC : C ≠ 0)
    (he : v^2 = C-K*a^2-L*a^4) : a ≠ 0 ∨ v ≠ 0 := by
  by_cases ha : a = 0
  · right
    intro hv
    apply hC
    rw [ha, hv] at he
    nlinarith
  · exact Or.inl ha

theorem geometric_scalar_curvature_reconstruction (a b K L : ℝ)
    (ha : a ≠ 0) (hb : b = -K*a-2*L*a^3) :
    6*(b+K*a)/a^3 = -12*L := by
  rw [hb]
  apply (div_eq_iff (pow_ne_zero 3 ha)).2
  ring

theorem geometric_scale_family (a v K L C c : ℝ) (hc : c ≠ 0)
    (he : v^2 = C-K*a^2-L*a^4) :
    (c*v)^2 = c^2*C-K*(c*a)^2-(L/c^2)*(c*a)^4 := by
  calc
    (c*v)^2 = c^2*(C-K*a^2-L*a^4) := by rw [mul_pow, he]
    _ = _ := by
      field_simp [hc]

theorem geometric_scale_potential (a L c : ℝ) (hc : c ≠ 0) :
    -2*(L/c^2)*(c*a)^2 = -2*L*a^2 := by
  field_simp [hc]

theorem geometric_scale_product (L C c : ℝ) (hc : c ≠ 0) :
    (L/c^2)*(c^2*C) = L*C := by
  field_simp [hc]

/-! R13: normalized equivalence at a nondegenerate common boundary. -/
theorem normalized_geometry_acceleration (a v q w : ℝ → ℝ) (K P b : ℝ)
    (ha : ∀ t, HasDerivAt a (v t) t) (hv : ∀ t, HasDerivAt v ((q t-K)*a t) t)
    (hq : ∀ t, HasDerivAt q (w t) t)
    (hw : ∀ t, HasDerivAt w (3*q t^2-4*K*q t-4*P) t)
    (he : ∀ t, w t^2 = spectralCubic K P (q t))
    (hn : ∀ t, a t ≠ 0 ∨ v t ≠ 0)
    (hab : a b = 0) (hqb : q b = 0) (t : ℝ) :
    HasDerivAt v (-K*a t-2*(P/(v b)^2)*a t^3) t := by
  rw [← normalized_potential_acceleration (a t) (q t) K P ((v b)^2)
    (normalized_geometry_reconstruction a v q w K P b ha hv hq hw he hn hab hqb t).1]
  exact hv t

theorem normalized_geometry_positive_C (a v : ℝ → ℝ) (b : ℝ)
    (hab : a b = 0) (hn : a b ≠ 0 ∨ v b ≠ 0) : 0 < (v b)^2 := by
  exact sq_pos_of_ne_zero (boundary_velocity_nonzero (a b) (v b) hab hn)

theorem normalized_geometry_curvature (a q K P C : ℝ) (ha : a ≠ 0)
    (hq : q = (-2*P/C)*a^2) :
    6*((q-K)*a+K*a)/a^3 = -12*(P/C) := by
  exact geometric_scalar_curvature_reconstruction a ((q-K)*a) K (P/C) ha
    (normalized_potential_acceleration a q K P C hq)


/-! R14: spectral rank-one structure and reconstruction of the stationary KdV jet. -/
theorem spectral_trace_nonzero (q w K P : ℝ) (hP : P ≠ 0)
    (he : w^2 = spectralCubic K P q) : q+spectralB q K P ≠ 0 := by
  intro ht
  have hb := spectralB_energy q w K P he
  have hB : spectralB q K P = -q := by linarith
  rw [hB] at hb
  have hq : q = 0 := by nlinarith [sq_nonneg w, sq_nonneg q]
  apply hP
  unfold spectralB at ht
  rw [hq] at ht
  linarith

theorem spectral_rank_one_determinant (q w K P : ℝ)
    (he : w^2 = spectralCubic K P q) :
    q*spectralB q K P-(w/2)^2 = 0 := by
  linear_combination -(1/4:ℝ)*spectralB_energy q w K P he

theorem spectral_boundary_velocity (w K P : ℝ)
    (he : w^2 = spectralCubic K P 0) : w = 0 := by
  unfold spectralCubic at he
  nlinarith

theorem spectral_boundary_acceleration (K P : ℝ) :
    3*(0:ℝ)^2-4*K*0-4*P = -4*P := by ring

theorem spectral_rank_one_evolution (q K P : ℝ) :
    (3*q^2-4*K*q-4*P)/2 = spectralB q K P+(q-K)*q := by
  unfold spectralB
  ring

theorem spectral_third_jet (q w K : ℝ) :
    3*(2*q*w)-4*K*w = (6*q-4*K)*w := by ring

theorem spectral_stationary_kdv_deriv (q : ℝ → ℝ) (t w K P : ℝ)
    (hq : HasDerivAt q w t) :
    HasDerivAt (fun x => 3*q x^2-4*K*q x-4*P) ((6*q t-4*K)*w) t := by
  convert (((hq.pow 2).const_mul 3).sub (hq.const_mul (4*K))).sub_const (4*P) using 1
  ring

theorem spectral_energy_defect_jet (q w K P : ℝ) :
    2*w*(3*q^2-4*K*q-4*P)-(6*q^2*w-8*K*q*w-8*P*w) = 0 := by ring

theorem spectral_energy_defect_deriv (q w : ℝ → ℝ) (K P t : ℝ)
    (hq : HasDerivAt q (w t) t)
    (hw : HasDerivAt w (3*q t^2-4*K*q t-4*P) t) :
    HasDerivAt (fun x => w x^2-spectralCubic K P (q x)) 0 t := by
  unfold spectralCubic
  convert (hw.pow 2).sub ((((hq.pow 3).const_mul 2).sub ((hq.pow 2).const_mul (4*K))).sub (hq.const_mul (8*P))) using 1
  ring

theorem spectral_energy_from_boundary (q w : ℝ → ℝ) (K P b : ℝ)
    (hq : ∀ t, HasDerivAt q (w t) t)
    (hw : ∀ t, HasDerivAt w (3*q t^2-4*K*q t-4*P) t)
    (hqb : q b = 0) (hwb : w b = 0) (t : ℝ) :
    w t^2 = spectralCubic K P (q t) := by
  have h := rigidity_global_const (fun x => w x^2-spectralCubic K P (q x))
    (fun x => spectral_energy_defect_deriv q w K P x (hq x) (hw x)) t b
  rw [hqb, hwb] at h
  unfold spectralCubic at h ⊢
  linear_combination h

theorem normalized_geometry_from_spectral_ode (a v q w : ℝ → ℝ) (K P b : ℝ)
    (ha : ∀ t, HasDerivAt a (v t) t) (hv : ∀ t, HasDerivAt v ((q t-K)*a t) t)
    (hq : ∀ t, HasDerivAt q (w t) t)
    (hw : ∀ t, HasDerivAt w (3*q t^2-4*K*q t-4*P) t)
    (hn : ∀ t, a t ≠ 0 ∨ v t ≠ 0)
    (hab : a b = 0) (hqb : q b = 0) (hwb : w b = 0) :
    ∀ t, q t = (-2*P/(v b)^2)*a t^2 ∧
      v t^2 = (v b)^2-K*a t^2-(P/(v b)^2)*a t^4 := by
  exact normalized_geometry_reconstruction a v q w K P b ha hv hq hw
    (spectral_energy_from_boundary q w K P b hq hw hqb hwb) hn hab hqb

/-! R17: remove the global geometric nondegeneracy hypothesis using the spectral trace. -/
theorem invariant_dual_square (a v q w K P : ℝ)
    (he : w^2 = spectralCubic K P q) :
    (w*v-2*a*spectralB q K P)^2 = 4*spectralB q K P*rigidityInvariant a v q w K P := by
  unfold rigidityInvariant
  linear_combination v^2*spectralB_energy q w K P he

theorem invariant_dual_alignment (a v q w K P : ℝ)
    (he : w^2 = spectralCubic K P q) (hi : rigidityInvariant a v q w K P = 0) :
    w*v = 2*a*spectralB q K P := by
  have h := invariant_dual_square a v q w K P he
  rw [hi, mul_zero] at h
  nlinarith

theorem invariant_projection_unconditional (a v q w K P : ℝ)
    (he : w^2 = spectralCubic K P q) (hi : rigidityInvariant a v q w K P = 0) :
    q*v^2 = spectralB q K P*a^2 := by
  linear_combination -(v/2)*invariant_alignment a v q w K P he hi +
    (a/2)*invariant_dual_alignment a v q w K P he hi

theorem invariant_trace_unconditional (a v q w K P : ℝ)
    (he : w^2 = spectralCubic K P q) (hi : rigidityInvariant a v q w K P = 0) :
    w*(a^2+v^2) = 2*a*v*(q+spectralB q K P) := by
  linear_combination a*invariant_alignment a v q w K P he hi +
    v*invariant_dual_alignment a v q w K P he hi

theorem inverse_trace_ratio_deriv (a v q w : ℝ → ℝ) (t K P : ℝ)
    (ha : HasDerivAt a (v t) t) (hv : HasDerivAt v ((q t-K)*a t) t)
    (hq : HasDerivAt q (w t) t) (hP : P ≠ 0)
    (he : w t^2 = spectralCubic K P (q t))
    (hi : rigidityInvariant (a t) (v t) (q t) (w t) K P = 0) :
    HasDerivAt (fun x => (a x^2+v x^2)/(q x+spectralB (q x) K P)) 0 t := by
  have hn : HasDerivAt (fun x => a x^2+v x^2)
      (2*a t*v t+2*v t*((q t-K)*a t)) t := by
    convert (ha.pow 2).add (hv.pow 2) using 1
    ring
  have hd := hq.add (spectralB_deriv q t (w t) K P hq)
  have h := hn.div hd (spectral_trace_nonzero (q t) (w t) K P hP he)
  have hz : (2*a t*v t+2*v t*((q t-K)*a t))*(q t+spectralB (q t) K P)-
      (a t^2+v t^2)*(w t+(q t-K)*w t) = 0 := by
    linear_combination -(1+q t-K)*invariant_trace_unconditional (a t) (v t) (q t) (w t) K P he hi
  convert h using 1
  simp [hz]

theorem inverse_trace_global (a v q w : ℝ → ℝ) (K P b : ℝ)
    (ha : ∀ t, HasDerivAt a (v t) t) (hv : ∀ t, HasDerivAt v ((q t-K)*a t) t)
    (hq : ∀ t, HasDerivAt q (w t) t)
    (hw : ∀ t, HasDerivAt w (3*q t^2-4*K*q t-4*P) t)
    (he : ∀ t, w t^2 = spectralCubic K P (q t)) (hP : P ≠ 0)
    (hab : a b = 0) (hqb : q b = 0) (t : ℝ) :
    (a t^2+v t^2)/(q t+spectralB (q t) K P) = (v b)^2/(-2*P) := by
  have hi := invariant_global_zero a v q w K P b ha hv hq hw hab hqb
  have hd := fun x => inverse_trace_ratio_deriv a v q w x K P (ha x) (hv x) (hq x) hP (he x) (hi x)
  rw [rigidity_global_const _ hd t b]
  simp [hab, hqb, spectralB]

theorem boundary_implies_global_nondegeneracy (a v q w : ℝ → ℝ) (K P b : ℝ)
    (ha : ∀ t, HasDerivAt a (v t) t) (hv : ∀ t, HasDerivAt v ((q t-K)*a t) t)
    (hq : ∀ t, HasDerivAt q (w t) t)
    (hw : ∀ t, HasDerivAt w (3*q t^2-4*K*q t-4*P) t)
    (he : ∀ t, w t^2 = spectralCubic K P (q t)) (hP : P ≠ 0)
    (hab : a b = 0) (hqb : q b = 0) (hvb : v b ≠ 0) (t : ℝ) : a t ≠ 0 ∨ v t ≠ 0 := by
  by_cases h : a t = 0
  · right
    intro hv0
    have ht := inverse_trace_global a v q w K P b ha hv hq hw he hP hab hqb t
    rw [h, hv0] at ht
    have hz : (v b)^2/(-2*P) = 0 := by simpa using ht.symm
    exact (div_ne_zero (pow_ne_zero 2 hvb) (mul_ne_zero (by norm_num) hP)) hz
  · exact Or.inl h

theorem geometry_from_local_boundary_data (a v q w : ℝ → ℝ) (K P b : ℝ)
    (ha : ∀ t, HasDerivAt a (v t) t) (hv : ∀ t, HasDerivAt v ((q t-K)*a t) t)
    (hq : ∀ t, HasDerivAt q (w t) t)
    (hw : ∀ t, HasDerivAt w (3*q t^2-4*K*q t-4*P) t)
    (hP : P ≠ 0) (hab : a b = 0) (hqb : q b = 0) (hwb : w b = 0) (hvb : v b ≠ 0) :
    ∀ t, q t = (-2*P/(v b)^2)*a t^2 ∧
      v t^2 = (v b)^2-K*a t^2-(P/(v b)^2)*a t^4 := by
  have he := spectral_energy_from_boundary q w K P b hq hw hqb hwb
  exact normalized_geometry_reconstruction a v q w K P b ha hv hq hw he
    (boundary_implies_global_nondegeneracy a v q w K P b ha hv hq hw he hP hab hqb hvb) hab hqb

/-! R18: identifiability and scaling from the full rank-one spectral jet. -/
theorem normalized_jet_matrix (a v q w K P s : ℝ)
    (hn : a ≠ 0 ∨ v ≠ 0) (he : w^2 = spectralCubic K P q)
    (hi : rigidityInvariant a v q w K P = 0)
    (ht : q+spectralB q K P = s*(a^2+v^2)) :
    q = s*a^2 ∧ w = 2*s*a*v ∧ spectralB q K P = s*v^2 := by
  have hp := invariant_projection_unconditional a v q w K P he hi
  have hw := invariant_trace_unconditional a v q w K P he hi
  rw [ht] at hw
  have hq0 : (a^2+v^2)*(q-s*a^2) = 0 := by linear_combination hp+a^2*ht
  have hw0 : (a^2+v^2)*(w-2*s*a*v) = 0 := by linear_combination hw
  have hq := sub_eq_zero.mp ((mul_eq_zero.mp hq0).resolve_left (phase_norm_nonzero _ _ hn))
  have hww := sub_eq_zero.mp ((mul_eq_zero.mp hw0).resolve_left (phase_norm_nonzero _ _ hn))
  exact ⟨hq, hww, by linear_combination ht-hq⟩

theorem normalized_jet_global (a v q w : ℝ → ℝ) (K P b : ℝ)
    (ha : ∀ t, HasDerivAt a (v t) t) (hv : ∀ t, HasDerivAt v ((q t-K)*a t) t)
    (hq : ∀ t, HasDerivAt q (w t) t)
    (hw : ∀ t, HasDerivAt w (3*q t^2-4*K*q t-4*P) t)
    (he : ∀ t, w t^2 = spectralCubic K P (q t))
    (hn : ∀ t, a t ≠ 0 ∨ v t ≠ 0) (hab : a b = 0) (hqb : q b = 0) (t : ℝ) :
    q t = (-2*P/(v b)^2)*a t^2 ∧
    w t = 2*(-2*P/(v b)^2)*a t*v t ∧
    spectralB (q t) K P = (-2*P/(v b)^2)*v t^2 := by
  exact normalized_jet_matrix (a t) (v t) (q t) (w t) K P _ (hn t) (he t)
    (invariant_global_zero a v q w K P b ha hv hq hw hab hqb t)
    ((div_eq_iff (phase_norm_nonzero _ _ (hn t))).mp
      (invariant_normalized_trace a v q w K P b ha hv hq hw he hn hab hqb t))

theorem spectral_scale_velocity (a v L c : ℝ) (hc : c ≠ 0) :
    -4*(L/c^2)*(c*a)*(c*v) = -4*L*a*v := by field_simp [hc]

theorem spectral_scale_acceleration (a K L c : ℝ) (hc : c ≠ 0) :
    -K*(c*a)-2*(L/c^2)*(c*a)^3 = c*(-K*a-2*L*a^3) := by field_simp [hc]

theorem normalized_square_identifiability (a1 a2 C1 C2 P : ℝ)
    (hP : P ≠ 0) (h1 : C1 ≠ 0) (h2 : C2 ≠ 0)
    (h : (-2*P/C1)*a1^2 = (-2*P/C2)*a2^2) : C2*a1^2 = C1*a2^2 := by
  have hh := h
  field_simp [h1,h2,hP] at hh
  linear_combination -hh

theorem normalized_cross_identifiability (a1 a2 v1 v2 C1 C2 P : ℝ)
    (hP : P ≠ 0) (h1 : C1 ≠ 0) (h2 : C2 ≠ 0)
    (h : (-2*P/C1)*a1*v1 = (-2*P/C2)*a2*v2) : C2*a1*v1 = C1*a2*v2 := by
  field_simp [h1,h2,hP] at h
  linear_combination -h

/-! R19: boundary jets, sign restrictions and turning points. -/
theorem spectral_boundary_B (K P : ℝ) : spectralB 0 K P = -2*P := by simp [spectralB]

theorem spectral_boundary_trace (K P : ℝ) : 0+spectralB 0 K P = -2*P := by simp [spectralB]

theorem normalized_potential_sign (a C P q : ℝ) (hC : 0 < C) (hP : 0 < P)
    (hq : q = (-2*P/C)*a^2) : q ≤ 0 := by
  rw [hq]
  exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) hC.le) (sq_nonneg a)

theorem normalized_potential_zero_iff (a C P q : ℝ) (hC : C ≠ 0) (hP : P ≠ 0)
    (hq : q = (-2*P/C)*a^2) : q = 0 ↔ a = 0 := by
  rw [hq]
  constructor
  · intro h
    have hs := (mul_eq_zero.mp h).resolve_left (div_ne_zero (mul_ne_zero (by norm_num) hP) hC)
    nlinarith
  · intro h
    simp [h]

theorem spectral_turning_factor (q w K P : ℝ) (hq : q ≠ 0) (hw : w = 0)
    (he : w^2 = spectralCubic K P q) : q^2-2*K*q-4*P = 0 := by
  rw [hw] at he
  unfold spectralCubic at he
  have hz : (2*q)*(q^2-2*K*q-4*P) = 0 := by linear_combination -he
  exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num) hq)

theorem spectral_turning_discriminant (q K P : ℝ) (h : q^2-2*K*q-4*P = 0) :
    (q-K)^2 = K^2+4*P := by linear_combination h

theorem spectral_turning_acceleration (q K P : ℝ) (h : q^2-2*K*q-4*P = 0) :
    3*q^2-4*K*q-4*P = 2*q*(q-K) := by linear_combination h

theorem geometric_turning_nonzero (a v K L C : ℝ) (hC : C ≠ 0) (hv : v = 0)
    (he : v^2 = C-K*a^2-L*a^4) : a ≠ 0 := by
  exact (friedmann_phase_nondegenerate a v K L C hC he).resolve_right (fun h => h hv)

theorem geometric_turning_discriminant (a K L C : ℝ) (he : C-K*a^2-L*a^4 = 0) :
    (K+2*L*a^2)^2 = K^2+4*L*C := by linear_combination -4*L*he

/-! R20: explicit obstructions to removing the coupling or normalization. -/
theorem zero_geometry_coupling_counterexample (q K : ℝ) : (q-K)*0 = 0 := by ring

theorem zero_geometry_cannot_reconstruct (q : ℝ) (hq : q ≠ 0) :
    ¬ ∃ s : ℝ, q = s*(0:ℝ)^2 := by
  rintro ⟨s,hs⟩
  apply hq
  simpa using hs

theorem zero_spectral_product_degeneracy (K : ℝ) :
    spectralCubic K 0 0 = 0 ∧ spectralB 0 K 0 = 0 := by norm_num [spectralCubic,spectralB]

theorem zero_potential_loses_radiation (C1 C2 : ℝ) :
    ∀ q : ℝ, spectralCubic 0 (0*C1) q = spectralCubic 0 (0*C2) q := by intro q; simp

theorem distinct_normalizations_same_product :
    (1:ℝ)*4 = 2*2 ∧ (1:ℝ) ≠ 2 ∧ (4:ℝ) ≠ 2 := by norm_num

theorem stationary_constant_without_boundary :
    (0:ℝ)^2 = spectralCubic 0 1 2 ∧ 3*(2:ℝ)^2-4*0*2-4*1 ≠ 0 := by norm_num [spectralCubic]

theorem stationary_ode_without_energy_boundary :
    3*(2:ℝ)^2-4*0*2-4*3 = 0 ∧ (0:ℝ)^2 ≠ spectralCubic 0 3 2 := by norm_num [spectralCubic]


/-! R21: local boundary data determine the full normalized spectral jet. -/
theorem local_boundary_full_jet (a v q w : ℝ → ℝ) (K P b : ℝ)
    (ha : ∀ t, HasDerivAt a (v t) t) (hv : ∀ t, HasDerivAt v ((q t-K)*a t) t)
    (hq : ∀ t, HasDerivAt q (w t) t)
    (hw : ∀ t, HasDerivAt w (3*q t^2-4*K*q t-4*P) t)
    (hP : P ≠ 0) (hab : a b = 0) (hqb : q b = 0) (hwb : w b = 0)
    (hvb : v b ≠ 0) (t : ℝ) :
    q t = (-2*P/(v b)^2)*a t^2 ∧
    w t = 2*(-2*P/(v b)^2)*a t*v t ∧
    spectralB (q t) K P = (-2*P/(v b)^2)*v t^2 := by
  have he := spectral_energy_from_boundary q w K P b hq hw hqb hwb
  exact normalized_jet_global a v q w K P b ha hv hq hw he
    (boundary_implies_global_nondegeneracy a v q w K P b ha hv hq hw he hP hab hqb hvb) hab hqb t

theorem local_boundary_zero_equivalence (a v q w : ℝ → ℝ) (K P b : ℝ)
    (ha : ∀ t, HasDerivAt a (v t) t) (hv : ∀ t, HasDerivAt v ((q t-K)*a t) t)
    (hq : ∀ t, HasDerivAt q (w t) t)
    (hw : ∀ t, HasDerivAt w (3*q t^2-4*K*q t-4*P) t)
    (hP : P ≠ 0) (hab : a b = 0) (hqb : q b = 0) (hwb : w b = 0)
    (hvb : v b ≠ 0) (t : ℝ) : q t = 0 ↔ a t = 0 := by
  exact normalized_potential_zero_iff (a t) ((v b)^2) P (q t)
    (pow_ne_zero 2 hvb) hP (local_boundary_full_jet a v q w K P b ha hv hq hw hP hab hqb hwb hvb t).1

/-! R22–R25: intrinsic spectral amplitude, residual rigidity and limits.
No identification with an independently specified physical metric is asserted. -/
theorem intrinsic_log_derivative (q w z K P : ℝ) (hq : q ≠ 0)
    (he : w^2 = spectralCubic K P q) (hz : z = 3*q^2-4*K*q-4*P) :
    z/(2*q)-w^2/(4*q^2) = q-K := by
  have h := spectral_square_root_linear_equation q w z K P he hz
  field_simp [hq]
  nlinarith

theorem intrinsic_riccati_jet (q w z K P : ℝ) (hq : q ≠ 0)
    (he : w^2 = spectralCubic K P q) (hz : z = 3*q^2-4*K*q-4*P) :
    (z*q-w^2)/(2*q^2)+(w/(2*q))^2 = q-K := by
  have h := intrinsic_log_derivative q w z K P hq he hz
  calc
    _ = z/(2*q)-w^2/(4*q^2) := by field_simp [hq]; ring
    _ = _ := h

theorem intrinsic_riccati_hasDerivAt (q w : ℝ → ℝ) (K P t : ℝ)
    (hq : HasDerivAt q (w t) t)
    (hw : HasDerivAt w (3*q t^2-4*K*q t-4*P) t)
    (hn : q t ≠ 0) (he : w t^2 = spectralCubic K P (q t)) :
    HasDerivAt (fun x => w x/(2*q x)) (q t-K-(w t/(2*q t))^2) t := by
  have hd := hw.div (hq.const_mul 2) (mul_ne_zero (by norm_num) hn)
  convert hd using 1
  have h := intrinsic_riccati_jet (q t) (w t) (3*q t^2-4*K*q t-4*P) K P hn he rfl
  calc
    _ = ( (3*q t^2-4*K*q t-4*P)*q t-w t^2)/(2*q t^2) := by linarith only [h]
    _ = _ := by field_simp [hn]

theorem amplitude_residual_identity (a v d q w z s K P : ℝ)
    (ha : q = s*a^2) (hv : w = 2*s*a*v) (hd : z = 2*s*(v^2+a*d))
    (he : w^2 = spectralCubic K P q) (hz : z = 3*q^2-4*K*q-4*P) :
    4*s^2*a^3*(d-(q-K)*a) = 0 := by
  have h := spectral_square_root_linear_equation q w z K P he hz
  rw [ha, hv, hd] at h
  rw [ha]
  linear_combination h

theorem amplitude_coupling_off_zero (a v d q w z s K P : ℝ)
    (ha : a ≠ 0) (hs : s ≠ 0) (h : q = s*a^2)
    (hv : w = 2*s*a*v) (hd : z = 2*s*(v^2+a*d))
    (he : w^2 = spectralCubic K P q) (hz : z = 3*q^2-4*K*q-4*P) :
    d = (q-K)*a :=
  spectral_root_acceleration_without_curvature a v d q w z K P s ha hs h hv hd he hz

theorem amplitude_square_deriv (a : ℝ → ℝ) (s v t : ℝ)
    (ha : HasDerivAt a v t) :
    HasDerivAt (fun x => s*a x^2) (2*s*a t*v) t := by
  convert (ha.pow 2).const_mul s using 1
  ring

theorem amplitude_square_second_deriv (a v : ℝ → ℝ) (s d t : ℝ)
    (ha : HasDerivAt a (v t) t) (hv : HasDerivAt v d t) :
    HasDerivAt (fun x => 2*s*a x*v x) (2*s*(v t^2+a t*d)) t := by
  convert (ha.mul hv).const_mul (2*s) using 1
  · funext x
    change 2*s*a x*v x = (2*s)*(a x*v x)
    ring
  · ring

theorem amplitude_normalization_unique (a q s r : ℝ) (ha : a ≠ 0)
    (hs : q = s*a^2) (hr : q = r*a^2) : s = r := by
  have h : (s-r)*a^2 = 0 := by linear_combination hr-hs
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (pow_ne_zero 2 ha))

theorem intrinsic_boundary_scale_sign (s P v : ℝ) (_hv : v ≠ 0)
    (h : s*v^2 = -2*P) : s*P = -(s*v)^2/2 := by
  linear_combination (s/2)*h

theorem intrinsic_boundary_scale_nonzero (s P v : ℝ) (hP : P ≠ 0)
    (h : s*v^2 = -2*P) : s ≠ 0 := by
  intro hs
  rw [hs, zero_mul] at h
  apply hP
  linarith

theorem intrinsic_boundary_velocity_nonzero (s P v : ℝ) (hP : P ≠ 0)
    (h : s*v^2 = -2*P) : v ≠ 0 := by
  intro hv
  rw [hv] at h
  simp at h
  exact hP h

theorem independent_geometry_not_forced (q K : ℝ) :
    ∃ a d : ℝ, a ≠ 0 ∧ d ≠ (q-K)*a := by
  refine ⟨1, q-K+1, one_ne_zero, ?_⟩
  intro h
  linarith

theorem independent_geometry_same_spectral_jet (q w K P : ℝ)
    (he : w^2 = spectralCubic K P q) :
    ∃ a d : ℝ, w^2 = spectralCubic K P q ∧ a ≠ 0 ∧ d ≠ (q-K)*a := by
  obtain ⟨a,d,ha,hd⟩ := independent_geometry_not_forced q K
  exact ⟨a,d,he,ha,hd⟩


/-! R28–R31: rank-one charts, transition, regular boundary and differential lift.
The chart factors are pointwise; global differentiable gluing is not assumed proved. -/
theorem chart_cover (x z : ℝ) (ht : x+z ≠ 0) : x ≠ 0 ∨ z ≠ 0 := by
  by_cases hx : x = 0
  · right
    intro hz
    apply ht
    simp [hx,hz]
  · exact Or.inl hx

theorem chart_x_reconstruct (x y z : ℝ) (hx : x ≠ 0) (hd : x*z=y^2) : z=y^2/x := by
  apply (eq_div_iff hx).2
  nlinarith only [hd]

theorem chart_z_reconstruct (x y z : ℝ) (hz : z ≠ 0) (hd : x*z=y^2) : x=y^2/z := by
  exact (eq_div_iff hz).2 hd

theorem chart_x_factor (x y z s a : ℝ) (ha : a ≠ 0) (hs : s ≠ 0)
    (hx : x=s*a^2) (hd : x*z=y^2) : z=s*(y/(s*a))^2 := by
  rw [hx] at hd
  field_simp [hs,ha]
  linear_combination hd

theorem chart_z_factor (x y z s v : ℝ) (hv : v ≠ 0) (hs : s ≠ 0)
    (hz : z=s*v^2) (hd : x*z=y^2) : x=s*(y/(s*v))^2 := by
  rw [hz] at hd
  field_simp [hs,hv]
  linear_combination hd

theorem chart_cross_factor (s a y : ℝ) (hs : s ≠ 0) (ha : a ≠ 0) :
    s*a*(y/(s*a))=y := by field_simp [hs,ha]

theorem chart_transition (s a v : ℝ) (hs : s ≠ 0) (ha : a ≠ 0) (hv : v ≠ 0) :
    (s*a*v)/(s*a)=v ∧ (s*a*v)/(s*v)=a := by
  constructor <;> field_simp [hs,ha,hv]

theorem chart_factor_sign_unique (s a b : ℝ) (hs : s ≠ 0) (h : s*a^2=s*b^2) :
    a=b ∨ a= -b := by
  have hh : (a-b)*(a+b)=0 := by
    have h' : s*(a^2-b^2)=0 := by linear_combination h
    have h'' := (mul_eq_zero.mp h').resolve_left hs
    linear_combination h''
  rcases mul_eq_zero.mp hh with h₁ | h₂
  · left; linarith
  · right; linarith

theorem chart_pair_sign_unique (s a v b u : ℝ) (hs : s ≠ 0) (ha : a ≠ 0)
    (hx : s*a^2=s*b^2) (hy : s*a*v=s*b*u) :
    (a=b ∧ v=u) ∨ (a= -b ∧ v= -u) := by
  rcases chart_factor_sign_unique s a b hs hx with h | h
  · left
    refine ⟨h, ?_⟩
    rw [← h] at hy
    have hh : (s*a)*(v-u)=0 := by linear_combination hy
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (mul_ne_zero hs ha))
  · right
    refine ⟨h, ?_⟩
    have hb : b = -a := by linarith
    rw [hb] at hy
    have hh : (s*a)*(v+u)=0 := by linear_combination hy
    have hh' := (mul_eq_zero.mp hh).resolve_left (mul_ne_zero hs ha)
    linarith

theorem chart_boundary_regular (K P : ℝ) (hP : P ≠ 0) : spectralB 0 K P ≠ 0 := by
  unfold spectralB
  intro h
  apply hP
  linarith

theorem chart_boundary_factor (K P s v : ℝ) (h : s*v^2= -2*P) :
    spectralB 0 K P=s*v^2 := by unfold spectralB; linarith

theorem chart_boundary_amplitude (s v : ℝ) : (0:ℝ)/(s*v)=0 := by simp

theorem chart_boundary_derivative (s v P : ℝ) (hs : s ≠ 0) (hv : v ≠ 0)
    (h : s*v^2= -2*P) : (-2*P)/(s*v)=v := by
  apply (div_eq_iff (mul_ne_zero hs hv)).2
  nlinarith only [h]

theorem chart_x_differential_lift (s a d k : ℝ) (hs : s ≠ 0) (ha : a ≠ 0)
    (h : s*a*d=k*s*a^2) : d=k*a := by
  have hh : (s*a)*(d-k*a)=0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (mul_ne_zero hs ha))

theorem chart_z_differential_lift (s a v d k : ℝ) (hs : s ≠ 0) (hv : v ≠ 0)
    (h : s*v*d=k*s*a*v) : d=k*a := by
  have hh : (s*v)*(d-k*a)=0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (mul_ne_zero hs hv))

theorem chart_global_jet_lift (s a v A V k : ℝ) (hs : s ≠ 0)
    (hn : a ≠ 0 ∨ v ≠ 0)
    (hx : 2*s*a*A=2*s*a*v)
    (hy : s*(A*v+a*V)=s*(v^2+k*a^2))
    (hz : 2*s*v*V=2*k*s*a*v) : A=v ∧ V=k*a := by
  rcases hn with ha | hv
  · have hA : A=v := by
      have hh : (s*a)*(A-v)=0 := by linear_combination hx/2
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (mul_ne_zero hs ha))
    refine ⟨hA, ?_⟩
    rw [hA] at hy
    apply chart_x_differential_lift s a V k hs ha
    linear_combination hy
  · have hV : V=k*a := by
      apply chart_z_differential_lift s a v V k hs hv
      linear_combination hz/2
    refine ⟨?_, hV⟩
    rw [hV] at hy
    have hh : (s*v)*(A-v)=0 := by linear_combination hy
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (mul_ne_zero hs hv))

theorem spectral_chart_cover (q w K P : ℝ) (hP : P ≠ 0)
    (he : w^2=spectralCubic K P q) : q ≠ 0 ∨ spectralB q K P ≠ 0 :=
  chart_cover q (spectralB q K P) (spectral_trace_nonzero q w K P hP he)

theorem spectral_chart_determinant (q w K P : ℝ) (he : w^2=spectralCubic K P q) :
    q*spectralB q K P=(w/2)^2 := by
  have h := spectral_rank_one_determinant q w K P he
  linarith

theorem spectral_factor_nondegenerate (q w K P s a v : ℝ) (hP : P ≠ 0)
    (he : w^2=spectralCubic K P q) (hx : q=s*a^2) (hz : spectralB q K P=s*v^2) :
    a ≠ 0 ∨ v ≠ 0 := by
  by_cases ha : a = 0
  · right
    intro hv
    apply spectral_trace_nonzero q w K P hP he
    calc
      q + spectralB q K P = s*a^2 + s*v^2 := congrArg₂ (· + ·) hx hz
      _ = 0 := by simp [ha, hv]
  · exact Or.inl ha

/-! R33: pointwise real factor existence for the nonzero rank-one matrix. -/
theorem rank_one_trace_sign_x (x y z : ℝ) (hd : x*z=y^2) (ht : 0 < x+z) : 0 ≤ x := by
  by_contra h
  have hx : x < 0 := lt_of_not_ge h
  have hz : 0 < z := by linarith
  have hh := mul_neg_of_neg_of_pos hx hz
  nlinarith [sq_nonneg y]

theorem rank_one_trace_sign_z (x y z : ℝ) (hd : x*z=y^2) (ht : 0 < x+z) : 0 ≤ z := by
  apply rank_one_trace_sign_x z y x
  · nlinarith only [hd]
  · linarith

theorem rank_one_positive_factor (x y z : ℝ) (hd : x*z=y^2) (ht : 0 < x+z) :
    ∃ a v : ℝ, x=a^2 ∧ y=a*v ∧ z=v^2 := by
  have hx := rank_one_trace_sign_x x y z hd ht
  have hz := rank_one_trace_sign_z x y z hd ht
  by_cases h : x=0
  · have hy : y=0 := by rw [h, zero_mul] at hd; nlinarith
    exact ⟨0, Real.sqrt z, by simp [h], by simp [hy], (Real.sq_sqrt hz).symm⟩
  · have ha : Real.sqrt x ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (lt_of_le_of_ne hx (Ne.symm h)))
    have hh := chart_x_factor x y z 1 (Real.sqrt x) ha one_ne_zero (by simpa using (Real.sq_sqrt hx).symm) hd
    refine ⟨Real.sqrt x, y/Real.sqrt x, (Real.sq_sqrt hx).symm, ?_, ?_⟩
    · field_simp [ha]
    · simpa using hh

theorem rank_one_signed_factor (x y z s : ℝ) (hs : s ≠ 0) (hd : x*z=y^2)
    (ht : 0 < (x+z)/s) : ∃ a v : ℝ, x=s*a^2 ∧ y=s*a*v ∧ z=s*v^2 := by
  have hd' : (x/s)*(z/s)=(y/s)^2 := by field_simp [hs]; nlinarith only [hd]
  have ht' : 0 < x/s+z/s := by rw [← add_div]; exact ht
  obtain ⟨a,v,ha,hav,hv⟩ := rank_one_positive_factor (x/s) (y/s) (z/s) hd' ht'
  refine ⟨a,v,?_,?_,?_⟩
  · have h := (div_eq_iff hs).mp ha; nlinarith only [h]
  · have h := (div_eq_iff hs).mp hav; nlinarith only [h]
  · have h := (div_eq_iff hs).mp hv; nlinarith only [h]

/-! R34: factor uniqueness without a preferred chart. -/
theorem rank_one_factor_unique (s a v r u : ℝ) (hs : s ≠ 0)
    (hn : a ≠ 0 ∨ v ≠ 0) (hx : s*a^2=s*r^2) (hy : s*a*v=s*r*u)
    (hz : s*v^2=s*u^2) : (a=r ∧ v=u) ∨ (a= -r ∧ v= -u) := by
  rcases hn with ha | hv
  · exact chart_pair_sign_unique s a v r u hs ha hx hy
  · have hy' : s*v*a=s*u*r := by nlinarith only [hy]
    rcases chart_pair_sign_unique s v a u r hs hv hz hy' with h | h
    · exact Or.inl ⟨h.2,h.1⟩
    · exact Or.inr ⟨h.2,h.1⟩

theorem rank_one_factor_boundary (s a v P : ℝ) (hs : s ≠ 0) (hP : P ≠ 0)
    (hx : 0=s*a^2) (hz : -2*P=s*v^2) : a=0 ∧ v ≠ 0 := by
  constructor
  · have h := (mul_eq_zero.mp hx.symm).resolve_left hs
    nlinarith
  · intro h
    rw [h] at hz
    apply hP
    linarith

/-! R35: lift a differentiable matrix factor to the linear system. -/
theorem rank_one_factor_derivative (a v q w : ℝ → ℝ) (s K P t A V : ℝ)
    (hs : s ≠ 0) (hP : P ≠ 0)
    (ha : HasDerivAt a A t) (hv : HasDerivAt v V t)
    (hq : HasDerivAt q (w t) t)
    (hw : HasDerivAt w (3*q t^2-4*K*q t-4*P) t)
    (he : w t^2=spectralCubic K P (q t))
    (hx : ∀ x, q x=s*a x^2) (hy : ∀ x, w x=2*s*a x*v x)
    (hz : ∀ x, spectralB (q x) K P=s*v x^2) : A=v t ∧ V=(q t-K)*a t := by
  have fx : q = (fun x => s*a x^2) := funext hx
  have fy : w = (fun x => 2*s*a x*v x) := funext hy
  have fz : (fun x => spectralB (q x) K P) = (fun x => s*v x^2) := funext hz
  have dx : HasDerivAt (fun x => s*a x^2) (2*s*a t*A) t := by
    convert (ha.pow 2).const_mul s using 1
    ring
  have dy : HasDerivAt (fun x => 2*s*a x*v x) (2*s*A*v t+2*s*a t*V) t := by
    convert (ha.const_mul (2*s)).mul hv using 1
  have dz : HasDerivAt (fun x => s*v x^2) (2*s*v t*V) t := by
    convert (hv.pow 2).const_mul s using 1
    ring
  rw [← fx] at dx
  rw [← fy] at dy
  rw [← fz] at dz
  have ex := dx.unique hq
  have ey := dy.unique hw
  have ez := dz.unique (spectralB_deriv q t (w t) K P hq)
  have hn := spectral_factor_nondegenerate (q t) (w t) K P s (a t) (v t) hP he (hx t) (hz t)
  apply chart_global_jet_lift s (a t) (v t) A V (q t-K) hs hn
  · rw [hy t] at ex
    nlinarith only [ex]
  · have h := spectral_rank_one_evolution (q t) K P
    rw [hz t] at h
    have hh : (q t-K)*q t = (q t-K)*(s*a t^2) := congrArg (fun z : ℝ => (q t-K)*z) (hx t)
    nlinarith only [ey,h,hh]
  · rw [hy t] at ez
    nlinarith only [ez]

theorem rank_one_global_differential_lift (a v q w A V : ℝ → ℝ) (s K P : ℝ)
    (hs : s ≠ 0) (hP : P ≠ 0)
    (ha : ∀ t, HasDerivAt a (A t) t) (hv : ∀ t, HasDerivAt v (V t) t)
    (hq : ∀ t, HasDerivAt q (w t) t)
    (hw : ∀ t, HasDerivAt w (3*q t^2-4*K*q t-4*P) t)
    (he : ∀ t, w t^2=spectralCubic K P (q t))
    (hx : ∀ t, q t=s*a t^2) (hy : ∀ t, w t=2*s*a t*v t)
    (hz : ∀ t, spectralB (q t) K P=s*v t^2) :
    ∀ t, HasDerivAt a (v t) t ∧ HasDerivAt v ((q t-K)*a t) t := by
  intro t
  obtain ⟨hA,hV⟩ := rank_one_factor_derivative a v q w s K P t (A t) (V t) hs hP (ha t) (hv t) (hq t) (hw t) (he t) hx hy hz
  exact ⟨hA ▸ ha t,hV ▸ hv t⟩

/-! R36: reduction of intrinsic existence to the linear initial value problem. -/
theorem intrinsic_ivp_reconstruction (q w : ℝ → ℝ) (K P b : ℝ)
    (hP : P ≠ 0) (hq : ∀ t, HasDerivAt q (w t) t)
    (hw : ∀ t, HasDerivAt w (3*q t^2-4*K*q t-4*P) t)
    (hqb : q b=0) (hwb : w b=0)
    (hex : ∃ a v : ℝ → ℝ, a b=0 ∧ v b=1 ∧
      (∀ t, HasDerivAt a (v t) t) ∧ (∀ t, HasDerivAt v ((q t-K)*a t) t)) :
    ∃ a v : ℝ → ℝ, a b=0 ∧ v b=1 ∧
      (∀ t, HasDerivAt a (v t) t) ∧ (∀ t, HasDerivAt v ((q t-K)*a t) t) ∧
      (∀ t, q t= -2*P*a t^2 ∧ v t^2=1-K*a t^2-P*a t^4) := by
  obtain ⟨a,v,hab,hvb,ha,hv⟩ := hex
  have hn : v b ≠ 0 := by rw [hvb]; exact one_ne_zero
  have h := geometry_from_local_boundary_data a v q w K P b ha hv hq hw hP hab hqb hwb hn
  refine ⟨a,v,hab,hvb,ha,hv,fun t => ?_⟩
  simpa [hvb] using h t

theorem intrinsic_ivp_unique (a v r u q w : ℝ → ℝ) (K P b : ℝ)
    (hP : P ≠ 0) (hq : ∀ t, HasDerivAt q (w t) t)
    (hw : ∀ t, HasDerivAt w (3*q t^2-4*K*q t-4*P) t)
    (hqb : q b=0) (hwb : w b=0)
    (ha : ∀ t, HasDerivAt a (v t) t) (hv : ∀ t, HasDerivAt v ((q t-K)*a t) t)
    (hr : ∀ t, HasDerivAt r (u t) t) (hu : ∀ t, HasDerivAt u ((q t-K)*r t) t)
    (hab : a b=0) (hrb : r b=0) (hvb : v b=1) (hub : u b=1) : a=r ∧ v=u := by
  have he := spectral_energy_from_boundary q w K P b hq hw hqb hwb
  have hn : u b ≠ 0 := by rw [hub]; exact one_ne_zero
  have hnd := boundary_implies_global_nondegeneracy r u q w K P b hr hu hq hw he hP hrb hqb hn
  obtain ⟨c,hc⟩ := phase_global_proportionality a r v u q K b ha hr hv hu hnd hab hrb
  have hc1 := (hc b).2
  rw [hvb,hub,mul_one] at hc1
  constructor
  · funext t; simpa [← hc1] using (hc t).1
  · funext t; simpa [← hc1] using (hc t).2

/-! R38: normalized spectral projector, regular even at zeros of q. -/
theorem normalized_projector_trace (x z : ℝ) (h : x+z ≠ 0) :
    x/(x+z)+z/(x+z)=1 := by
  rw [← add_div, div_self h]

theorem normalized_projector_diagonal (x y z : ℝ) (h : x+z ≠ 0)
    (hd : x*z=y^2) : (x/(x+z))^2+(y/(x+z))^2=x/(x+z) := by
  field_simp [h]
  linear_combination -hd

theorem normalized_projector_offdiagonal (x y z : ℝ) (h : x+z ≠ 0) :
    (x/(x+z))*(y/(x+z))+(y/(x+z))*(z/(x+z))=y/(x+z) := by
  field_simp [h]

theorem normalized_projector_complement (x y z : ℝ) (h : x+z ≠ 0)
    (hd : x*z=y^2) : (z/(x+z))^2+(y/(x+z))^2=z/(x+z) := by
  field_simp [h]
  linear_combination -hd

theorem normalized_projector_nonnegative (x y z : ℝ) (h : x+z ≠ 0)
    (hd : x*z=y^2) : 0 ≤ x/(x+z) ∧ 0 ≤ z/(x+z) := by
  constructor
  · rw [← normalized_projector_diagonal x y z h hd]; positivity
  · rw [← normalized_projector_complement x y z h hd]; positivity

/-! R39: global pointwise spectral factorization with intrinsic trace normalization. -/
theorem spectral_projector_factor (q w K P : ℝ) (hP : P ≠ 0)
    (he : w^2=spectralCubic K P q) :
    ∃ a v : ℝ, q=(q+spectralB q K P)*a^2 ∧
      w/2=(q+spectralB q K P)*a*v ∧
      spectralB q K P=(q+spectralB q K P)*v^2 := by
  have ht := spectral_trace_nonzero q w K P hP he
  have hd := spectral_rank_one_determinant q w K P he
  apply rank_one_signed_factor _ _ _ _ ht (by linarith only [hd])
  rw [div_self ht]
  norm_num

theorem spectral_projector_unit_factor (q w K P : ℝ) (hP : P ≠ 0)
    (he : w^2=spectralCubic K P q) :
    ∃ a v : ℝ, a^2+v^2=1 ∧ q=(q+spectralB q K P)*a^2 ∧
      w/2=(q+spectralB q K P)*a*v ∧
      spectralB q K P=(q+spectralB q K P)*v^2 := by
  obtain ⟨a,v,ha,hav,hv⟩ := spectral_projector_factor q w K P hP he
  have ht := spectral_trace_nonzero q w K P hP he
  have hh : (q+spectralB q K P)*(a^2+v^2-1)=0 := by
    linear_combination -ha-hv
  have hn := (mul_eq_zero.mp hh).resolve_left ht
  exact ⟨a,v,by linarith,ha,hav,hv⟩

/-! R40: angular evolution without division by either amplitude component. -/
theorem phase_angular_numerator (a v k : ℝ) :
    a*(k*a)-v*v=k*a^2-v^2 := by ring

theorem phase_angular_spectral (a v q B s k : ℝ) (hs : s ≠ 0)
    (ha : q=s*a^2) (hv : B=s*v^2) :
    (k*q-B)/s=k*a^2-v^2 := by
  apply (div_eq_iff hs).2
  linear_combination k*ha-hv

theorem phase_angular_trace (a v q B s k : ℝ) (hs : s ≠ 0)
    (hn : a^2+v^2 ≠ 0) (ha : q=s*a^2) (hv : B=s*v^2) :
    (k*q-B)/(q+B)=(k*a^2-v^2)/(a^2+v^2) := by
  rw [ha,hv]
  have ht : s*a^2+s*v^2 ≠ 0 := by
    rw [← mul_add]; exact mul_ne_zero hs hn
  apply (div_eq_div_iff ht hn).2
  ring

/-! R41: intrinsic reconstruction is unique whenever the linear IVP exists. -/
theorem intrinsic_ivp_exists_unique_pair (q w : ℝ → ℝ) (K P b : ℝ)
    (hP : P ≠ 0) (hq : ∀ t, HasDerivAt q (w t) t)
    (hw : ∀ t, HasDerivAt w (3*q t^2-4*K*q t-4*P) t)
    (hqb : q b=0) (hwb : w b=0)
    (hex : ∃ a v : ℝ → ℝ, a b=0 ∧ v b=1 ∧
      (∀ t, HasDerivAt a (v t) t) ∧ (∀ t, HasDerivAt v ((q t-K)*a t) t)) :
    ∃! p : (ℝ → ℝ) × (ℝ → ℝ), p.1 b=0 ∧ p.2 b=1 ∧
      (∀ t, HasDerivAt p.1 (p.2 t) t) ∧
      (∀ t, HasDerivAt p.2 ((q t-K)*p.1 t) t) ∧
      (∀ t, q t= -2*P*p.1 t^2 ∧ p.2 t^2=1-K*p.1 t^2-P*p.1 t^4) := by
  obtain ⟨a,v,ha0,hv1,ha,hv,hrec⟩ := intrinsic_ivp_reconstruction q w K P b hP hq hw hqb hwb hex
  refine ⟨(a,v),⟨ha0,hv1,ha,hv,hrec⟩,?_⟩
  rintro ⟨r,u⟩ ⟨hr0,hu1,hr,hu,_⟩
  obtain ⟨h1,h2⟩ := intrinsic_ivp_unique r u a v q w K P b hP hq hw hqb hwb hr hu ha hv hr0 ha0 hu1 hv1
  exact Prod.ext h1 h2

/-! R42: global lift via an integrated regular angle. -/
theorem intrinsic_global_ivp (q w : ℝ → ℝ) (K P b : ℝ)
    (hP : P ≠ 0) (hq : ∀ t, HasDerivAt q (w t) t)
    (hw : ∀ t, HasDerivAt w (3*q t^2-4*K*q t-4*P) t)
    (hqb : q b=0) (hwb : w b=0) :
    ∃ a v : ℝ → ℝ, a b=0 ∧ v b=1 ∧
      (∀ t, HasDerivAt a (v t) t) ∧ (∀ t, HasDerivAt v ((q t-K)*a t) t) := by
  let B := fun t => spectralB (q t) K P
  let D := fun t => q t+B t
  let s : ℝ := -2*P
  have hs : s ≠ 0 := by dsimp [s]; exact mul_ne_zero (by norm_num) hP
  have he := spectral_energy_from_boundary q w K P b hq hw hqb hwb
  have hD : ∀ t, D t ≠ 0 := fun t => spectral_trace_nonzero (q t) (w t) K P hP (he t)
  have hBd : ∀ t, HasDerivAt B ((q t-K)*w t) t := fun t => spectralB_deriv q t (w t) K P (hq t)
  have hDd : ∀ t, HasDerivAt D (w t+(q t-K)*w t) t := fun t => (hq t).add (hBd t)
  have hDb : D b=s := by simp [D,B,s,spectralB,hqb]
  have hcD : Continuous D := continuous_iff_continuousAt.mpr fun t => (hDd t).continuousAt
  have hpos : ∀ t, 0 < D t/s := by
    intro t
    have hc : Continuous (fun x => D x/s) := hcD.div_const s
    have hb : D b/s=1 := by rw [hDb,div_self hs]
    by_contra! hn
    have hnz : D t/s ≠ 0 := div_ne_zero (hD t) hs
    have ht : D t/s < 0 := lt_of_le_of_ne hn hnz
    rcases le_total b t with h | h
    · obtain ⟨x,_,hx⟩ := intermediate_value_Icc' h hc.continuousOn (show (0:ℝ) ∈ Set.Icc (D t/s) (D b/s) from ⟨ht.le,by rw [hb]; norm_num⟩)
      exact (div_ne_zero (hD x) hs) hx
    · obtain ⟨x,_,hx⟩ := intermediate_value_Icc h hc.continuousOn (show (0:ℝ) ∈ Set.Icc (D t/s) (D b/s) from ⟨ht.le,by rw [hb]; norm_num⟩)
      exact (div_ne_zero (hD x) hs) hx
  let X := fun t => (q t-B t)/D t
  let Y := fun t => w t/D t
  let O := fun t => ((q t-K)*q t-B t)/D t
  have hcq : Continuous q := continuous_iff_continuousAt.mpr fun t => (hq t).continuousAt
  have hcB : Continuous B := continuous_iff_continuousAt.mpr fun t => (hBd t).continuousAt
  have hcO : Continuous O := (((hcq.sub continuous_const).mul hcq).sub hcB).div hcD hD
  have hxy : ∀ t, HasDerivAt X (-2*O t*Y t) t ∧ HasDerivAt Y (2*O t*X t) t := by
    intro t
    have hE : w t^2=4*q t*B t := by
      have h := he t
      unfold spectralCubic at h
      dsimp [B,spectralB]
      linarith
    constructor
    · convert ((hq t).sub (hBd t)).div (hDd t) (hD t) using 1
      dsimp [O,Y,D]
      field_simp [show q t+B t ≠ 0 from hD t]
      ring
    · convert (hw t).div (hDd t) (hD t) using 1
      dsimp [O,X,D]
      field_simp [show q t+B t ≠ 0 from hD t]
      dsimp [B,spectralB] at hE ⊢
      nlinarith only [hE, congrArg (fun x : ℝ => (q t-K+1)*x) hE]
  let θ := fun t => ∫ x in b..t, O x
  have hθ : ∀ t, HasDerivAt θ (O t) t := by
    intro t
    apply intervalIntegral.integral_hasDerivAt_right (hcO.intervalIntegrable b t)
    all_goals first | exact hcO.continuousAt | exact hcO.stronglyMeasurable.stronglyMeasurableAtFilter
  let c := fun t => Real.cos (2*θ t)
  let d := fun t => Real.sin (2*θ t)
  have hcd : ∀ t, HasDerivAt c (-2*O t*d t) t ∧ HasDerivAt d (2*O t*c t) t := by
    intro t
    constructor
    · convert ((hθ t).const_mul 2).cos using 1 ; dsimp [d] ; ring
    · convert ((hθ t).const_mul 2).sin using 1 ; dsimp [c] ; ring
  have hrot1 : ∀ t, HasDerivAt (fun x => X x*c x+Y x*d x) 0 t := by
    intro t
    convert (((hxy t).1.mul (hcd t).1).add ((hxy t).2.mul (hcd t).2)) using 1 ; ring
  have hrot2 : ∀ t, HasDerivAt (fun x => Y x*c x-X x*d x) 0 t := by
    intro t
    convert (((hxy t).2.mul (hcd t).1).sub ((hxy t).1.mul (hcd t).2)) using 1 ; ring
  have hXb : X b = -1 := by
    have h : B b=s := by simp [B,s,spectralB,hqb]
    dsimp [X]
    rw [hqb,hDb,h]
    simp [hs]
  have hYb : Y b = 0 := by simp [Y,hwb]
  have hcb : c b=1 := by simp [c,θ]
  have hdb : d b=0 := by simp [d,θ]
  have hrot : ∀ t, X t= -c t ∧ Y t= -d t := by
    intro t
    have h1 := rigidity_global_const _ hrot1 t b
    have h2 := rigidity_global_const _ hrot2 t b
    rw [hXb,hYb,hcb,hdb] at h1 h2
    have hn : c t^2+d t^2=1 := by dsimp [c,d]; nlinarith [Real.sin_sq_add_cos_sq (2*θ t)]
    constructor
    · linear_combination c t*h1-d t*h2-X t*hn
    · linear_combination d t*h1+c t*h2-Y t*hn
  let r := fun t => Real.sqrt (D t/s)
  let a := fun t => -r t*Real.sin (θ t)
  let v := fun t => r t*Real.cos (θ t)
  have hr2 : ∀ t, r t^2=D t/s := fun t => Real.sq_sqrt (hpos t).le
  have hrd : ∀ t, HasDerivAt r ((w t+(q t-K)*w t)/s/(2*r t)) t := by
    intro t
    exact ((hDd t).div_const s).sqrt (ne_of_gt (hpos t))
  have had : ∀ t, HasDerivAt a (-( (w t+(q t-K)*w t)/s/(2*r t))*Real.sin (θ t)-r t*(Real.cos (θ t)*O t)) t := by
    intro t
    convert ((hrd t).neg.mul (hθ t).sin) using 1
    change _ = -((w t+(q t-K)*w t)/s/(2*r t))*Real.sin (θ t) + (-r t)*(Real.cos (θ t)*O t)
    ring
  have hvd : ∀ t, HasDerivAt v (((w t+(q t-K)*w t)/s/(2*r t))*Real.cos (θ t)-r t*(Real.sin (θ t)*O t)) t := by
    intro t
    convert ((hrd t).mul (hθ t).cos) using 1 ; ring
  have hfac : ∀ t, q t=s*a t^2 ∧ w t=2*s*a t*v t ∧ B t=s*v t^2 := by
    intro t
    obtain ⟨hx,hy⟩ := hrot t
    have hxx : q t-B t= -c t*D t := (div_eq_iff (hD t)).mp hx
    have hyy : w t= -d t*D t := (div_eq_iff (hD t)).mp hy
    have hr := (eq_div_iff hs).mp (hr2 t)
    have hn := Real.sin_sq_add_cos_sq (θ t)
    dsimp [c] at hxx
    dsimp [d] at hyy
    rw [Real.cos_two_mul] at hxx
    rw [Real.sin_two_mul] at hyy
    dsimp [a,v]
    have hq' : q t=s*r t^2*Real.sin (θ t)^2 := by
      have hsum : D t=q t+B t := rfl
      linear_combination (hxx - hsum)/2 - D t*hn - Real.sin (θ t)^2*hr
    refine ⟨by nlinarith only [hq'],?_,?_⟩
    · rw [← hr] at hyy
      nlinarith only [hyy]
    · have hsum : D t=q t+B t := rfl
      linear_combination -hr-hsum-hq'-s*r t^2*hn
  have hder := rank_one_global_differential_lift a v q w _ _ s K P hs hP had hvd hq hw he (fun t => (hfac t).1) (fun t => (hfac t).2.1) (fun t => (hfac t).2.2)
  refine ⟨a,v,?_,?_,fun t => (hder t).1,fun t => (hder t).2⟩
  · simp [a,θ]
  · simp [v,r,θ,hDb,hs]

theorem intrinsic_global_exists_unique (q w : ℝ → ℝ) (K P b : ℝ)
    (hP : P ≠ 0) (hq : ∀ t, HasDerivAt q (w t) t)
    (hw : ∀ t, HasDerivAt w (3*q t^2-4*K*q t-4*P) t)
    (hqb : q b=0) (hwb : w b=0) :
    ∃! p : (ℝ → ℝ) × (ℝ → ℝ), p.1 b=0 ∧ p.2 b=1 ∧
      (∀ t, HasDerivAt p.1 (p.2 t) t) ∧
      (∀ t, HasDerivAt p.2 ((q t-K)*p.1 t) t) ∧
      (∀ t, q t= -2*P*p.1 t^2 ∧ p.2 t^2=1-K*p.1 t^2-P*p.1 t^4) := by
  exact intrinsic_ivp_exists_unique_pair q w K P b hP hq hw hqb hwb
    (intrinsic_global_ivp q w K P b hP hq hw hqb hwb)


/-! R46: arbitrary-degree Bloch invariants and the uniform obstruction mechanism.
The obstruction proofs are adapted directly from FHT N65; no FHT imports. -/
open Filter Set
open scoped Matrix.Norms.L2Operator

abbrev RigidityMat := Matrix (Fin 2) (Fin 2) ℂ

def rigidityObstructed (U Q : ℝ → RigidityMat) (c k : ℝ) : Prop :=
  ∀ ρ : RigidityMat, U k * ρ = ρ * U k → c ≤ ‖ρ - Q k‖

theorem general_excludes_obstruction (U Q P : ℝ → RigidityMat) (hP : ∀ k, U k * P k = P k * U k)
    (K C : ℝ) (hdec : ∀ k > K, ‖P k - Q k‖ ≤ C * k⁻¹) (c : ℝ) (hc : 0 < c) :
    ∀ k > max (max K (C / c)) 0, ¬ rigidityObstructed U Q c k := by
  intro k hk hobs
  have hkK : K < k := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hk
  have hkC : C / c < k := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hk
  have hk0 : 0 < k := lt_of_le_of_lt (le_max_right _ _) hk
  have hlow : c ≤ ‖P k - Q k‖ := hobs (P k) (hP k)
  have hup := hdec k hkK
  have hCk : C * k⁻¹ < c := by
    rw [← div_eq_mul_inv, div_lt_iff₀ hk0]
    have h := (div_lt_iff₀ hc).1 hkC
    linarith
  linarith

/-- The hypothesis of N62/N64 (obstructed windows running to infinity) is incompatible with
    a uniformly first-order Hadamard invariant family. -/
theorem general_excludes_windows (U Q P : ℝ → RigidityMat) (hP : ∀ k, U k * P k = P k * U k)
    (K C : ℝ) (hdec : ∀ k > K, ‖P k - Q k‖ ≤ C * k⁻¹) (c : ℝ) (hc : 0 < c)
    (κ ε : ℕ → ℝ) (hκ : Tendsto κ atTop atTop) (hε : ∀ j, 0 < ε j)
    (hobs : ∀ j k, κ j - ε j < k → k < κ j + ε j →
      rigidityObstructed U Q c k) : False := by
  obtain ⟨j, hj⟩ := (hκ.eventually_gt_atTop (max (max K (C / c)) 0)).exists
  exact general_excludes_obstruction U Q P hP K C hdec c hc (κ j) hj
    (hobs j (κ j) (by linarith [hε j]) (by linarith [hε j]))


structure RigidityBlochInvariant (M : ℝ → ℝ) (T : ℝ) where
  P : ℝ → Polynomial ℝ
  Q : ℝ → Polynomial ℝ
  R : ℝ → Polynomial ℝ
  positive_norm : ∀ t k, 0 < ((P t).eval k)^2+((Q t).eval k)^2+((R t).eval k)^2
  periodic_P : Function.Periodic P T
  periodic_Q : Function.Periodic Q T
  periodic_R : Function.Periodic R T
  exact_bloch : ∀ k t, HasDerivAt (fun u => (P u).eval k) (-2*k*(Q t).eval k) t ∧
    HasDerivAt (fun u => (Q u).eval k) (2*k*(P t).eval k-2*M t*(R t).eval k) t ∧
    HasDerivAt (fun u => (R u).eval k) (2*M t*(Q t).eval k) t

theorem bloch_norm_derivative {M : ℝ → ℝ} {T : ℝ}
    (I : RigidityBlochInvariant M T) (k t : ℝ) :
    HasDerivAt (fun u => ((I.P u).eval k)^2+((I.Q u).eval k)^2+((I.R u).eval k)^2) 0 t := by
  obtain ⟨hp,hq,hr⟩ := I.exact_bloch k t
  convert ((hp.pow 2).add (hq.pow 2)).add (hr.pow 2) using 1
  ring

theorem bloch_norm_conserved {M : ℝ → ℝ} {T : ℝ}
    (I : RigidityBlochInvariant M T) (k x y : ℝ) :
    ((I.P x).eval k)^2+((I.Q x).eval k)^2+((I.R x).eval k)^2 =
    ((I.P y).eval k)^2+((I.Q y).eval k)^2+((I.R y).eval k)^2 := by
  exact rigidity_global_const _ (bloch_norm_derivative I k) x y

theorem bloch_polynomial_conserved {M : ℝ → ℝ} {T : ℝ}
    (I : RigidityBlochInvariant M T) (x y : ℝ) :
    I.P x ^ 2 + I.Q x ^ 2 + I.R x ^ 2 = I.P y ^ 2 + I.Q y ^ 2 + I.R y ^ 2 := by
  apply Polynomial.funext
  intro k
  simpa only [Polynomial.eval_add, Polynomial.eval_pow] using bloch_norm_conserved I k x y

/-- The mass is uniquely determined at each point with a nonzero transverse component. -/
theorem bloch_mass_unique (m n q r : ℝ) (h : q ≠ 0 ∨ r ≠ 0)
    (hq : m*q=n*q) (hr : m*r=n*r) : m=n := by
  rcases h with h | h
  · exact mul_right_cancel₀ h hq
  · exact mul_right_cancel₀ h hr

theorem bloch_mass_reconstruct (m q d : ℝ) (hq : q ≠ 0) (hd : d=2*m*q) :
    m=d/(2*q) := by
  rw [hd]
  apply (eq_div_iff (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hq)).2
  ring

/-! R47: inverse Bloch reconstruction, spectral ambiguity, degree-two
classification and geometric coupling. All identities are proved locally. -/

theorem bloch_transverse_positive (q r : ℝ) (h : q ≠ 0 ∨ r ≠ 0) :
    0 < q^2+r^2 := by
  rcases h with h | h
  · have hh := sq_pos_of_ne_zero h
    nlinarith [sq_nonneg r]
  · have hh := sq_pos_of_ne_zero h
    nlinarith [sq_nonneg q]

theorem bloch_inverse_two_channels (m k p q r dq dr : ℝ)
    (h : q ≠ 0 ∨ r ≠ 0) (hdq : dq=2*k*p-2*m*r) (hdr : dr=2*m*q) :
    m=(q*dr+r*(2*k*p-dq))/(2*(q^2+r^2)) := by
  have hs := bloch_transverse_positive q r h
  apply (eq_div_iff (by positivity : 2*(q^2+r^2) ≠ 0)).2
  rw [hdq,hdr]
  ring

theorem bloch_inverse_r_channel (m k p r dq : ℝ) (hr : r ≠ 0)
    (hdq : dq=2*k*p-2*m*r) : m=(2*k*p-dq)/(2*r) := by
  apply (eq_div_iff (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hr)).2
  rw [hdq]
  ring

theorem bloch_inverse_compatibility (m k p q r dq dr : ℝ)
    (hdq : dq=2*k*p-2*m*r) (hdr : dr=2*m*q) :
    r*dr=q*(2*k*p-dq) := by
  rw [hdq,hdr]
  ring

theorem bloch_inverse_sufficient (k p q r dq dr : ℝ)
    (h : q ≠ 0 ∨ r ≠ 0) (hc : r*dr=q*(2*k*p-dq)) :
    ∃! m : ℝ, dq=2*k*p-2*m*r ∧ dr=2*m*q := by
  rcases eq_or_ne q 0 with hq | hq
  · have hr : r ≠ 0 := h.resolve_left (not_ne_iff.mpr hq)
    have hd : dr=0 := by
      rw [hq,zero_mul] at hc
      exact (mul_eq_zero.mp hc).resolve_left hr
    refine ⟨(2*k*p-dq)/(2*r), ⟨?_, ?_⟩, ?_⟩
    · field_simp [hr]
      ring
    · simp [hq,hd]
    · intro n hn
      exact bloch_inverse_r_channel n k p r dq hr hn.1
  · refine ⟨dr/(2*q), ⟨?_, ?_⟩, ?_⟩
    · field_simp [hq]
      nlinarith [hc]
    · field_simp [hq]
    · intro n hn
      exact bloch_mass_reconstruct n q dr hq hn.2

theorem bloch_same_frame_mass_unique {M N : ℝ → ℝ} {T : ℝ}
    (I : RigidityBlochInvariant M T) (J : RigidityBlochInvariant N T)
    (hp : I.P=J.P) (hq : I.Q=J.Q) (hr : I.R=J.R)
    (t k : ℝ) (hn : (I.Q t).eval k ≠ 0 ∨ (I.R t).eval k ≠ 0) : M t=N t := by
  obtain ⟨_,hiQ,hiR⟩ := I.exact_bloch k t
  obtain ⟨_,hjQ,hjR⟩ := J.exact_bloch k t
  rw [← hp,← hq,← hr] at hjQ
  rw [← hq,← hr] at hjR
  have eQ := hiQ.unique hjQ
  have eR := hiR.unique hjR
  apply bloch_mass_unique (M t) (N t) _ _ hn
  · linarith
  · linarith

theorem bloch_same_frame_global_unique {M N : ℝ → ℝ} {T : ℝ}
    (I : RigidityBlochInvariant M T) (J : RigidityBlochInvariant N T)
    (hp : I.P=J.P) (hq : I.Q=J.Q) (hr : I.R=J.R)
    (hn : ∀ t, ∃ k, (I.Q t).eval k ≠ 0 ∨ (I.R t).eval k ≠ 0) : M=N := by
  funext t
  obtain ⟨k,hk⟩ := hn t
  exact bloch_same_frame_mass_unique I J hp hq hr t k hk

theorem bloch_constant_spectrum_sign (m k : ℝ) :
    m^2+0^2+k^2=(-m)^2+0^2+k^2 := by ring

theorem bloch_constant_frame (m T : ℝ) (hm : m ≠ 0) :
    Nonempty (RigidityBlochInvariant (fun _ => m) T) := by
  refine ⟨{
    P := fun _ => Polynomial.C m
    Q := fun _ => 0
    R := fun _ => Polynomial.X
    positive_norm := ?_
    periodic_P := ?_
    periodic_Q := ?_
    periodic_R := ?_
    exact_bloch := ?_ }⟩
  · intro t k
    simp only [Polynomial.eval_C, Polynomial.eval_zero, Polynomial.eval_X]
    nlinarith [sq_pos_of_ne_zero hm,sq_nonneg k]
  · intro t; rfl
  · intro t; rfl
  · intro t; rfl
  · intro k t
    have h : 2*k*m-2*m*k = 0 := by ring
    simp only [Polynomial.eval_C, Polynomial.eval_zero, Polynomial.eval_X, mul_zero, h]
    exact ⟨hasDerivAt_const t m, hasDerivAt_const t (0 : ℝ), hasDerivAt_const t k⟩

theorem bloch_spectral_sign_ambiguity :
    ∃ m n : ℝ, m ≠ n ∧ ∀ k : ℝ, m^2+k^2=n^2+k^2 := by
  refine ⟨1,-1,by norm_num,?_⟩
  intro k
  ring

-- Degree two normal form: P=m*k, Q=-v/2, R=k^2+c-m^2/2.
theorem degree_two_bloch_algebra (m v c k : ℝ) :
    -2*k*(-v/2)=v*k ∧
    2*k*(m*k)-2*m*(k^2+c-m^2/2)=m^3-2*c*m ∧
    2*m*(-v/2)= -m*v := by
  constructor
  · ring
  constructor <;> ring

theorem degree_two_norm_expansion (m v c k : ℝ) :
    (m*k)^2+(-v/2)^2+(k^2+c-m^2/2)^2 =
      k^4+2*c*k^2+c^2+(v^2+m^4-4*c*m^2)/4 := by ring

theorem degree_two_energy_derivative (m v : ℝ → ℝ) (c t : ℝ)
    (hm : HasDerivAt m (v t) t) (hv : HasDerivAt v (4*c*m t-2*m t^3) t) :
    HasDerivAt (fun u => v u^2+m u^4-4*c*m u^2) 0 t := by
  convert ((hv.pow 2).add (hm.pow 4)).sub ((hm.pow 2).const_mul (4*c)) using 1
  ring

theorem degree_two_energy_global (m v : ℝ → ℝ) (c x y : ℝ)
    (hm : ∀ t, HasDerivAt m (v t) t)
    (hv : ∀ t, HasDerivAt v (4*c*m t-2*m t^3) t) :
    v x^2+m x^4-4*c*m x^2=v y^2+m y^4-4*c*m y^2 := by
  exact rigidity_global_const _ (fun t => degree_two_energy_derivative m v c t (hm t) (hv t)) x y

theorem degree_two_boundary_energy (m v : ℝ → ℝ) (c b t : ℝ)
    (hm : ∀ t, HasDerivAt m (v t) t)
    (hv : ∀ t, HasDerivAt v (4*c*m t-2*m t^3) t) (hb : m b=0) :
    v t^2=v b^2+4*c*m t^2-m t^4 := by
  have h := degree_two_energy_global m v c t b hm hv
  rw [hb] at h
  nlinarith

theorem degree_two_spectral_polynomial (m v : ℝ → ℝ) (c b t k : ℝ)
    (hm : ∀ t, HasDerivAt m (v t) t)
    (hv : ∀ t, HasDerivAt v (4*c*m t-2*m t^3) t) (hb : m b=0) :
    (m t*k)^2+(-v t/2)^2+(k^2+c-m t^2/2)^2=(k^2+c)^2+v b^2/4 := by
  rw [degree_two_norm_expansion,degree_two_boundary_energy m v c b t hm hv hb]
  ring

theorem degree_two_spectral_positive (c d k : ℝ) (hd : d ≠ 0) :
    0 < (k^2+c)^2+d^2/4 := by
  nlinarith [sq_nonneg (k^2+c),sq_pos_of_ne_zero hd]

theorem degree_two_spectral_identifiability (c d e f : ℝ)
    (h : ∀ k : ℝ, (k^2+c)^2+d^2/4=(k^2+e)^2+f^2/4) :
    c=e ∧ d^2=f^2 := by
  have h0 := h 0
  have h1 := h 1
  have hc : c=e := by nlinarith
  subst e
  exact ⟨rfl,by nlinarith⟩

theorem degree_two_reverse_ode (m v : ℝ → ℝ) (c t : ℝ)
    (h : HasDerivAt (fun u => -v u/2) (m t^3-2*c*m t) t) :
    HasDerivAt v (4*c*m t-2*m t^3) t := by
  convert h.const_mul (-2) using 1
  · funext u; ring
  · ring

theorem degree_two_geometry_energy (m v g c D : ℝ) (hg : g ≠ 0)
    (h : v^2=D+4*c*m^2-m^4) :
    (v/g)^2=D/g^2-(-4*c)*(m/g)^2-g^2*(m/g)^4 := by
  field_simp [hg]
  nlinarith [h]

theorem degree_two_geometry_acceleration (m g c : ℝ) (hg : g ≠ 0) :
    (4*c*m-2*m^3)/g= -(-4*c)*(m/g)-2*g^2*(m/g)^3 := by
  field_simp [hg]

theorem degree_two_geometry_coupling (m v : ℝ → ℝ) (g c t : ℝ) (hg : g ≠ 0)
    (hm : HasDerivAt m (v t) t) (hv : HasDerivAt v (4*c*m t-2*m t^3) t) :
    HasDerivAt (fun u => m u/g) (v t/g) t ∧
    HasDerivAt (fun u => v u/g) (-(-4*c)*(m t/g)-2*g^2*(m t/g)^3) t := by
  refine ⟨hm.div_const g,?_⟩
  rw [← degree_two_geometry_acceleration (m t) g c hg]
  exact hv.div_const g

theorem degree_two_geometry_product (g d : ℝ) (hg : g ≠ 0) :
    (d^2/g^2)*g^2=d^2 := by
  field_simp [hg]

theorem degree_two_geometry_positive (g d : ℝ) (hg : g ≠ 0) (hd : d ≠ 0) :
    0 < d^2/g^2 ∧ 0 < g^2 := by
  exact ⟨div_pos (sq_pos_of_ne_zero hd) (sq_pos_of_ne_zero hg),sq_pos_of_ne_zero hg⟩

theorem degree_two_geometry_reconstruction (m v : ℝ → ℝ) (g c b : ℝ)
    (hg : g ≠ 0) (hb : m b=0) (hd : v b ≠ 0)
    (hm : ∀ t, HasDerivAt m (v t) t)
    (hv : ∀ t, HasDerivAt v (4*c*m t-2*m t^3) t) :
    ∃ C K lam : ℝ, 0<C ∧ 0<lam ∧ K= -4*c ∧ C*lam=v b^2 ∧
      ∀ t, HasDerivAt (fun u => m u/g) (v t/g) t ∧
        HasDerivAt (fun u => v u/g) (-K*(m t/g)-2*lam*(m t/g)^3) t ∧
        (v t/g)^2=C-K*(m t/g)^2-lam*(m t/g)^4 := by
  obtain ⟨hc,hl⟩ := degree_two_geometry_positive g (v b) hg hd
  refine ⟨v b^2/g^2,-4*c,g^2,hc,hl,rfl,degree_two_geometry_product g (v b) hg,?_⟩
  intro t
  obtain ⟨ha,hv'⟩ := degree_two_geometry_coupling m v g c t hg (hm t) (hv t)
  exact ⟨ha,hv',degree_two_geometry_energy (m t) (v t) g c (v b^2) hg
    (degree_two_boundary_energy m v c b t hm hv hb)⟩


-- Degree four stationary mKdV: explicit coefficient elimination and converse.
noncomputable def fourthP (m w c : ℝ) : ℝ := c*m-m^3/2-w/4
noncomputable def fourthQ (m v j c : ℝ) : ℝ := -c*v/2+3*m^2*v/4+j/8
noncomputable def fourthR (m v w c d : ℝ) : ℝ := d-c*m^2/2+3*m^4/8+m*w/4-v^2/8
noncomputable def fourthFlow (m v w c d : ℝ) : ℝ :=
  4*c*w-10*m*v^2-10*m^2*w+8*c*m^3-6*m^5-16*d*m

theorem fourth_p_elimination (m w c p : ℝ)
    (h : -w/2=2*p-2*m*(c-m^2/2)) : p=fourthP m w c := by
  unfold fourthP
  linarith

theorem fourth_q_elimination (m v j c q : ℝ)
    (h : c*v-3*m^2*v/2-j/4 = -2*q) : q=fourthQ m v j c := by
  unfold fourthQ
  linarith

theorem fourth_r_jet (m v w j c _d : ℝ) :
    -c*m*v+3*m^3*v/2+(v*w+m*j)/4-v*w/4 = 2*m*fourthQ m v j c := by
  unfold fourthQ
  ring

theorem fourth_flow_elimination (m v w z c d : ℝ)
    (h : c*w-3*m*v^2-3*m^2*w/2-z/4=4*m*fourthR m v w c d) :
    z=fourthFlow m v w c d := by
  unfold fourthR at h
  unfold fourthFlow
  linarith

theorem fourth_flow_converse (m v w c d : ℝ) :
    c*w-3*m*v^2-3*m^2*w/2-fourthFlow m v w c d/4=4*m*fourthR m v w c d := by
  unfold fourthFlow fourthR
  ring

theorem fourth_p_deriv (m v w j : ℝ → ℝ) (c t : ℝ)
    (hm : HasDerivAt m (v t) t) (hw : HasDerivAt w (j t) t) :
    HasDerivAt (fun u => fourthP (m u) (w u) c) (-2*fourthQ (m t) (v t) (j t) c) t := by
  unfold fourthP fourthQ
  convert ((hm.const_mul c).sub ((hm.pow 3).div_const 2)).sub (hw.div_const 4) using 1
  ring

theorem fourth_q_deriv (m v w j : ℝ → ℝ) (c d t : ℝ)
    (hm : HasDerivAt m (v t) t) (hv : HasDerivAt v (w t) t)
    (hj : HasDerivAt j (fourthFlow (m t) (v t) (w t) c d) t) :
    HasDerivAt (fun u => fourthQ (m u) (v u) (j u) c)
      (-2*m t*fourthR (m t) (v t) (w t) c d) t := by
  unfold fourthQ fourthR fourthFlow at *
  convert (((hv.const_mul (-c)).div_const 2).add ((((hm.pow 2).mul hv).const_mul 3).div_const 4)).add (hj.div_const 8) using 1
  · funext u
    dsimp; ring
  · norm_num; ring

theorem fourth_r_deriv (m v w j : ℝ → ℝ) (c d t : ℝ)
    (hm : HasDerivAt m (v t) t) (hv : HasDerivAt v (w t) t)
    (hw : HasDerivAt w (j t) t) :
    HasDerivAt (fun u => fourthR (m u) (v u) (w u) c d)
      (2*m t*fourthQ (m t) (v t) (j t) c) t := by
  unfold fourthR fourthQ
  convert (((((hasDerivAt_const t d).sub (((hm.pow 2).const_mul c).div_const 2)).add (((hm.pow 4).const_mul 3).div_const 8)).add ((hm.mul hw).div_const 4)).sub ((hv.pow 2).div_const 8)) using 1
  ring

theorem fourth_bloch_coefficients (m v w j c d k : ℝ) :
    v*k^3-2*fourthQ m v j c*k = -2*k*(-v/2*k^2+fourthQ m v j c) ∧
    -w/2*k^2-2*m*fourthR m v w c d =
      2*k*(m*k^3+fourthP m w c*k)-2*m*(k^4+(c-m^2/2)*k^2+fourthR m v w c d) ∧
    -m*v*k^2+2*m*fourthQ m v j c=2*m*(-v/2*k^2+fourthQ m v j c) := by
  unfold fourthP
  constructor
  · ring
  constructor
  · ring
  · ring

theorem fourth_norm_expansion (m v w j c d k : ℝ) :
    (m*k^3+fourthP m w c*k)^2+(-v/2*k^2+fourthQ m v j c)^2+
      (k^4+(c-m^2/2)*k^2+fourthR m v w c d)^2 =
    k^8+2*c*k^6+(c^2+2*d)*k^4+
      ((fourthP m w c)^2-v*fourthQ m v j c+2*(c-m^2/2)*fourthR m v w c d)*k^2+
      (fourthQ m v j c)^2+(fourthR m v w c d)^2 := by
  unfold fourthP fourthR
  ring

theorem fourth_crossing_norm (v w j c d k : ℝ) :
    (fourthP 0 w c*k)^2+(-v/2*k^2+fourthQ 0 v j c)^2+
      (k^4+c*k^2+fourthR 0 v w c d)^2 =
    (w*k/4)^2+(-v/2*k^2-c*v/2+j/8)^2+(k^4+c*k^2+d-v^2/8)^2 := by
  unfold fourthP fourthQ fourthR
  ring

theorem fourth_crossing_positive (v w j c d k : ℝ) (hk : k ≠ 0) (hw : w ≠ 0) :
    0 < (w*k/4)^2+(-v/2*k^2-c*v/2+j/8)^2+(k^4+c*k^2+d-v^2/8)^2 := by
  have h : w*k/4 ≠ 0 := div_ne_zero (mul_ne_zero hw hk) (by norm_num)
  nlinarith [sq_pos_of_ne_zero h, sq_nonneg (-v/2*k^2-c*v/2+j/8), sq_nonneg (k^4+c*k^2+d-v^2/8)]

-- Geometric scaling of the fourth-order stationary equation.
theorem fourth_geometry_flow (a v w g c d : ℝ) (hg : g ≠ 0) :
    fourthFlow (g*a) (g*v) (g*w) c d/g =
      4*c*w-10*g^2*a*v^2-10*g^2*a^2*w+8*c*g^2*a^3-6*g^4*a^5-16*d*a := by
  unfold fourthFlow
  field_simp [hg]

-- Degree two solutions embed into degree four by multiplication by k²+e.
theorem fourth_reducible_p (m c e : ℝ) :
    fourthP m (4*c*m-2*m^3) (c+e)=e*m := by
  unfold fourthP
  ring

theorem fourth_reducible_q (m v c e : ℝ) :
    fourthQ m v ((4*c-6*m^2)*v) (c+e)= -e*v/2 := by
  unfold fourthQ
  ring

theorem fourth_reducible_r (m v c e D : ℝ) (h : v^2=D+4*c*m^2-m^4) :
    fourthR m v (4*c*m-2*m^3) (c+e) (c*e+D/8)=e*(c-m^2/2) := by
  unfold fourthR
  linarith

theorem fourth_reducible_flow (m v c e D : ℝ) (h : v^2=D+4*c*m^2-m^4) :
    fourthFlow m v (4*c*m-2*m^3) (c+e) (c*e+D/8) =
      (4*c-6*m^2)*(4*c*m-2*m^3)-12*m*v^2 := by
  unfold fourthFlow
  linear_combination 2*m*h

theorem fourth_reducible_norm (m v c e k : ℝ) :
    ((k^2+e)*(m*k))^2+((k^2+e)*(-v/2))^2+((k^2+e)*(k^2+c-m^2/2))^2 =
    (k^2+e)^2*((m*k)^2+(-v/2)^2+(k^2+c-m^2/2)^2) := by ring

-- A genuine fourth-order jet need not satisfy any degree-two equation.
theorem fourth_not_second_order_jet : ∃ m w : ℝ, ∀ c : ℝ, w ≠ 4*c*m-2*m^3 := by
  refine ⟨0,1,?_⟩
  intro c
  norm_num

theorem fourth_parameter_identifiability (c d e f : ℝ)
    (h : c=e) (h' : c^2+2*d=e^2+2*f) : d=f := by
  subst e
  linarith


-- R52: spectral square-factor obstruction and crossing rigidity.
theorem fourth_square_factor_coefficients (c d A B e f : ℝ)
    (h6 : 2*c = 2*(e+f)) (h4 : c^2+2*d = e^2+4*e*f+f^2+A)
    (h2 : B = 2*e*A+2*e*f^2+2*e^2*f) :
    c=e+f ∧ 2*d=2*e*f+A ∧ B=2*e*(A+f^2+e*f) := by
  constructor
  · linarith
  have hc : c=e+f := by linarith
  rw [hc] at h4
  constructor
  · linarith
  · linarith

theorem fourth_reduction_crossing_necessary (v w j c e : ℝ)
    (hp : fourthP 0 w (c+e)=0)
    (hq : fourthQ 0 v j (c+e) = -e*v/2) :
    w=0 ∧ j=4*c*v := by
  unfold fourthP at hp
  unfold fourthQ at hq
  constructor
  · linarith
  · linarith

theorem fourth_crossing_obstructs_reduction (w c e : ℝ) (hw : w ≠ 0) :
    fourthP 0 w (c+e) ≠ 0 := by
  intro h
  unfold fourthP at h
  apply hw
  linarith

theorem fourth_reduction_factor_nonzero (e k : ℝ) (he : 0 < e) :
    0 < k^2+e := by nlinarith [sq_nonneg k]

theorem fourth_reduction_norm_positive_iff (e k n : ℝ) (he : 0 < e) :
    0 < (k^2+e)^2*n ↔ 0 < n := by
  have h : 0 < (k^2+e)^2 := sq_pos_of_ne_zero (ne_of_gt (fourth_reduction_factor_nonzero e k he))
  constructor
  · intro hn
    by_contra! hneg
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos h.le hneg)) hn
  · exact mul_pos h

theorem fourth_crossing_parameters (v j c d : ℝ)
    (hq : fourthQ 0 v j c=0) (hr : fourthR 0 v 0 c d=0) :
    j=4*c*v ∧ d=v^2/8 := by
  unfold fourthQ at hq
  unfold fourthR at hr
  constructor
  · linarith
  · linarith



-- R53: global fourth-order invariants and arbitrary-order coefficient system.
noncomputable def fourthA (m v w j c d : ℝ) : ℝ :=
  (fourthP m w c)^2-v*fourthQ m v j c+2*(c-m^2/2)*fourthR m v w c d
noncomputable def fourthB (m v w j c d : ℝ) : ℝ :=
  (fourthQ m v j c)^2+(fourthR m v w c d)^2

theorem fourth_B_nonnegative (m v w j c d : ℝ) : 0 ≤ fourthB m v w j c d := by
  unfold fourthB
  positivity

theorem fourth_B_zero_iff (m v w j c d : ℝ) : fourthB m v w j c d=0 ↔
    fourthQ m v j c=0 ∧ fourthR m v w c d=0 := by
  unfold fourthB
  constructor
  · intro h
    constructor <;> nlinarith [sq_nonneg (fourthQ m v j c), sq_nonneg (fourthR m v w c d)]
  · rintro ⟨h,h'⟩
    rw [h,h']
    norm_num

theorem fourth_B_deriv (m v w j : ℝ → ℝ) (c d t : ℝ)
    (hm : HasDerivAt m (v t) t) (hv : HasDerivAt v (w t) t)
    (hw : HasDerivAt w (j t) t)
    (hj : HasDerivAt j (fourthFlow (m t) (v t) (w t) c d) t) :
    HasDerivAt (fun u => fourthB (m u) (v u) (w u) (j u) c d) 0 t := by
  unfold fourthB
  convert ((fourth_q_deriv m v w j c d t hm hv hj).pow 2).add
    ((fourth_r_deriv m v w j c d t hm hv hw).pow 2) using 1
  ring

theorem fourth_A_deriv (m v w j : ℝ → ℝ) (c d t : ℝ)
    (hm : HasDerivAt m (v t) t) (hv : HasDerivAt v (w t) t)
    (hw : HasDerivAt w (j t) t)
    (hj : HasDerivAt j (fourthFlow (m t) (v t) (w t) c d) t) :
    HasDerivAt (fun u => fourthA (m u) (v u) (w u) (j u) c d) 0 t := by
  unfold fourthA
  have hp := fourth_p_deriv m v w j c t hm hw
  have hq := fourth_q_deriv m v w j c d t hm hv hj
  have hr := fourth_r_deriv m v w j c d t hm hv hw
  have hc := (hasDerivAt_const t c).sub ((hm.pow 2).div_const 2)
  convert ((hp.pow 2).sub (hv.mul hq)).add ((hc.mul hr).const_mul 2) using 1
  all_goals first
    | (funext u; dsimp; ring)
    | (norm_num; unfold fourthP fourthQ fourthR; ring)

theorem fourth_A_global (m v w j : ℝ → ℝ) (c d x y : ℝ)
    (hm : ∀ t, HasDerivAt m (v t) t) (hv : ∀ t, HasDerivAt v (w t) t)
    (hw : ∀ t, HasDerivAt w (j t) t)
    (hj : ∀ t, HasDerivAt j (fourthFlow (m t) (v t) (w t) c d) t) :
    fourthA (m x) (v x) (w x) (j x) c d = fourthA (m y) (v y) (w y) (j y) c d := by
  exact rigidity_global_const _ (fun t => fourth_A_deriv m v w j c d t (hm t) (hv t) (hw t) (hj t)) x y

theorem fourth_B_global (m v w j : ℝ → ℝ) (c d x y : ℝ)
    (hm : ∀ t, HasDerivAt m (v t) t) (hv : ∀ t, HasDerivAt v (w t) t)
    (hw : ∀ t, HasDerivAt w (j t) t)
    (hj : ∀ t, HasDerivAt j (fourthFlow (m t) (v t) (w t) c d) t) :
    fourthB (m x) (v x) (w x) (j x) c d = fourthB (m y) (v y) (w y) (j y) c d := by
  exact rigidity_global_const _ (fun t => fourth_B_deriv m v w j c d t (hm t) (hv t) (hw t) (hj t)) x y

theorem fourth_spectrum_global (m v w j : ℝ → ℝ) (c d x y k : ℝ)
    (hm : ∀ t, HasDerivAt m (v t) t) (hv : ∀ t, HasDerivAt v (w t) t)
    (hw : ∀ t, HasDerivAt w (j t) t)
    (hj : ∀ t, HasDerivAt j (fourthFlow (m t) (v t) (w t) c d) t) :
    k^8+2*c*k^6+(c^2+2*d)*k^4+fourthA (m x) (v x) (w x) (j x) c d*k^2+fourthB (m x) (v x) (w x) (j x) c d =
    k^8+2*c*k^6+(c^2+2*d)*k^4+fourthA (m y) (v y) (w y) (j y) c d*k^2+fourthB (m y) (v y) (w y) (j y) c d := by
  rw [fourth_A_global m v w j c d x y hm hv hw hj, fourth_B_global m v w j c d x y hm hv hw hj]

theorem fourth_crossing_A (v w j c d : ℝ) :
    fourthA 0 v w j c d=w^2/16+ c*v^2/4-v*j/8+2*c*d := by
  unfold fourthA fourthP fourthQ fourthR
  ring

theorem fourth_crossing_B (v w j c d : ℝ) :
    fourthB 0 v w j c d=(-c*v/2+j/8)^2+(d-v^2/8)^2 := by
  unfold fourthB fourthQ fourthR
  ring

theorem fourth_reduction_defect (m w c e : ℝ) :
    fourthP m w (c+e)-e*m=-(w-4*c*m+2*m^3)/4 := by
  unfold fourthP
  ring

theorem fourth_reduction_iff (m w c e : ℝ) :
    fourthP m w (c+e)=e*m ↔ w=4*c*m-2*m^3 := by
  unfold fourthP
  constructor
  · intro h
    linarith
  · intro h
    linarith

theorem fourth_defect_deriv (m v w j : ℝ → ℝ) (c t : ℝ)
    (hm : HasDerivAt m (v t) t) (hw : HasDerivAt w (j t) t) :
    HasDerivAt (fun u => w u-4*c*m u+2*m u^3) (j t-4*c*v t+6*m t^2*v t) t := by
  convert (hw.sub (hm.const_mul (4*c))).add ((hm.pow 3).const_mul 2) using 1
  ring

theorem fourth_defect_second (m v w c e D : ℝ) :
    fourthFlow m v w (c+e) (c*e+D/8)-4*c*w+12*m*v^2+6*m^2*w =
    (4*e-4*m^2)*(w-4*c*m+2*m^3)+2*m*(v^2-D-4*c*m^2+m^4) := by
  unfold fourthFlow
  ring

theorem fourth_energy_defect_deriv (m v w : ℝ → ℝ) (c D t : ℝ)
    (hm : HasDerivAt m (v t) t) (hv : HasDerivAt v (w t) t) :
    HasDerivAt (fun u => v u^2-D-4*c*m u^2+m u^4)
      (2*v t*(w t-4*c*m t+2*m t^3)) t := by
  convert (((hv.pow 2).sub (hasDerivAt_const t D)).sub ((hm.pow 2).const_mul (4*c))).add (hm.pow 4) using 1
  ring

structure BlochCoefficientSystem (M : ℝ → ℝ) where
  p : ℕ → ℝ → ℝ
  q : ℕ → ℝ → ℝ
  r : ℕ → ℝ → ℝ
  pstep : ∀ n t, HasDerivAt (p (n+1)) (-2*q n t) t
  qstep : ∀ n t, HasDerivAt (q (n+1)) (2*p n t-2*M t*r (n+1) t) t
  rstep : ∀ n t, HasDerivAt (r n) (2*M t*q n t) t
  pzero : ∀ t, HasDerivAt (p 0) 0 t
  qzero : ∀ t, HasDerivAt (q 0) (-2*M t*r 0 t) t

theorem hierarchy_p_constant {M : ℝ → ℝ} (S : BlochCoefficientSystem M) (x y : ℝ) :
    S.p 0 x=S.p 0 y := by
  exact rigidity_global_const _ S.pzero x y

theorem hierarchy_q_from_p {M : ℝ → ℝ} (S : BlochCoefficientSystem M) (n : ℕ) (t : ℝ) :
    S.q n t= -deriv (S.p (n+1)) t/2 := by
  rw [(S.pstep n t).deriv]
  ring

theorem hierarchy_p_from_q {M : ℝ → ℝ} (S : BlochCoefficientSystem M) (n : ℕ) (t : ℝ) :
    S.p n t=deriv (S.q (n+1)) t/2+M t*S.r (n+1) t := by
  rw [(S.qstep n t).deriv]
  ring

theorem hierarchy_mass_from_r {M : ℝ → ℝ} (S : BlochCoefficientSystem M) (n : ℕ) (t : ℝ)
    (h : S.q n t ≠ 0) : M t=deriv (S.r n) t/(2*S.q n t) := by
  rw [(S.rstep n t).deriv]
  field_simp [h]

theorem hierarchy_mass_from_qzero {M : ℝ → ℝ} (S : BlochCoefficientSystem M) (t : ℝ)
    (h : S.r 0 t ≠ 0) : M t= -deriv (S.q 0) t/(2*S.r 0 t) := by
  rw [(S.qzero t).deriv]
  field_simp [h]

theorem hierarchy_bottom_norm {M : ℝ → ℝ} (S : BlochCoefficientSystem M) (t : ℝ) :
    HasDerivAt (fun u => S.q 0 u^2+S.r 0 u^2) 0 t := by
  convert ((S.qzero t).pow 2).add ((S.rstep 0 t).pow 2) using 1
  ring

theorem hierarchy_bottom_global {M : ℝ → ℝ} (S : BlochCoefficientSystem M) (x y : ℝ) :
    S.q 0 x^2+S.r 0 x^2=S.q 0 y^2+S.r 0 y^2 := by
  exact rigidity_global_const _ (hierarchy_bottom_norm S) x y

theorem hierarchy_top_mass {M : ℝ → ℝ} (S : BlochCoefficientSystem M) (n : ℕ) (t : ℝ)
    (h : HasDerivAt (S.q (n+1)) 0 t) (hr : S.r (n+1) t=1) : S.p n t=M t := by
  have hh := (S.qstep n t).unique h
  rw [hr] at hh
  linarith

theorem hierarchy_top_q_zero {M : ℝ → ℝ} (S : BlochCoefficientSystem M) (n : ℕ) (t : ℝ)
    (h : HasDerivAt (S.p (n+1)) 0 t) : S.q n t=0 := by
  have hh := (S.pstep n t).unique h
  linarith

theorem hierarchy_r_constant {M : ℝ → ℝ} (S : BlochCoefficientSystem M) (n : ℕ)
    (h : ∀ t, S.q n t=0) (x y : ℝ) : S.r n x=S.r n y := by
  refine rigidity_global_const (S.r n) ?_ x y
  intro t
  simpa [h t] using S.rstep n t

theorem fourth_square_factor_full (e f A k : ℝ) :
    (k^2+e)^2*(k^4+2*f*k^2+A)=k^8+2*(e+f)*k^6+(e^2+4*e*f+A)*k^4+(2*e*A+2*e^2*f)*k^2+e^2*A := by ring

theorem fourth_square_factor_root (e f A k : ℝ) (h : k^2+e=0) :
    (k^2+e)^2*(k^4+2*f*k^2+A)=0 := by rw [h]; ring

theorem fourth_square_factor_derivative (e f A k : ℝ) (h : k^2+e=0) :
    HasDerivAt (fun u => (u^2+e)^2*(u^4+2*f*u^2+A)) 0 k := by
  let B : ℝ → ℝ := fun u => u^2+e
  let H : ℝ → ℝ := fun u => u^4+2*f*u^2+A
  have hB : DifferentiableAt ℝ B k := by dsimp [B]; fun_prop
  have hH : DifferentiableAt ℝ H k := by dsimp [H]; fun_prop
  have hz : B k = 0 := h
  have hd : HasDerivAt (fun u => B u * B u)
      (deriv B k * B k + B k * deriv B k) k :=
    hB.hasDerivAt.mul hB.hasDerivAt
  have hd0 : deriv B k * B k + B k * deriv B k = 0 := by
    rw [hz]
    ring
  rw [hd0] at hd
  have ht : HasDerivAt (fun u => (B u * B u) * H u)
      (0 * H k + (B k * B k) * deriv H k) k :=
    hd.mul hH.hasDerivAt
  have htval : 0 * H k + (B k * B k) * deriv H k = 0 := by
    rw [hz]
    ring
  rw [htval] at ht
  have heq : (fun u => (B u * B u) * H u) =
      (fun u : ℝ => (u^2+e)^2*(u^4+2*f*u^2+A)) := by
    funext u
    dsimp [B, H]
    ring
  rw [heq] at ht
  exact ht

theorem fourth_positive_excludes_real_factor (e f A : ℝ)
    (h : ∀ k : ℝ, 0 < (k^2+e)^2*(k^4+2*f*k^2+A)) : 0 < e := by
  by_contra! he
  have hs := Real.sq_sqrt (show 0 ≤ -e by linarith)
  have hz : (Real.sqrt (-e))^2+e=0 := by linarith
  have hp := h (Real.sqrt (-e))
  rw [hz] at hp
  norm_num at hp

theorem fourth_crossing_sign_symmetry (v w j c d : ℝ) :
    fourthA 0 v (-w) j c d=fourthA 0 v w j c d ∧
    fourthB 0 v (-w) j c d=fourthB 0 v w j c d := by
  unfold fourthA fourthB fourthP fourthQ fourthR
  constructor <;> ring

theorem fourth_crossing_curvature_ambiguity : ∃ v w j c d : ℝ,
    w ≠ -w ∧ fourthA 0 v w j c d=fourthA 0 v (-w) j c d ∧
    fourthB 0 v w j c d=fourthB 0 v (-w) j c d := by
  refine ⟨1,1,0,0,1,by norm_num,?_⟩
  exact ⟨(fourth_crossing_sign_symmetry 1 1 0 0 1).1.symm,(fourth_crossing_sign_symmetry 1 1 0 0 1).2.symm⟩


/-! R54: arbitrary-degree joint invariants, initial-data rigidity and symmetries. -/
theorem bloch_joint_derivative {M : ℝ → ℝ} {T U : ℝ}
    (I : RigidityBlochInvariant M T) (J : RigidityBlochInvariant M U) (k t : ℝ) :
    HasDerivAt (fun u => (I.P u).eval k*(J.P u).eval k +
      (I.Q u).eval k*(J.Q u).eval k + (I.R u).eval k*(J.R u).eval k) 0 t := by
  obtain ⟨hp,hq,hr⟩ := I.exact_bloch k t
  obtain ⟨jp,jq,jr⟩ := J.exact_bloch k t
  convert ((hp.mul jp).add (hq.mul jq)).add (hr.mul jr) using 1
  ring

theorem bloch_joint_global {M : ℝ → ℝ} {T U : ℝ}
    (I : RigidityBlochInvariant M T) (J : RigidityBlochInvariant M U) (k x y : ℝ) :
    (I.P x).eval k*(J.P x).eval k+(I.Q x).eval k*(J.Q x).eval k+(I.R x).eval k*(J.R x).eval k =
    (I.P y).eval k*(J.P y).eval k+(I.Q y).eval k*(J.Q y).eval k+(I.R y).eval k*(J.R y).eval k := by
  exact rigidity_global_const _ (bloch_joint_derivative I J k) x y

theorem bloch_joint_polynomial {M : ℝ → ℝ} {T U : ℝ}
    (I : RigidityBlochInvariant M T) (J : RigidityBlochInvariant M U) (x y : ℝ) :
    I.P x*J.P x+I.Q x*J.Q x+I.R x*J.R x = I.P y*J.P y+I.Q y*J.Q y+I.R y*J.R y := by
  apply Polynomial.funext
  intro k
  simpa only [Polynomial.eval_add, Polynomial.eval_mul] using bloch_joint_global I J k x y

theorem bloch_difference_derivative {M : ℝ → ℝ} {T U : ℝ}
    (I : RigidityBlochInvariant M T) (J : RigidityBlochInvariant M U) (k t : ℝ) :
    HasDerivAt (fun u => ((I.P u).eval k-(J.P u).eval k)^2+
      ((I.Q u).eval k-(J.Q u).eval k)^2+((I.R u).eval k-(J.R u).eval k)^2) 0 t := by
  obtain ⟨hp,hq,hr⟩ := I.exact_bloch k t
  obtain ⟨jp,jq,jr⟩ := J.exact_bloch k t
  convert (((hp.sub jp).pow 2).add ((hq.sub jq).pow 2)).add ((hr.sub jr).pow 2) using 1
  dsimp
  ring

theorem bloch_initial_value_unique {M : ℝ → ℝ} {T U : ℝ}
    (I : RigidityBlochInvariant M T) (J : RigidityBlochInvariant M U) (k b t : ℝ)
    (hp : (I.P b).eval k=(J.P b).eval k) (hq : (I.Q b).eval k=(J.Q b).eval k)
    (hr : (I.R b).eval k=(J.R b).eval k) :
    (I.P t).eval k=(J.P t).eval k ∧ (I.Q t).eval k=(J.Q t).eval k ∧ (I.R t).eval k=(J.R t).eval k := by
  have h := rigidity_global_const _ (bloch_difference_derivative I J k) t b
  rw [hp,hq,hr] at h
  constructor
  · nlinarith [sq_nonneg ((I.Q t).eval k-(J.Q t).eval k),sq_nonneg ((I.R t).eval k-(J.R t).eval k)]
  constructor
  · nlinarith [sq_nonneg ((I.P t).eval k-(J.P t).eval k),sq_nonneg ((I.R t).eval k-(J.R t).eval k)]
  · nlinarith [sq_nonneg ((I.P t).eval k-(J.P t).eval k),sq_nonneg ((I.Q t).eval k-(J.Q t).eval k)]

theorem bloch_polynomial_initial_unique {M : ℝ → ℝ} {T U : ℝ}
    (I : RigidityBlochInvariant M T) (J : RigidityBlochInvariant M U) (b : ℝ)
    (hp : I.P b=J.P b) (hq : I.Q b=J.Q b) (hr : I.R b=J.R b) :
    I.P=J.P ∧ I.Q=J.Q ∧ I.R=J.R := by
  have h (k t : ℝ) := bloch_initial_value_unique I J k b t (by rw [hp]) (by rw [hq]) (by rw [hr])
  constructor
  · funext t; apply Polynomial.funext; intro k; exact (h k t).1
  constructor
  · funext t; apply Polynomial.funext; intro k; exact (h k t).2.1
  · funext t; apply Polynomial.funext; intro k; exact (h k t).2.2

theorem bloch_gram_identity (p q r x y z : ℝ) :
    (p^2+q^2+r^2)*(x^2+y^2+z^2)-(p*x+q*y+r*z)^2 =
    (q*z-r*y)^2+(r*x-p*z)^2+(p*y-q*x)^2 := by ring

theorem bloch_gram_nonnegative (p q r x y z : ℝ) :
    0 ≤ (p^2+q^2+r^2)*(x^2+y^2+z^2)-(p*x+q*y+r*z)^2 := by
  rw [bloch_gram_identity]
  positivity

theorem bloch_gram_zero (p q r x y z : ℝ)
    (h : (p^2+q^2+r^2)*(x^2+y^2+z^2)-(p*x+q*y+r*z)^2=0) :
    q*z-r*y=0 ∧ r*x-p*z=0 ∧ p*y-q*x=0 := by
  rw [bloch_gram_identity] at h
  constructor
  · nlinarith [sq_nonneg (r*x-p*z),sq_nonneg (p*y-q*x)]
  constructor
  · nlinarith [sq_nonneg (q*z-r*y),sq_nonneg (p*y-q*x)]
  · nlinarith [sq_nonneg (q*z-r*y),sq_nonneg (r*x-p*z)]

theorem bloch_gram_global {M : ℝ → ℝ} {T U : ℝ}
    (I : RigidityBlochInvariant M T) (J : RigidityBlochInvariant M U) (k b t : ℝ) :
    (((I.Q t).eval k*(J.R t).eval k-(I.R t).eval k*(J.Q t).eval k)^2+
    ((I.R t).eval k*(J.P t).eval k-(I.P t).eval k*(J.R t).eval k)^2+
    ((I.P t).eval k*(J.Q t).eval k-(I.Q t).eval k*(J.P t).eval k)^2) =
    (((I.Q b).eval k*(J.R b).eval k-(I.R b).eval k*(J.Q b).eval k)^2+
    ((I.R b).eval k*(J.P b).eval k-(I.P b).eval k*(J.R b).eval k)^2+
    ((I.P b).eval k*(J.Q b).eval k-(I.Q b).eval k*(J.P b).eval k)^2) := by
  rw [← bloch_gram_identity, ← bloch_gram_identity,
    bloch_norm_conserved I k t b, bloch_norm_conserved J k t b, bloch_joint_global I J k t b]

theorem bloch_cross_flow (m k p q r x y z : ℝ) :
    (2*k*p-2*m*r)*z+q*(2*m*y)-(2*m*q)*y-r*(2*k*x-2*m*z) = -2*k*(r*x-p*z) ∧
    (2*m*q)*x+r*(-2*k*y)-(-2*k*q)*z-p*(2*m*y) = 2*k*(q*z-r*y)-2*m*(p*y-q*x) ∧
    (-2*k*q)*y+p*(2*k*x-2*m*z)-(2*k*p-2*m*r)*x-q*(-2*k*y) = 2*m*(r*x-p*z) := by
  constructor
  · ring
  constructor <;> ring

theorem bloch_mass_sign_flow (m k p q r : ℝ) :
    -(-2*k*q) = -2*k*(-q) ∧
    -(2*k*p-2*m*r)=2*k*(-p)-2*(-m)*r ∧
    2*m*q=2*(-m)*(-q) := by
  constructor
  · ring
  constructor <;> ring

theorem bloch_mass_sign_norm (p q r : ℝ) : (-p)^2+(-q)^2+r^2=p^2+q^2+r^2 := by ring

theorem bloch_reflection_flow (m k p q r : ℝ) :
    -(-2*k*q) = -2*k*(-q) ∧
    2*k*p-2*m*r=2*k*p-2*m*r ∧
    -(2*m*q)=2*m*(-q) := by
  constructor
  · ring
  constructor
  · rfl
  · ring

theorem bloch_scale_flow (m k p q r s : ℝ) :
    s*(-2*k*q)= -2*k*(s*q) ∧
    s*(2*k*p-2*m*r)=2*k*(s*p)-2*m*(s*r) ∧
    s*(2*m*q)=2*m*(s*q) := by
  constructor
  · ring
  constructor <;> ring

theorem bloch_scale_norm (p q r s : ℝ) :
    (s*p)^2+(s*q)^2+(s*r)^2=s^2*(p^2+q^2+r^2) := by ring

theorem bloch_scale_norm_positive (p q r s : ℝ) (hs : s ≠ 0) (h : 0<p^2+q^2+r^2) :
    0<(s*p)^2+(s*q)^2+(s*r)^2 := by
  rw [bloch_scale_norm]
  exact mul_pos (sq_pos_of_ne_zero hs) h

theorem hierarchy_zero_pair_propagates {M : ℝ → ℝ} (S : BlochCoefficientSystem M) (n : ℕ)
    (hr : ∀ t, S.r (n+1) t=0)
    (hnext : ∀ t, S.q (n+1) t=0) : ∀ t, S.p n t=0 := by
  intro t
  have hd : HasDerivAt (S.q (n+1)) 0 t := by
    have he : S.q (n+1) = fun _ => 0 := funext hnext
    rw [he]
    exact hasDerivAt_const t 0
  have h := (S.qstep n t).unique hd
  rw [hr t] at h
  linarith


/-! R63: projective rigidity, polynomial gauge freedom and periodic holonomy. -/
noncomputable def blochDot (p q r x y z : ℝ) : ℝ := p*x+q*y+r*z
noncomputable def blochLength (p q r : ℝ) : ℝ := p^2+q^2+r^2

theorem projective_residual_identity (p q r x y z : ℝ) :
    (blochLength p q r*x-blochDot p q r x y z*p)^2+
    (blochLength p q r*y-blochDot p q r x y z*q)^2+
    (blochLength p q r*z-blochDot p q r x y z*r)^2 =
    blochLength p q r*(blochLength p q r*blochLength x y z-(blochDot p q r x y z)^2) := by
  unfold blochLength blochDot
  ring

theorem projective_gram_proportional (p q r x y z : ℝ)
    (h : blochLength p q r*blochLength x y z=(blochDot p q r x y z)^2) :
    blochLength p q r*x=blochDot p q r x y z*p ∧
    blochLength p q r*y=blochDot p q r x y z*q ∧
    blochLength p q r*z=blochDot p q r x y z*r := by
  have hh := projective_residual_identity p q r x y z
  rw [h, sub_self, mul_zero] at hh
  constructor
  · nlinarith [sq_nonneg (blochLength p q r*y-blochDot p q r x y z*q),sq_nonneg (blochLength p q r*z-blochDot p q r x y z*r)]
  constructor
  · nlinarith [sq_nonneg (blochLength p q r*x-blochDot p q r x y z*p),sq_nonneg (blochLength p q r*z-blochDot p q r x y z*r)]
  · nlinarith [sq_nonneg (blochLength p q r*x-blochDot p q r x y z*p),sq_nonneg (blochLength p q r*y-blochDot p q r x y z*q)]

theorem projective_gram_converse (p q r x y z a : ℝ)
    (hx : x=a*p) (hy : y=a*q) (hz : z=a*r) :
    blochLength p q r*blochLength x y z=(blochDot p q r x y z)^2 := by
  rw [hx,hy,hz]
  unfold blochLength blochDot
  ring

theorem projective_ratio_unique (p q r a b : ℝ) (h : 0<blochLength p q r)
    (hp : a*p=b*p) (hq : a*q=b*q) (hr : a*r=b*r) : a=b := by
  have hh : (a-b)*blochLength p q r=0 := by
    unfold blochLength
    linear_combination p*hp+q*hq+r*hr
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (ne_of_gt h))

theorem projective_global_gram {M : ℝ → ℝ} {T U : ℝ}
    (I : RigidityBlochInvariant M T) (J : RigidityBlochInvariant M U) (k b t : ℝ) :
    blochLength ((I.P t).eval k) ((I.Q t).eval k) ((I.R t).eval k)*
    blochLength ((J.P t).eval k) ((J.Q t).eval k) ((J.R t).eval k)-
    (blochDot ((I.P t).eval k) ((I.Q t).eval k) ((I.R t).eval k) ((J.P t).eval k) ((J.Q t).eval k) ((J.R t).eval k))^2 =
    blochLength ((I.P b).eval k) ((I.Q b).eval k) ((I.R b).eval k)*
    blochLength ((J.P b).eval k) ((J.Q b).eval k) ((J.R b).eval k)-
    (blochDot ((I.P b).eval k) ((I.Q b).eval k) ((I.R b).eval k) ((J.P b).eval k) ((J.Q b).eval k) ((J.R b).eval k))^2 := by
  unfold blochLength blochDot
  rw [bloch_norm_conserved I k t b,bloch_norm_conserved J k t b,bloch_joint_global I J k t b]

noncomputable def blochGauge {M : ℝ → ℝ} {T : ℝ} (I : RigidityBlochInvariant M T)
    (A : Polynomial ℝ) (hA : ∀ k : ℝ, A.eval k ≠ 0) : RigidityBlochInvariant M T where
  P t := A*I.P t
  Q t := A*I.Q t
  R t := A*I.R t
  positive_norm t k := by
    simp only [Polynomial.eval_mul]
    exact bloch_scale_norm_positive _ _ _ _ (hA k) (I.positive_norm t k)
  periodic_P t := by
    change A * I.P (t + T) = A * I.P t
    rw [I.periodic_P t]
  periodic_Q t := by
    change A * I.Q (t + T) = A * I.Q t
    rw [I.periodic_Q t]
  periodic_R t := by
    change A * I.R (t + T) = A * I.R t
    rw [I.periodic_R t]
  exact_bloch k t := by
    obtain ⟨hp,hq,hr⟩ := I.exact_bloch k t
    simp only [Polynomial.eval_mul]
    constructor
    · convert hp.const_mul (A.eval k) using 1; ring
    constructor
    · convert hq.const_mul (A.eval k) using 1; ring
    · convert hr.const_mul (A.eval k) using 1; ring

theorem gauge_spectral_polynomial {M : ℝ → ℝ} {T : ℝ} (I : RigidityBlochInvariant M T)
    (A : Polynomial ℝ) (hA : ∀ k : ℝ, A.eval k ≠ 0) (t : ℝ) :
    (blochGauge I A hA).P t ^ 2+(blochGauge I A hA).Q t ^ 2+(blochGauge I A hA).R t ^ 2 =
    A^2*(I.P t^2+I.Q t^2+I.R t^2) := by
  change (A*I.P t)^2+(A*I.Q t)^2+(A*I.R t)^2=A^2*(I.P t^2+I.Q t^2+I.R t^2)
  ring

theorem gauge_positive_quadratic (e : ℝ) (he : 0<e) (k : ℝ) :
    (Polynomial.X^2+Polynomial.C e : Polynomial ℝ).eval k ≠ 0 := by
  simp only [Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C]
  exact ne_of_gt (by positivity)

theorem gauge_no_real_zero (a p q r : ℝ) (h : 0<(a*p)^2+(a*q)^2+(a*r)^2) : a≠0 := by
  intro ha
  simp [ha] at h

noncomputable def blochDet (p q r x y z a b c : ℝ) : ℝ := p*(y*c-z*b)-q*(x*c-z*a)+r*(x*b-y*a)

theorem bloch_triple_derivative {M : ℝ → ℝ} {T U V : ℝ}
    (I : RigidityBlochInvariant M T) (J : RigidityBlochInvariant M U) (K : RigidityBlochInvariant M V) (k t : ℝ) :
    HasDerivAt (fun u => blochDet ((I.P u).eval k) ((I.Q u).eval k) ((I.R u).eval k)
      ((J.P u).eval k) ((J.Q u).eval k) ((J.R u).eval k) ((K.P u).eval k) ((K.Q u).eval k) ((K.R u).eval k)) 0 t := by
  obtain ⟨hp,hq,hr⟩ := I.exact_bloch k t
  obtain ⟨hx,hy,hz⟩ := J.exact_bloch k t
  obtain ⟨ha,hb,hc⟩ := K.exact_bloch k t
  unfold blochDet
  convert ((hp.mul ((hy.mul hc).sub (hz.mul hb))).sub (hq.mul ((hx.mul hc).sub (hz.mul ha)))).add (hr.mul ((hx.mul hb).sub (hy.mul ha))) using 1
  dsimp
  ring

theorem bloch_triple_global {M : ℝ → ℝ} {T U V : ℝ}
    (I : RigidityBlochInvariant M T) (J : RigidityBlochInvariant M U) (K : RigidityBlochInvariant M V) (k b t : ℝ) :
    blochDet ((I.P t).eval k) ((I.Q t).eval k) ((I.R t).eval k) ((J.P t).eval k) ((J.Q t).eval k) ((J.R t).eval k) ((K.P t).eval k) ((K.Q t).eval k) ((K.R t).eval k) =
    blochDet ((I.P b).eval k) ((I.Q b).eval k) ((I.R b).eval k) ((J.P b).eval k) ((J.Q b).eval k) ((J.R b).eval k) ((K.P b).eval k) ((K.Q b).eval k) ((K.R b).eval k) := by
  exact rigidity_global_const _ (bloch_triple_derivative I J K k) t b

theorem bloch_triple_gram (p q r x y z a b c : ℝ) :
    (blochDet p q r x y z a b c)^2 =
    blochLength p q r*blochLength x y z*blochLength a b c+
    2*blochDot p q r x y z*blochDot x y z a b c*blochDot p q r a b c-
    blochLength p q r*(blochDot x y z a b c)^2-
    blochLength x y z*(blochDot p q r a b c)^2-
    blochLength a b c*(blochDot p q r x y z)^2 := by
  unfold blochDet blochLength blochDot
  ring

theorem holonomy_two_fixed_cross (a b c d e f g h i p q r x y z : ℝ)
    (hp : a*p+b*q+c*r=p) (hq : d*p+e*q+f*r=q) (hr : g*p+h*q+i*r=r)
    (hx : a*x+b*y+c*z=x) (hy : d*x+e*y+f*z=y) (hz : g*x+h*y+i*z=z)
    (hcross : a*(q*z-r*y)+b*(r*x-p*z)+c*(p*y-q*x)=q*z-r*y ∧
      d*(q*z-r*y)+e*(r*x-p*z)+f*(p*y-q*x)=r*x-p*z ∧
      g*(q*z-r*y)+h*(r*x-p*z)+i*(p*y-q*x)=p*y-q*x)
    (hn : 0<(q*z-r*y)^2+(r*x-p*z)^2+(p*y-q*x)^2) :
    a=1 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=1 ∧ f=0 ∧ g=0 ∧ h=0 ∧ i=1 := by
  obtain ⟨h1,h2,h3⟩ := hcross
  have row (A B C : ℝ) (u : A*p+B*q+C*r=0) (v : A*x+B*y+C*z=0)
      (w : A*(q*z-r*y)+B*(r*x-p*z)+C*(p*y-q*x)=0) : A=0 ∧ B=0 ∧ C=0 := by
    have ha : A*((q*z-r*y)^2+(r*x-p*z)^2+(p*y-q*x)^2)=0 := by
      linear_combination (y*(p*y-q*x)-z*(r*x-p*z))*u+(r*(r*x-p*z)-q*(p*y-q*x))*v+(q*z-r*y)*w
    have hb : B*((q*z-r*y)^2+(r*x-p*z)^2+(p*y-q*x)^2)=0 := by
      linear_combination (z*(q*z-r*y)-x*(p*y-q*x))*u+(p*(p*y-q*x)-r*(q*z-r*y))*v+(r*x-p*z)*w
    have hc : C*((q*z-r*y)^2+(r*x-p*z)^2+(p*y-q*x)^2)=0 := by
      linear_combination (x*(r*x-p*z)-y*(q*z-r*y))*u+(q*(q*z-r*y)-p*(r*x-p*z))*v+(p*y-q*x)*w
    exact ⟨(mul_eq_zero.mp ha).resolve_right (ne_of_gt hn),(mul_eq_zero.mp hb).resolve_right (ne_of_gt hn),(mul_eq_zero.mp hc).resolve_right (ne_of_gt hn)⟩
  obtain ⟨ha,hb,hc⟩ := row (a-1) b c (by linear_combination hp) (by linear_combination hx) (by linear_combination h1)
  obtain ⟨hd,he,hf⟩ := row d (e-1) f (by linear_combination hq) (by linear_combination hy) (by linear_combination h2)
  obtain ⟨hg,hh,hi⟩ := row g h (i-1) (by linear_combination hr) (by linear_combination hz) (by linear_combination h3)
  exact ⟨sub_eq_zero.mp ha,hb,hc,hd,sub_eq_zero.mp he,hf,hg,hh,sub_eq_zero.mp hi⟩

theorem cross_orthogonal_left (p q r x y z : ℝ) : p*(q*z-r*y)+q*(r*x-p*z)+r*(p*y-q*x)=0 := by ring

theorem cross_orthogonal_right (p q r x y z : ℝ) : x*(q*z-r*y)+y*(r*x-p*z)+z*(p*y-q*x)=0 := by ring

theorem cross_double_left (p q r x y z : ℝ) : q*(p*y-q*x)-r*(r*x-p*z)=p*(p*x+q*y+r*z)-x*(p^2+q^2+r^2) := by ring

theorem cross_double_middle (p q r x y z : ℝ) : r*(q*z-r*y)-p*(p*y-q*x)=q*(p*x+q*y+r*z)-y*(p^2+q^2+r^2) := by ring

theorem cross_double_right (p q r x y z : ℝ) : p*(r*x-p*z)-q*(q*z-r*y)=r*(p*x+q*y+r*z)-z*(p^2+q^2+r^2) := by ring


-- R66: global projective transport and polynomial gauge identifiability.
theorem projective_transport {M : ℝ → ℝ} {T U : ℝ}
    (I : RigidityBlochInvariant M T) (J : RigidityBlochInvariant M U) (k b t a : ℝ)
    (hp : (J.P b).eval k = a*(I.P b).eval k)
    (hq : (J.Q b).eval k = a*(I.Q b).eval k)
    (hr : (J.R b).eval k = a*(I.R b).eval k) :
    (J.P t).eval k = a*(I.P t).eval k ∧
    (J.Q t).eval k = a*(I.Q t).eval k ∧
    (J.R t).eval k = a*(I.R t).eval k := by
  let G := blochGauge I (Polynomial.C (if a = 0 then 1 else a)) (by
    intro x
    simp only [Polynomial.eval_C]
    split_ifs with h
    · norm_num
    · exact h)
  have ha : a ≠ 0 := by
    intro h
    have hn := J.positive_norm b k
    rw [hp,hq,hr,h] at hn
    norm_num at hn
  have ep (u : ℝ) : (G.P u).eval k = a*(I.P u).eval k := by
    simp [G,blochGauge,ha]
  have eq (u : ℝ) : (G.Q u).eval k = a*(I.Q u).eval k := by
    simp [G,blochGauge,ha]
  have er (u : ℝ) : (G.R u).eval k = a*(I.R u).eval k := by
    simp [G,blochGauge,ha]
  obtain ⟨h1,h2,h3⟩ := bloch_initial_value_unique J G k b t
    (hp.trans (ep b).symm) (hq.trans (eq b).symm) (hr.trans (er b).symm)
  exact ⟨h1.trans (ep t),h2.trans (eq t),h3.trans (er t)⟩

theorem gauge_polynomial_transport {M : ℝ → ℝ} {T U : ℝ}
    (I : RigidityBlochInvariant M T) (J : RigidityBlochInvariant M U)
    (A : Polynomial ℝ) (hA : ∀ k : ℝ, A.eval k ≠ 0) (b : ℝ)
    (hp : J.P b = A*I.P b) (hq : J.Q b = A*I.Q b) (hr : J.R b = A*I.R b) :
    J.P = (fun t => A*I.P t) ∧ J.Q = (fun t => A*I.Q t) ∧ J.R = (fun t => A*I.R t) := by
  exact bloch_polynomial_initial_unique J (blochGauge I A hA) b hp hq hr

theorem gauge_factor_unique {M : ℝ → ℝ} {T : ℝ}
    (I : RigidityBlochInvariant M T) (A B : Polynomial ℝ) (t : ℝ)
    (hp : A*I.P t=B*I.P t) (hq : A*I.Q t=B*I.Q t) (hr : A*I.R t=B*I.R t) : A=B := by
  apply Polynomial.funext
  intro k
  apply projective_ratio_unique ((I.P t).eval k) ((I.Q t).eval k) ((I.R t).eval k)
  · exact I.positive_norm t k
  · simpa only [Polynomial.eval_mul] using congrArg (Polynomial.eval k) hp
  · simpa only [Polynomial.eval_mul] using congrArg (Polynomial.eval k) hq
  · simpa only [Polynomial.eval_mul] using congrArg (Polynomial.eval k) hr

theorem gauge_factor_necessary {M : ℝ → ℝ} {T U : ℝ}
    (I : RigidityBlochInvariant M T) (J : RigidityBlochInvariant M U)
    (A : Polynomial ℝ) (b : ℝ)
    (hp : J.P b=A*I.P b) (hq : J.Q b=A*I.Q b) (hr : J.R b=A*I.R b) :
    ∀ k : ℝ, A.eval k ≠ 0 := by
  intro k hk
  have hn := J.positive_norm b k
  rw [hp,hq,hr] at hn
  simp [Polynomial.eval_mul,hk] at hn

theorem gauge_spectrum_factor_necessary {M : ℝ → ℝ} {T U : ℝ}
    (I : RigidityBlochInvariant M T) (J : RigidityBlochInvariant M U)
    (A : Polynomial ℝ) (b t : ℝ)
    (hp : J.P b=A*I.P b) (hq : J.Q b=A*I.Q b) (hr : J.R b=A*I.R b) :
    J.P t^2+J.Q t^2+J.R t^2=A^2*(I.P t^2+I.Q t^2+I.R t^2) := by
  obtain ⟨h1,h2,h3⟩ := gauge_polynomial_transport I J A (gauge_factor_necessary I J A b hp hq hr) b hp hq hr
  rw [h1,h2,h3]
  dsimp
  ring

theorem projective_scalar_exists_unique (p q r x y z : ℝ)
    (hn : 0<blochLength p q r)
    (h : blochLength p q r*blochLength x y z=(blochDot p q r x y z)^2) :
    ∃! a : ℝ, x=a*p ∧ y=a*q ∧ z=a*r := by
  obtain ⟨hp,hq,hr⟩ := projective_gram_proportional p q r x y z h
  refine ⟨blochDot p q r x y z / blochLength p q r, ?_, ?_⟩
  · constructor
    · field_simp [ne_of_gt hn]; nlinarith only [hp]
    constructor
    · field_simp [ne_of_gt hn]; nlinarith only [hq]
    · field_simp [ne_of_gt hn]; nlinarith only [hr]
  · intro a ha
    apply projective_ratio_unique p q r a _ hn
    · rw [← ha.1]; field_simp [ne_of_gt hn]; nlinarith only [hp]
    · rw [← ha.2.1]; field_simp [ne_of_gt hn]; nlinarith only [hq]
    · rw [← ha.2.2]; field_simp [ne_of_gt hn]; nlinarith only [hr]

/-! R68: denominator-free projective transport and primitive-frame rigidity. -/
theorem weighted_bloch_transport {M : ℝ → ℝ} {T U : ℝ}
    (I : RigidityBlochInvariant M T) (J : RigidityBlochInvariant M U)
    (k b t a d : ℝ)
    (hp : a*(I.P b).eval k=d*(J.P b).eval k)
    (hq : a*(I.Q b).eval k=d*(J.Q b).eval k)
    (hr : a*(I.R b).eval k=d*(J.R b).eval k) :
    a*(I.P t).eval k=d*(J.P t).eval k ∧
    a*(I.Q t).eval k=d*(J.Q t).eval k ∧
    a*(I.R t).eval k=d*(J.R t).eval k := by
  have hn : (a*(I.P t).eval k-d*(J.P t).eval k)^2+
      (a*(I.Q t).eval k-d*(J.Q t).eval k)^2+
      (a*(I.R t).eval k-d*(J.R t).eval k)^2=0 := by
    calc
      _ = a^2*(((I.P t).eval k)^2+((I.Q t).eval k)^2+((I.R t).eval k)^2)+
        d^2*(((J.P t).eval k)^2+((J.Q t).eval k)^2+((J.R t).eval k)^2)-
        2*a*d*((I.P t).eval k*(J.P t).eval k+(I.Q t).eval k*(J.Q t).eval k+(I.R t).eval k*(J.R t).eval k) := by ring
      _ = _ := by
        rw [bloch_norm_conserved I k t b,bloch_norm_conserved J k t b,bloch_joint_global I J k t b]
        calc
          _ = (a*(I.P b).eval k-d*(J.P b).eval k)^2+
              (a*(I.Q b).eval k-d*(J.Q b).eval k)^2+
              (a*(I.R b).eval k-d*(J.R b).eval k)^2 := by ring
          _ = 0 := by rw [hp,hq,hr]; ring
  exact ⟨by nlinarith [sq_nonneg (a*(I.Q t).eval k-d*(J.Q t).eval k),sq_nonneg (a*(I.R t).eval k-d*(J.R t).eval k)],
    by nlinarith [sq_nonneg (a*(I.P t).eval k-d*(J.P t).eval k),sq_nonneg (a*(I.R t).eval k-d*(J.R t).eval k)],
    by nlinarith [sq_nonneg (a*(I.P t).eval k-d*(J.P t).eval k),sq_nonneg (a*(I.Q t).eval k-d*(J.Q t).eval k)]⟩

theorem polynomial_weighted_transport {M : ℝ → ℝ} {T U : ℝ}
    (I : RigidityBlochInvariant M T) (J : RigidityBlochInvariant M U)
    (A B : Polynomial ℝ) (b t : ℝ)
    (hp : A*I.P b=B*J.P b) (hq : A*I.Q b=B*J.Q b) (hr : A*I.R b=B*J.R b) :
    A*I.P t=B*J.P t ∧ A*I.Q t=B*J.Q t ∧ A*I.R t=B*J.R t := by
  have h (k : ℝ) := weighted_bloch_transport I J k b t (A.eval k) (B.eval k)
    (by simpa only [Polynomial.eval_mul] using congrArg (Polynomial.eval k) hp)
    (by simpa only [Polynomial.eval_mul] using congrArg (Polynomial.eval k) hq)
    (by simpa only [Polynomial.eval_mul] using congrArg (Polynomial.eval k) hr)
  refine ⟨Polynomial.funext (fun k => ?_),Polynomial.funext (fun k => ?_),Polynomial.funext (fun k => ?_)⟩
  · simpa only [Polynomial.eval_mul] using (h k).1
  · simpa only [Polynomial.eval_mul] using (h k).2.1
  · simpa only [Polynomial.eval_mul] using (h k).2.2

-- Explicit Bezout certificates avoid any unproved gcd or minimality assumption.
def PrimitiveBlochTriple (p q r : Polynomial ℝ) : Prop :=
  ∃ x y z : Polynomial ℝ, x*p+y*q+z*r=1

theorem primitive_common_factor_unit (p q r a x y z : Polynomial ℝ)
    (h : PrimitiveBlochTriple p q r) (hp : p=a*x) (hq : q=a*y) (hr : r=a*z) :
    ∃ b : Polynomial ℝ, a*b=1 := by
  obtain ⟨u,v,w,hh⟩ := h
  refine ⟨u*x+v*y+w*z,?_⟩
  rw [hp,hq,hr] at hh
  linear_combination hh

theorem primitive_projective_factor (p q r x y z : Polynomial ℝ)
    (h : PrimitiveBlochTriple p q r)
    (h1 : p*y=q*x) (h2 : p*z=r*x) (h3 : q*z=r*y) :
    ∃ a : Polynomial ℝ, x=a*p ∧ y=a*q ∧ z=a*r := by
  obtain ⟨u,v,w,hh⟩ := h
  refine ⟨u*x+v*y+w*z,?_,?_,?_⟩
  · linear_combination -x*hh-v*h1-w*h2
  · linear_combination -y*hh+u*h1-w*h3
  · linear_combination -z*hh+u*h2+v*h3

theorem primitive_factor_unique (p q r a b : Polynomial ℝ)
    (h : PrimitiveBlochTriple p q r)
    (hp : a*p=b*p) (hq : a*q=b*q) (hr : a*r=b*r) : a=b := by
  obtain ⟨u,v,w,hh⟩ := h
  linear_combination u*hp+v*hq+w*hr-(a-b)*hh

theorem primitive_projective_exists_unique (p q r x y z : Polynomial ℝ)
    (h : PrimitiveBlochTriple p q r)
    (h1 : p*y=q*x) (h2 : p*z=r*x) (h3 : q*z=r*y) :
    ∃! a : Polynomial ℝ, x=a*p ∧ y=a*q ∧ z=a*r := by
  obtain ⟨a,ha⟩ := primitive_projective_factor p q r x y z h h1 h2 h3
  refine ⟨a,ha,?_⟩
  intro b hb
  exact primitive_factor_unique p q r b a h (hb.1.symm.trans ha.1) (hb.2.1.symm.trans ha.2.1) (hb.2.2.symm.trans ha.2.2)

theorem primitive_pair_unit (p q r x y z : Polynomial ℝ)
    (h : PrimitiveBlochTriple p q r) (j : PrimitiveBlochTriple x y z)
    (h1 : p*y=q*x) (h2 : p*z=r*x) (h3 : q*z=r*y) :
    ∃ a b : Polynomial ℝ, a*b=1 ∧ x=a*p ∧ y=a*q ∧ z=a*r := by
  obtain ⟨a,hp,hq,hr⟩ := primitive_projective_factor p q r x y z h h1 h2 h3
  obtain ⟨b,hb⟩ := primitive_common_factor_unit x y z a p q r j hp hq hr
  exact ⟨a,b,hb,hp,hq,hr⟩

theorem primitive_global_gauge {M : ℝ → ℝ} {T U : ℝ}
    (I : RigidityBlochInvariant M T) (J : RigidityBlochInvariant M U) (b : ℝ)
    (h : PrimitiveBlochTriple (I.P b) (I.Q b) (I.R b))
    (h1 : I.P b*J.Q b=I.Q b*J.P b)
    (h2 : I.P b*J.R b=I.R b*J.P b)
    (h3 : I.Q b*J.R b=I.R b*J.Q b) :
    ∃ A : Polynomial ℝ, (∀ k : ℝ, A.eval k ≠ 0) ∧
      J.P=(fun t => A*I.P t) ∧ J.Q=(fun t => A*I.Q t) ∧ J.R=(fun t => A*I.R t) := by
  obtain ⟨A,hp,hq,hr⟩ := primitive_projective_factor _ _ _ _ _ _ h h1 h2 h3
  have hA := gauge_factor_necessary I J A b hp hq hr
  exact ⟨A,hA,gauge_polynomial_transport I J A hA b hp hq hr⟩

theorem gauge_equal_spectrum_sign (A S : Polynomial ℝ) (hS : S ≠ 0)
    (h : A^2*S=S) : A=1 ∨ A= -1 := by
  have hh : (A-1)*(A+1)*S=0 := by linear_combination h
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hS) with h1 | h2
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (by linear_combination h2)

theorem bloch_spectrum_nonzero {M : ℝ → ℝ} {T : ℝ}
    (I : RigidityBlochInvariant M T) (t : ℝ) : I.P t^2+I.Q t^2+I.R t^2 ≠ 0 := by
  intro h
  have he := congrArg (Polynomial.eval (0:ℝ)) h
  simp only [Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_zero] at he
  exact (ne_of_gt (I.positive_norm t 0)) he

theorem primitive_equal_spectrum_sign {M : ℝ → ℝ} {T U : ℝ}
    (I : RigidityBlochInvariant M T) (J : RigidityBlochInvariant M U) (b : ℝ)
    (h : PrimitiveBlochTriple (I.P b) (I.Q b) (I.R b))
    (h1 : I.P b*J.Q b=I.Q b*J.P b)
    (h2 : I.P b*J.R b=I.R b*J.P b)
    (h3 : I.Q b*J.R b=I.R b*J.Q b)
    (hs : J.P b^2+J.Q b^2+J.R b^2=I.P b^2+I.Q b^2+I.R b^2) :
    ∃ A : Polynomial ℝ, (A=1 ∨ A= -1) ∧
      J.P=(fun t => A*I.P t) ∧ J.Q=(fun t => A*I.Q t) ∧ J.R=(fun t => A*I.R t) := by
  obtain ⟨A,hp,hq,hr⟩ := primitive_projective_factor _ _ _ _ _ _ h h1 h2 h3
  have he := gauge_spectrum_factor_necessary I J A b b hp hq hr
  have ha := gauge_equal_spectrum_sign A _ (bloch_spectrum_nonzero I b) (he.symm.trans hs)
  exact ⟨A,ha,gauge_polynomial_transport I J A (gauge_factor_necessary I J A b hp hq hr) b hp hq hr⟩

/-! R69: primitive existence at a slice, cancellation, and a conditional
holonomy-to-projectivity bridge. No spectral simplicity is assumed as a theorem. -/
theorem primitive_slice_from_common_generator (p q r g u v w x y z : Polynomial ℝ)
    (hg : g ≠ 0) (hp : p=g*x) (hq : q=g*y) (hr : r=g*z)
    (hb : u*p+v*q+w*r=g) : PrimitiveBlochTriple x y z := by
  refine ⟨u,v,w,?_⟩
  have h : g*(u*x+v*y+w*z-1)=0 := by
    rw [hp,hq,hr] at hb
    linear_combination hb
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hg)

theorem primitive_slice_gcd_certificate (p q r : Polynomial ℝ) :
    ∃ g u v w : Polynomial ℝ, g ∣ p ∧ g ∣ q ∧ g ∣ r ∧ u*p+v*q+w*r=g := by
  let a := EuclideanDomain.gcd p q
  let g := EuclideanDomain.gcd a r
  have ha : a ∣ p ∧ a ∣ q := by
    constructor
    · dsimp [a]; exact EuclideanDomain.gcd_dvd_left _ _
    · dsimp [a]; exact EuclideanDomain.gcd_dvd_right _ _
  have hg : g ∣ a ∧ g ∣ r := by
    constructor
    · dsimp [g]; exact EuclideanDomain.gcd_dvd_left _ _
    · dsimp [g]; exact EuclideanDomain.gcd_dvd_right _ _
  have hab : ∃ u v : Polynomial ℝ, u*p+v*q=a := by
    refine ⟨EuclideanDomain.gcdA p q,EuclideanDomain.gcdB p q,?_⟩
    dsimp [a]
    have h := EuclideanDomain.gcd_eq_gcd_ab p q
    linear_combination -h
  have hgb : ∃ u v : Polynomial ℝ, u*a+v*r=g := by
    refine ⟨EuclideanDomain.gcdA a r,EuclideanDomain.gcdB a r,?_⟩
    dsimp [g]
    have h := EuclideanDomain.gcd_eq_gcd_ab a r
    linear_combination -h
  obtain ⟨u,v,hu⟩ := hab
  obtain ⟨s,t,hs⟩ := hgb
  refine ⟨g,s*u,s*v,t,dvd_trans hg.1 ha.1,dvd_trans hg.1 ha.2,hg.2,?_⟩
  linear_combination hs+s*hu

theorem primitive_slice_exists (p q r : Polynomial ℝ) (hn : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0) :
    ∃ g x y z : Polynomial ℝ, g ≠ 0 ∧ p=g*x ∧ q=g*y ∧ r=g*z ∧ PrimitiveBlochTriple x y z := by
  obtain ⟨g,u,v,w,hp,hq,hr,hb⟩ := primitive_slice_gcd_certificate p q r
  obtain ⟨x,hx⟩ := hp
  obtain ⟨y,hy⟩ := hq
  obtain ⟨z,hz⟩ := hr
  have hg : g ≠ 0 := by
    intro h
    rw [h,zero_mul] at hx hy hz
    exact hn.elim (fun h => h hx) (fun h => h.elim (fun h => h hy) (fun h => h hz))
  exact ⟨g,x,y,z,hg,hx,hy,hz,primitive_slice_from_common_generator p q r g u v w x y z hg hx hy hz hb⟩

theorem primitive_slice_positive_factor (p q r g x y z : Polynomial ℝ)
    (hp : p=g*x) (hq : q=g*y) (hr : r=g*z)
    (hn : ∀ k : ℝ, 0 < (p.eval k)^2+(q.eval k)^2+(r.eval k)^2) :
    ∀ k : ℝ, g.eval k ≠ 0 := by
  intro k hk
  have h := hn k
  rw [hp,hq,hr] at h
  simp [Polynomial.eval_mul,hk] at h

theorem primitive_slice_positive (p q r g x y z : Polynomial ℝ)
    (hp : p=g*x) (hq : q=g*y) (hr : r=g*z)
    (hn : ∀ k : ℝ, 0 < (p.eval k)^2+(q.eval k)^2+(r.eval k)^2) :
    ∀ k : ℝ, 0 < (x.eval k)^2+(y.eval k)^2+(z.eval k)^2 := by
  intro k
  have h := hn k
  rw [hp,hq,hr] at h
  simp only [Polynomial.eval_mul] at h
  have he : 0 < (g.eval k)^2*((x.eval k)^2+(y.eval k)^2+(z.eval k)^2) := by
    convert h using 1; ring
  by_contra hn
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (g.eval k)) (le_of_not_gt hn))) he

theorem bloch_primitive_slice_exists {M : ℝ → ℝ} {T : ℝ}
    (I : RigidityBlochInvariant M T) (b : ℝ) :
    ∃ g x y z : Polynomial ℝ, (∀ k : ℝ, g.eval k ≠ 0) ∧
      I.P b=g*x ∧ I.Q b=g*y ∧ I.R b=g*z ∧ PrimitiveBlochTriple x y z := by
  have hn : I.P b ≠ 0 ∨ I.Q b ≠ 0 ∨ I.R b ≠ 0 := by
    by_contra h
    push Not at h
    have hs := bloch_spectrum_nonzero I b
    exact hs (by simp [h.1,h.2.1,h.2.2])
  obtain ⟨g,x,y,z,_,hp,hq,hr,hprim⟩ := primitive_slice_exists _ _ _ hn
  exact ⟨g,x,y,z,primitive_slice_positive_factor _ _ _ _ _ _ _ hp hq hr (I.positive_norm b),hp,hq,hr,hprim⟩

theorem primitive_slice_spectrum_factor (p q r g x y z : Polynomial ℝ)
    (hp : p=g*x) (hq : q=g*y) (hr : r=g*z) :
    p^2+q^2+r^2=g^2*(x^2+y^2+z^2) := by
  rw [hp,hq,hr]; ring

theorem primitive_slice_two_factorizations (p q r g h x y z a b c : Polynomial ℝ)
    (hg : g ≠ 0) (hh : h ≠ 0)
    (hx : p=g*x) (hy : q=g*y) (hz : r=g*z)
    (ha : p=h*a) (hb : q=h*b) (hc : r=h*c)
    (hprim : PrimitiveBlochTriple x y z) (hprim' : PrimitiveBlochTriple a b c) :
    ∃ A B : Polynomial ℝ, A*B=1 ∧ a=A*x ∧ b=A*y ∧ c=A*z := by
  have hgh : g*h ≠ 0 := mul_ne_zero hg hh
  have h1 : x*b=y*a := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show g*h*(x*b-y*a)=0 by
      calc
        _ = (g*x)*(h*b)-(g*y)*(h*a) := by ring
        _ = p*q-q*p := by rw [← hx,← hy,← hb,← ha]
        _ = 0 := by ring)).resolve_left hgh
  have h2 : x*c=z*a := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show g*h*(x*c-z*a)=0 by
      calc
        _ = (g*x)*(h*c)-(g*z)*(h*a) := by ring
        _ = p*r-r*p := by rw [← hx,← hz,← hc,← ha]
        _ = 0 := by ring)).resolve_left hgh
  have h3 : y*c=z*b := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show g*h*(y*c-z*b)=0 by
      calc
        _ = (g*y)*(h*c)-(g*z)*(h*b) := by ring
        _ = q*r-r*q := by rw [← hy,← hz,← hc,← hb]
        _ = 0 := by ring)).resolve_left hgh
  exact primitive_pair_unit _ _ _ _ _ _ hprim hprim' h1 h2 h3

-- A nonidentity orientation-preserving holonomy cannot fix two independent axes.
theorem holonomy_nonidentity_axes (a b c d e f g h i p q r x y z : ℝ)
    (hp : a*p+b*q+c*r=p) (hq : d*p+e*q+f*r=q) (hr : g*p+h*q+i*r=r)
    (hx : a*x+b*y+c*z=x) (hy : d*x+e*y+f*z=y) (hz : g*x+h*y+i*z=z)
    (hc : a*(q*z-r*y)+b*(r*x-p*z)+c*(p*y-q*x)=q*z-r*y ∧
      d*(q*z-r*y)+e*(r*x-p*z)+f*(p*y-q*x)=r*x-p*z ∧
      g*(q*z-r*y)+h*(r*x-p*z)+i*(p*y-q*x)=p*y-q*x)
    (hn : ¬ (a=1 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=1 ∧ f=0 ∧ g=0 ∧ h=0 ∧ i=1)) :
    q*z-r*y=0 ∧ r*x-p*z=0 ∧ p*y-q*x=0 := by
  have hzero : (q*z-r*y)^2+(r*x-p*z)^2+(p*y-q*x)^2=0 := by
    by_contra hne
    exact hn (holonomy_two_fixed_cross a b c d e f g h i p q r x y z hp hq hr hx hy hz hc (lt_of_le_of_ne (by positivity) (Ne.symm hne)))
  apply bloch_gram_zero
  rw [bloch_gram_identity]
  exact hzero

theorem polynomial_projectivity_from_evaluations (p q r x y z : Polynomial ℝ)
    (h : ∀ k : ℝ, (q.eval k)*(z.eval k)-(r.eval k)*(y.eval k)=0 ∧
      (r.eval k)*(x.eval k)-(p.eval k)*(z.eval k)=0 ∧
      (p.eval k)*(y.eval k)-(q.eval k)*(x.eval k)=0) :
    p*y=q*x ∧ p*z=r*x ∧ q*z=r*y := by
  refine ⟨Polynomial.funext (fun k => ?_),Polynomial.funext (fun k => ?_),Polynomial.funext (fun k => ?_)⟩
  · simp only [Polynomial.eval_mul]; linarith [(h k).2.2]
  · simp only [Polynomial.eval_mul]; linarith [(h k).2.1]
  · simp only [Polynomial.eval_mul]; linarith [(h k).1]

theorem primitive_global_from_axes {M : ℝ → ℝ} {T U : ℝ}
    (I : RigidityBlochInvariant M T) (J : RigidityBlochInvariant M U) (b : ℝ)
    (hp : PrimitiveBlochTriple (I.P b) (I.Q b) (I.R b))
    (h : ∀ k : ℝ, ((I.Q b).eval k)*((J.R b).eval k)-((I.R b).eval k)*((J.Q b).eval k)=0 ∧
      ((I.R b).eval k)*((J.P b).eval k)-((I.P b).eval k)*((J.R b).eval k)=0 ∧
      ((I.P b).eval k)*((J.Q b).eval k)-((I.Q b).eval k)*((J.P b).eval k)=0) :
    ∃ A : Polynomial ℝ, (∀ k : ℝ, A.eval k ≠ 0) ∧
      J.P=(fun t => A*I.P t) ∧ J.Q=(fun t => A*I.Q t) ∧ J.R=(fun t => A*I.R t) := by
  obtain ⟨h1,h2,h3⟩ := polynomial_projectivity_from_evaluations _ _ _ _ _ _ h
  exact primitive_global_gauge I J b hp h1 h2 h3


-- Global division is conditional on polynomial divisibility at every time.
noncomputable def blochUngauge {M : ℝ → ℝ} {T : ℝ}
    (I : RigidityBlochInvariant M T) (g : Polynomial ℝ)
    (hg : ∀ k : ℝ, g.eval k ≠ 0)
    (hd : ∀ t, g ∣ I.P t ∧ g ∣ I.Q t ∧ g ∣ I.R t) : RigidityBlochInvariant M T := by
  let P := fun t => Classical.choose (hd t).1
  let Q := fun t => Classical.choose (hd t).2.1
  let R := fun t => Classical.choose (hd t).2.2
  have hp : ∀ t, I.P t = g * P t := fun t => Classical.choose_spec (hd t).1
  have hq : ∀ t, I.Q t = g * Q t := fun t => Classical.choose_spec (hd t).2.1
  have hr : ∀ t, I.R t = g * R t := fun t => Classical.choose_spec (hd t).2.2
  have gn : g ≠ 0 := by intro h; exact hg 0 (by simp [h])
  have ep (k t : ℝ) : (P t).eval k = (I.P t).eval k / g.eval k := by
    rw [hp t, Polynomial.eval_mul]; field_simp [hg k]
  have eq (k t : ℝ) : (Q t).eval k = (I.Q t).eval k / g.eval k := by
    rw [hq t, Polynomial.eval_mul]; field_simp [hg k]
  have er (k t : ℝ) : (R t).eval k = (I.R t).eval k / g.eval k := by
    rw [hr t, Polynomial.eval_mul]; field_simp [hg k]
  refine ⟨P,Q,R,?_,?_,?_,?_,?_⟩
  · intro t k
    exact primitive_slice_positive _ _ _ _ _ _ _ (hp t) (hq t) (hr t) (I.positive_norm t) k
  · intro t
    apply mul_left_cancel₀ gn
    exact (hp (t+T)).symm.trans ((I.periodic_P t).trans (hp t))
  · intro t
    apply mul_left_cancel₀ gn
    exact (hq (t+T)).symm.trans ((I.periodic_Q t).trans (hq t))
  · intro t
    apply mul_left_cancel₀ gn
    exact (hr (t+T)).symm.trans ((I.periodic_R t).trans (hr t))
  · intro k t
    obtain ⟨a,b,c⟩ := I.exact_bloch k t
    constructor
    · simp only [ep,eq]
      convert a.div_const (g.eval k) using 1; ring
    constructor
    · simp only [ep,eq,er]
      convert b.div_const (g.eval k) using 1; ring
    · simp only [eq,er]
      convert c.div_const (g.eval k) using 1; ring

theorem primitive_factor_degree_zero (a b : Polynomial ℝ) (h : a*b=1) : a.natDegree=0 := by
  have ha : a ≠ 0 := by intro ha; simp [ha] at h
  have hb : b ≠ 0 := by intro hb; simp [hb] at h
  have hd := congrArg Polynomial.natDegree h
  rw [Polynomial.natDegree_mul ha hb, Polynomial.natDegree_one] at hd
  omega

theorem primitive_projective_degree_rigidity (p q r x y z : Polynomial ℝ)
    (hp : PrimitiveBlochTriple p q r) (hx : PrimitiveBlochTriple x y z)
    (h1 : p*y=q*x) (h2 : p*z=r*x) (h3 : q*z=r*y) :
    p.natDegree=x.natDegree ∧ q.natDegree=y.natDegree ∧ r.natDegree=z.natDegree := by
  obtain ⟨a,b,hab,ha,hb,hc⟩ := primitive_pair_unit _ _ _ _ _ _ hp hx h1 h2 h3
  have hn : a ≠ 0 := by intro h; simp [h] at hab
  have hd := primitive_factor_degree_zero a b hab
  have step (u : Polynomial ℝ) : u.natDegree=(a*u).natDegree := by
    by_cases hu : u=0
    · simp [hu]
    · rw [Polynomial.natDegree_mul hn hu,hd,zero_add]
  rw [ha,hb,hc]
  exact ⟨step p,step q,step r⟩

theorem primitive_slice_spectrum_degree (p q r g x y z : Polynomial ℝ)
    (hg : g ≠ 0) (hs : x^2+y^2+z^2 ≠ 0)
    (hp : p=g*x) (hq : q=g*y) (hr : r=g*z) :
    (p^2+q^2+r^2).natDegree = 2*g.natDegree+(x^2+y^2+z^2).natDegree := by
  rw [primitive_slice_spectrum_factor _ _ _ _ _ _ _ hp hq hr,
    Polynomial.natDegree_mul (pow_ne_zero 2 hg) hs, Polynomial.natDegree_pow]

theorem primitive_triple_positive (p q r : Polynomial ℝ) (h : PrimitiveBlochTriple p q r) :
    ∀ k : ℝ, 0 < (p.eval k)^2+(q.eval k)^2+(r.eval k)^2 := by
  obtain ⟨a,b,c,h⟩ := h
  intro k
  have he := congrArg (Polynomial.eval k) h
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one] at he
  by_contra hn
  have hle := le_of_not_gt hn
  have hp : p.eval k=0 := by nlinarith [sq_nonneg (q.eval k),sq_nonneg (r.eval k)]
  have hq : q.eval k=0 := by nlinarith [sq_nonneg (p.eval k),sq_nonneg (r.eval k)]
  have hr : r.eval k=0 := by nlinarith [sq_nonneg (p.eval k),sq_nonneg (q.eval k)]
  simp [hp,hq,hr] at he

theorem primitive_slice_degree_minimal (p q r x y z : Polynomial ℝ)
    (hp : PrimitiveBlochTriple p q r)
    (h1 : p*y=q*x) (h2 : p*z=r*x) (h3 : q*z=r*y)
    (hn : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    p.natDegree ≤ x.natDegree ∧ q.natDegree ≤ y.natDegree ∧ r.natDegree ≤ z.natDegree := by
  obtain ⟨a,ha,hb,hc⟩ := primitive_projective_factor _ _ _ _ _ _ hp h1 h2 h3
  have an : a ≠ 0 := by
    intro h
    simp [h] at ha hb hc
    exact hn.elim (fun h => h ha) (fun h => h.elim (fun h => h hb) (fun h => h hc))
  have step (u : Polynomial ℝ) : u.natDegree ≤ (a*u).natDegree := by
    by_cases hu : u=0
    · simp [hu]
    · rw [Polynomial.natDegree_mul an hu]; omega
  rw [ha,hb,hc]
  exact ⟨step p,step q,step r⟩

theorem primitive_slice_no_nonconstant_common_factor (p q r g x y z : Polynomial ℝ)
    (h : PrimitiveBlochTriple p q r) (hp : p=g*x) (hq : q=g*y) (hr : r=g*z) :
    g.natDegree=0 := by
  obtain ⟨b,hb⟩ := primitive_common_factor_unit _ _ _ _ _ _ _ h hp hq hr
  exact primitive_factor_degree_zero g b hb


/-! R71: spectral obstruction to nonprimitive slices and global normalization
under a square-factor exclusion. The exclusion is an explicit hypothesis. -/
def NoNonconstantSquareFactor (S : Polynomial ℝ) : Prop :=
  ∀ g H : Polynomial ℝ, g ≠ 0 → S = g^2*H → g.natDegree=0

theorem bloch_spectrum_polynomial_conserved {M : ℝ → ℝ} {T : ℝ}
    (I : RigidityBlochInvariant M T) (x y : ℝ) :
    I.P x^2+I.Q x^2+I.R x^2=I.P y^2+I.Q y^2+I.R y^2 := by
  simpa only [pow_two] using bloch_joint_polynomial I I x y

theorem primitive_constant_factor_transfer (p q r g x y z : Polynomial ℝ)
    (hg : g ≠ 0) (hd : g.natDegree=0)
    (hp : p=g*x) (hq : q=g*y) (hr : r=g*z)
    (h : PrimitiveBlochTriple x y z) : PrimitiveBlochTriple p q r := by
  have hc : g = Polynomial.C (g.coeff 0) := by
    exact Polynomial.eq_C_of_natDegree_eq_zero hd
  have hn : g.coeff 0 ≠ 0 := by
    intro hz
    apply hg
    exact hc.trans (by rw [hz,Polynomial.C_0])
  obtain ⟨a,b,c,hab⟩ := h
  refine ⟨Polynomial.C (g.coeff 0)⁻¹*a,Polynomial.C (g.coeff 0)⁻¹*b,
    Polynomial.C (g.coeff 0)⁻¹*c,?_⟩
  have hi : Polynomial.C (g.coeff 0)⁻¹*g=1 := by
    calc
      _ = Polynomial.C (g.coeff 0)⁻¹ * Polynomial.C (g.coeff 0) :=
        congrArg (fun u => Polynomial.C (g.coeff 0)⁻¹ * u) hc
      _ = Polynomial.C ((g.coeff 0)⁻¹ * g.coeff 0) := by rw [Polynomial.C_mul]
      _ = 1 := by rw [inv_mul_cancel₀ hn,Polynomial.C_1]
  rw [hp,hq,hr]
  calc
    _ = (Polynomial.C (g.coeff 0)⁻¹*g)*(a*x+b*y+c*z) := by ring
    _ = 1 := by rw [hi,hab,mul_one]

theorem bloch_square_exclusion_global_primitive {M : ℝ → ℝ} {T : ℝ}
    (I : RigidityBlochInvariant M T) (b : ℝ)
    (h : NoNonconstantSquareFactor (I.P b^2+I.Q b^2+I.R b^2)) :
    ∀ t, PrimitiveBlochTriple (I.P t) (I.Q t) (I.R t) := by
  intro t
  obtain ⟨g,x,y,z,hg,hp,hq,hr,hprim⟩ := bloch_primitive_slice_exists I t
  have gn : g ≠ 0 := by intro hz; exact hg 0 (by simp [hz])
  have hd := h g (x^2+y^2+z^2) gn
    ((bloch_spectrum_polynomial_conserved I b t).trans
      (primitive_slice_spectrum_factor _ _ _ _ _ _ _ hp hq hr))
  exact primitive_constant_factor_transfer _ _ _ _ _ _ _ gn hd hp hq hr hprim

theorem bloch_common_factor_spectrum_bound {M : ℝ → ℝ} {T : ℝ}
    (I : RigidityBlochInvariant M T) (b t : ℝ) (g x y z : Polynomial ℝ)
    (hp : I.P t=g*x) (hq : I.Q t=g*y) (hr : I.R t=g*z) :
    g^2 ∣ I.P b^2+I.Q b^2+I.R b^2 := by
  exact ⟨x^2+y^2+z^2,(bloch_spectrum_polynomial_conserved I b t).trans
    (primitive_slice_spectrum_factor _ _ _ _ _ _ _ hp hq hr)⟩

theorem bloch_common_factor_degree_bound {M : ℝ → ℝ} {T : ℝ}
    (I : RigidityBlochInvariant M T) (b t : ℝ) (g x y z : Polynomial ℝ)
    (hp : I.P t=g*x) (hq : I.Q t=g*y) (hr : I.R t=g*z) :
    2*g.natDegree ≤ (I.P b^2+I.Q b^2+I.R b^2).natDegree := by
  have gn : g ≠ 0 := by
    intro hz
    exact bloch_spectrum_nonzero I t (by simp [hp,hq,hr,hz])
  have hn : x^2+y^2+z^2 ≠ 0 := by
    intro hz
    exact bloch_spectrum_nonzero I t (by rw [primitive_slice_spectrum_factor _ _ _ _ _ _ _ hp hq hr,hz,mul_zero])
  rw [bloch_spectrum_polynomial_conserved I b t,
    primitive_slice_spectrum_degree _ _ _ _ _ _ _ gn hn hp hq hr]
  omega

theorem bloch_square_exclusion_no_common_degree {M : ℝ → ℝ} {T : ℝ}
    (I : RigidityBlochInvariant M T) (b t : ℝ)
    (h : NoNonconstantSquareFactor (I.P b^2+I.Q b^2+I.R b^2))
    (g x y z : Polynomial ℝ) (hp : I.P t=g*x) (hq : I.Q t=g*y) (hr : I.R t=g*z) :
    g.natDegree=0 := by
  exact primitive_slice_no_nonconstant_common_factor _ _ _ _ _ _ _
    (bloch_square_exclusion_global_primitive I b h t) hp hq hr

/-! R72: inverse rigidity from the full frame, and translation ambiguity. -/

theorem bloch_frame_mass_products {M N : ℝ → ℝ} {T U : ℝ}
    (I : RigidityBlochInvariant M T) (J : RigidityBlochInvariant N U)
    (hp : I.P=J.P) (hq : I.Q=J.Q) (hr : I.R=J.R) (t k : ℝ) :
    (M t-N t)*(I.Q t).eval k=0 ∧ (M t-N t)*(I.R t).eval k=0 := by
  obtain ⟨_,a,b⟩ := I.exact_bloch k t
  obtain ⟨_,c,d⟩ := J.exact_bloch k t
  rw [← hp,← hq,← hr] at c
  rw [← hq,← hr] at d
  have e := a.unique c
  have f := b.unique d
  constructor <;> nlinarith

theorem bloch_frame_mass_unique_at {M N : ℝ → ℝ} {T U : ℝ}
    (I : RigidityBlochInvariant M T) (J : RigidityBlochInvariant N U)
    (hp : I.P=J.P) (hq : I.Q=J.Q) (hr : I.R=J.R) (t k : ℝ)
    (hn : (I.Q t).eval k ≠ 0 ∨ (I.R t).eval k ≠ 0) : M t=N t := by
  obtain ⟨a,b⟩ := bloch_frame_mass_products I J hp hq hr t k
  apply sub_eq_zero.mp
  rcases hn with h|h
  · exact (mul_eq_zero.mp a).resolve_right h
  · exact (mul_eq_zero.mp b).resolve_right h

theorem bloch_nonzero_frequency_not_axis_interval {M : ℝ → ℝ} {T : ℝ}
    (I : RigidityBlochInvariant M T) (k t : ℝ) (hk : k ≠ 0)
    (hq : ∀ᶠ u in nhds t, (I.Q u).eval k=0)
    (hr : (I.R t).eval k=0) : False := by
  obtain ⟨_,d,_⟩ := I.exact_bloch k t
  have dz : HasDerivAt (fun u => (I.Q u).eval k) 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hq
  have e := d.unique dz
  rw [hr, mul_zero, sub_zero] at e
  have ep : (I.P t).eval k=0 := by
    rcases mul_eq_zero.mp e with h|h
    · exact False.elim ((mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hk) h)
    · exact h
  have eq := hq.self_of_nhds
  have pos := I.positive_norm t k
  rw [ep,eq,hr] at pos
  norm_num at pos

theorem bloch_full_frame_continuous_mass_unique {M N : ℝ → ℝ} {T U : ℝ}
    (I : RigidityBlochInvariant M T) (J : RigidityBlochInvariant N U)
    (hp : I.P=J.P) (hq : I.Q=J.Q) (hr : I.R=J.R)
    (hm : Continuous M) (hn : Continuous N) : M=N := by
  funext t
  by_contra h
  have hd : M t-N t ≠ 0 := sub_ne_zero.mpr h
  have he : ∀ᶠ u in nhds t, M u-N u ≠ 0 :=
    (hm.sub hn).continuousAt.eventually_ne hd
  have eq : ∀ᶠ u in nhds t, (I.Q u).eval 1=0 := by
    filter_upwards [he] with u hu
    exact (mul_eq_zero.mp (bloch_frame_mass_products I J hp hq hr u 1).1).resolve_left hu
  have er := (mul_eq_zero.mp (bloch_frame_mass_products I J hp hq hr t 1).2).resolve_left hd
  exact bloch_nonzero_frequency_not_axis_interval I 1 t (by norm_num) eq er

noncomputable def blochTranslate {M : ℝ → ℝ} {T : ℝ}
    (I : RigidityBlochInvariant M T) (s : ℝ) : RigidityBlochInvariant (fun t => M (t+s)) T where
  P t := I.P (t+s)
  Q t := I.Q (t+s)
  R t := I.R (t+s)
  positive_norm t k := I.positive_norm (t+s) k
  periodic_P t := by
    change I.P (t+T+s)=I.P (t+s)
    rw [show t+T+s=t+s+T by ring, I.periodic_P]
  periodic_Q t := by
    change I.Q (t+T+s)=I.Q (t+s)
    rw [show t+T+s=t+s+T by ring, I.periodic_Q]
  periodic_R t := by
    change I.R (t+T+s)=I.R (t+s)
    rw [show t+T+s=t+s+T by ring, I.periodic_R]
  exact_bloch k t := by
    obtain ⟨a,b,c⟩ := I.exact_bloch k (t+s)
    have h : HasDerivAt (fun u : ℝ => u+s) 1 t :=
      (hasDerivAt_id t).add_const s
    exact ⟨by simpa only [Function.comp_def, mul_one] using a.comp t h,
      by simpa only [Function.comp_def, mul_one] using b.comp t h,
      by simpa only [Function.comp_def, mul_one] using c.comp t h⟩

theorem bloch_translate_spectrum {M : ℝ → ℝ} {T : ℝ}
    (I : RigidityBlochInvariant M T) (s t b : ℝ) :
    (blochTranslate I s).P t^2+(blochTranslate I s).Q t^2+(blochTranslate I s).R t^2 =
    I.P b^2+I.Q b^2+I.R b^2 := by
  exact bloch_polynomial_conserved I (t+s) b

theorem bloch_translate_primitive {M : ℝ → ℝ} {T : ℝ}
    (I : RigidityBlochInvariant M T) (s : ℝ)
    (h : ∀ t, PrimitiveBlochTriple (I.P t) (I.Q t) (I.R t)) :
    ∀ t, PrimitiveBlochTriple ((blochTranslate I s).P t) ((blochTranslate I s).Q t)
      ((blochTranslate I s).R t) := by
  intro t
  exact h (t+s)

theorem bloch_translate_distinct_mass {M : ℝ → ℝ} (s t : ℝ)
    (h : M (t+s) ≠ M t) : (fun u => M (u+s)) ≠ M := by
  intro e
  exact h (congrFun e t)

theorem bloch_translate_square_exclusion {M : ℝ → ℝ} {T : ℝ}
    (I : RigidityBlochInvariant M T) (s b : ℝ)
    (h : NoNonconstantSquareFactor (I.P b^2+I.Q b^2+I.R b^2)) :
    ∀ t, PrimitiveBlochTriple ((blochTranslate I s).P t) ((blochTranslate I s).Q t)
      ((blochTranslate I s).R t) := by
  exact bloch_translate_primitive I s (bloch_square_exclusion_global_primitive I b h)


/-! R74: exact mass-sign symmetry and inverse rigidity modulo a prescribed
translation and sign. Global division remains conditional on divisibility. -/
noncomputable def blochMassNeg {M : ℝ → ℝ} {T : ℝ}
    (I : RigidityBlochInvariant M T) : RigidityBlochInvariant (fun t => -M t) T where
  P t := -I.P t
  Q t := -I.Q t
  R t := I.R t
  positive_norm t k := by
    simpa only [Polynomial.eval_neg, neg_sq] using I.positive_norm t k
  periodic_P t := congrArg Neg.neg (I.periodic_P t)
  periodic_Q t := congrArg Neg.neg (I.periodic_Q t)
  periodic_R t := I.periodic_R t
  exact_bloch k t := by
    obtain ⟨a,b,c⟩ := I.exact_bloch k t
    simp only [Polynomial.eval_neg]
    constructor
    · convert a.neg using 1; ring
    constructor
    · convert b.neg using 1; ring
    · convert c using 1; ring

theorem bloch_mass_neg_spectrum {M : ℝ → ℝ} {T : ℝ}
    (I : RigidityBlochInvariant M T) (t : ℝ) :
    (blochMassNeg I).P t^2+(blochMassNeg I).Q t^2+(blochMassNeg I).R t^2 =
    I.P t^2+I.Q t^2+I.R t^2 := by
  change (-I.P t)^2+(-I.Q t)^2+I.R t^2 = _
  ring

theorem primitive_mass_neg (p q r : Polynomial ℝ)
    (h : PrimitiveBlochTriple p q r) : PrimitiveBlochTriple (-p) (-q) r := by
  obtain ⟨a,b,c,h⟩ := h
  refine ⟨-a,-b,c,?_⟩
  calc
    _ = a*p+b*q+c*r := by ring
    _ = 1 := h

theorem bloch_mass_neg_primitive {M : ℝ → ℝ} {T : ℝ}
    (I : RigidityBlochInvariant M T) (t : ℝ)
    (h : PrimitiveBlochTriple (I.P t) (I.Q t) (I.R t)) :
    PrimitiveBlochTriple ((blochMassNeg I).P t) ((blochMassNeg I).Q t)
      ((blochMassNeg I).R t) := primitive_mass_neg _ _ _ h

theorem bloch_signed_translate_spectrum {M : ℝ → ℝ} {T : ℝ}
    (I : RigidityBlochInvariant M T) (s t b : ℝ) :
    (blochMassNeg (blochTranslate I s)).P t^2+
    (blochMassNeg (blochTranslate I s)).Q t^2+
    (blochMassNeg (blochTranslate I s)).R t^2 = I.P b^2+I.Q b^2+I.R b^2 := by
  rw [bloch_mass_neg_spectrum, bloch_translate_spectrum I s t b]

theorem bloch_translate_frame_inverse {M N : ℝ → ℝ} {T U : ℝ}
    (I : RigidityBlochInvariant M T) (J : RigidityBlochInvariant N U) (s : ℝ)
    (hp : (blochTranslate I s).P=J.P) (hq : (blochTranslate I s).Q=J.Q)
    (hr : (blochTranslate I s).R=J.R) (hm : Continuous M) (hn : Continuous N) :
    (fun t => M (t+s))=N := by
  exact bloch_full_frame_continuous_mass_unique (blochTranslate I s) J hp hq hr
    (hm.comp (continuous_id.add continuous_const)) hn

theorem bloch_signed_translate_frame_inverse {M N : ℝ → ℝ} {T U : ℝ}
    (I : RigidityBlochInvariant M T) (J : RigidityBlochInvariant N U) (s : ℝ)
    (hp : (blochMassNeg (blochTranslate I s)).P=J.P)
    (hq : (blochMassNeg (blochTranslate I s)).Q=J.Q)
    (hr : (blochMassNeg (blochTranslate I s)).R=J.R)
    (hm : Continuous M) (hn : Continuous N) : (fun t => -M (t+s))=N := by
  exact bloch_full_frame_continuous_mass_unique (blochMassNeg (blochTranslate I s)) J
    hp hq hr (hm.comp (continuous_id.add continuous_const)).neg hn

theorem bloch_global_division_components {M : ℝ → ℝ} {T : ℝ}
    (I : RigidityBlochInvariant M T) (g : Polynomial ℝ) (hg : ∀ k : ℝ, g.eval k ≠ 0)
    (hd : ∀ t, g ∣ I.P t ∧ g ∣ I.Q t ∧ g ∣ I.R t) (t : ℝ) :
    I.P t=g*(blochUngauge I g hg hd).P t ∧
    I.Q t=g*(blochUngauge I g hg hd).Q t ∧
    I.R t=g*(blochUngauge I g hg hd).R t := by
  exact ⟨Classical.choose_spec (hd t).1, Classical.choose_spec (hd t).2.1,
    Classical.choose_spec (hd t).2.2⟩

theorem bloch_global_division_spectrum {M : ℝ → ℝ} {T : ℝ}
    (I : RigidityBlochInvariant M T) (g : Polynomial ℝ) (hg : ∀ k : ℝ, g.eval k ≠ 0)
    (hd : ∀ t, g ∣ I.P t ∧ g ∣ I.Q t ∧ g ∣ I.R t) (t : ℝ) :
    I.P t^2+I.Q t^2+I.R t^2=g^2*((blochUngauge I g hg hd).P t^2+
      (blochUngauge I g hg hd).Q t^2+(blochUngauge I g hg hd).R t^2) := by
  obtain ⟨hp,hq,hr⟩ := bloch_global_division_components I g hg hd t
  exact primitive_slice_spectrum_factor _ _ _ _ _ _ _ hp hq hr

theorem bloch_global_division_primitive_at_base {M : ℝ → ℝ} {T : ℝ}
    (I : RigidityBlochInvariant M T) (g : Polynomial ℝ) (hg : ∀ k : ℝ, g.eval k ≠ 0)
    (hd : ∀ t, g ∣ I.P t ∧ g ∣ I.Q t ∧ g ∣ I.R t) (b : ℝ)
    (x y z : Polynomial ℝ) (hp : I.P b=g*x) (hq : I.Q b=g*y) (hr : I.R b=g*z)
    (h : PrimitiveBlochTriple x y z) :
    PrimitiveBlochTriple ((blochUngauge I g hg hd).P b) ((blochUngauge I g hg hd).Q b)
      ((blochUngauge I g hg hd).R b) := by
  have gn : g ≠ 0 := by intro hz; exact hg 0 (by simp [hz])
  obtain ⟨a,c,d⟩ := bloch_global_division_components I g hg hd b
  have e1 := mul_left_cancel₀ gn (a.symm.trans hp)
  have e2 := mul_left_cancel₀ gn (c.symm.trans hq)
  have e3 := mul_left_cancel₀ gn (d.symm.trans hr)
  rw [e1,e2,e3]
  exact h

/-! R75: conserved polynomial pairings and determinant certificates for
 global divisibility and primitive normalization. Auxiliary frames are explicit
 hypotheses; their existence is not asserted. -/
noncomputable def polyPair (p q r x y z : Polynomial ℝ) : Polynomial ℝ := p*x+q*y+r*z

noncomputable def polyTriple (p q r x y z a b c : Polynomial ℝ) : Polynomial ℝ :=
  p*(y*c-z*b)-q*(x*c-z*a)+r*(x*b-y*a)

theorem polyPair_factor (g p q r x y z : Polynomial ℝ) :
    polyPair (g*p) (g*q) (g*r) x y z = g*polyPair p q r x y z := by
  unfold polyPair
  ring

theorem polyTriple_factor (g p q r x y z a b c : Polynomial ℝ) :
    polyTriple (g*p) (g*q) (g*r) x y z a b c = g*polyTriple p q r x y z a b c := by
  unfold polyTriple
  ring

theorem polyTriple_conserved {M : ℝ → ℝ} {T U V : ℝ}
    (I : RigidityBlochInvariant M T) (J : RigidityBlochInvariant M U)
    (K : RigidityBlochInvariant M V) (b t : ℝ) :
    polyTriple (I.P t) (I.Q t) (I.R t) (J.P t) (J.Q t) (J.R t) (K.P t) (K.Q t) (K.R t) =
    polyTriple (I.P b) (I.Q b) (I.R b) (J.P b) (J.Q b) (J.R b) (K.P b) (K.Q b) (K.R b) := by
  apply Polynomial.funext
  intro k
  simpa only [polyTriple, blochDet, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul] using
    bloch_triple_global I J K k b t

theorem polyPair_conserved {M : ℝ → ℝ} {T U : ℝ}
    (I : RigidityBlochInvariant M T) (J : RigidityBlochInvariant M U) (b t : ℝ) :
    polyPair (I.P t) (I.Q t) (I.R t) (J.P t) (J.Q t) (J.R t) =
    polyPair (I.P b) (I.Q b) (I.R b) (J.P b) (J.Q b) (J.R b) := by
  exact bloch_joint_polynomial I J t b

theorem polyPair_divisor_transport {M : ℝ → ℝ} {T U : ℝ}
    (I : RigidityBlochInvariant M T) (J : RigidityBlochInvariant M U) (g : Polynomial ℝ) (b t : ℝ)
    (hp : g ∣ I.P b) (hq : g ∣ I.Q b) (hr : g ∣ I.R b) :
    g ∣ polyPair (I.P t) (I.Q t) (I.R t) (J.P t) (J.Q t) (J.R t) := by
  obtain ⟨p,hp⟩ := hp
  obtain ⟨q,hq⟩ := hq
  obtain ⟨r,hr⟩ := hr
  rw [polyPair_conserved I J b t,hp,hq,hr,polyPair_factor]
  exact dvd_mul_right _ _

theorem polyTriple_divisor_transport {M : ℝ → ℝ} {T U V : ℝ}
    (I : RigidityBlochInvariant M T) (J : RigidityBlochInvariant M U) (K : RigidityBlochInvariant M V)
    (g : Polynomial ℝ) (b t : ℝ) (hp : g ∣ I.P b) (hq : g ∣ I.Q b) (hr : g ∣ I.R b) :
    g ∣ polyTriple (I.P t) (I.Q t) (I.R t) (J.P t) (J.Q t) (J.R t) (K.P t) (K.Q t) (K.R t) := by
  obtain ⟨p,hp⟩ := hp
  obtain ⟨q,hq⟩ := hq
  obtain ⟨r,hr⟩ := hr
  rw [polyTriple_conserved I J K b t,hp,hq,hr,polyTriple_factor]
  exact dvd_mul_right _ _

theorem polyPair_unit_primitive (p q r x y z : Polynomial ℝ)
    (h : polyPair p q r x y z=1) : PrimitiveBlochTriple p q r := by
  refine ⟨x,y,z,?_⟩
  unfold polyPair at h
  linear_combination h

theorem polyTriple_unit_primitive (p q r x y z a b c : Polynomial ℝ)
    (h : polyTriple p q r x y z a b c=1) : PrimitiveBlochTriple p q r := by
  refine ⟨y*c-z*b,z*a-x*c,x*b-y*a,?_⟩
  unfold polyTriple at h
  linear_combination h

theorem bloch_pair_certificate_global {M : ℝ → ℝ} {T U : ℝ}
    (I : RigidityBlochInvariant M T) (J : RigidityBlochInvariant M U) (b : ℝ)
    (h : polyPair (I.P b) (I.Q b) (I.R b) (J.P b) (J.Q b) (J.R b)=1) :
    ∀ t, PrimitiveBlochTriple (I.P t) (I.Q t) (I.R t) := by
  intro t
  apply polyPair_unit_primitive _ _ _ (J.P t) (J.Q t) (J.R t)
  exact (polyPair_conserved I J b t).trans h

theorem bloch_triple_certificate_global {M : ℝ → ℝ} {T U V : ℝ}
    (I : RigidityBlochInvariant M T) (J : RigidityBlochInvariant M U) (K : RigidityBlochInvariant M V) (b : ℝ)
    (h : polyTriple (I.P b) (I.Q b) (I.R b) (J.P b) (J.Q b) (J.R b) (K.P b) (K.Q b) (K.R b)=1) :
    ∀ t, PrimitiveBlochTriple (I.P t) (I.Q t) (I.R t) := by
  intro t
  apply polyTriple_unit_primitive _ _ _ (J.P t) (J.Q t) (J.R t) (K.P t) (K.Q t) (K.R t)
  exact (polyTriple_conserved I J K b t).trans h

theorem polyPair_adjugate (p q r a b c d e f g h i : Polynomial ℝ) :
    polyTriple a b c d e f g h i*p =
      (e*i-f*h)*polyPair p q r a b c+(c*h-b*i)*polyPair p q r d e f+(b*f-c*e)*polyPair p q r g h i ∧
    polyTriple a b c d e f g h i*q =
      (f*g-d*i)*polyPair p q r a b c+(a*i-c*g)*polyPair p q r d e f+(c*d-a*f)*polyPair p q r g h i ∧
    polyTriple a b c d e f g h i*r =
      (d*h-e*g)*polyPair p q r a b c+(b*g-a*h)*polyPair p q r d e f+(a*e-b*d)*polyPair p q r g h i := by
  unfold polyTriple polyPair
  exact ⟨by ring,by ring,by ring⟩

theorem polyPair_unit_frame_divisibility (s p q r a b c d e f g h i : Polynomial ℝ)
    (hd : polyTriple a b c d e f g h i=1)
    (h1 : s ∣ polyPair p q r a b c) (h2 : s ∣ polyPair p q r d e f)
    (h3 : s ∣ polyPair p q r g h i) : s ∣ p ∧ s ∣ q ∧ s ∣ r := by
  obtain ⟨x,hx⟩ := h1
  obtain ⟨y,hy⟩ := h2
  obtain ⟨z,hz⟩ := h3
  obtain ⟨hp,hq,hr⟩ := polyPair_adjugate p q r a b c d e f g h i
  rw [hd,one_mul,hx,hy,hz] at hp hq hr
  refine ⟨⟨(e*i-f*h)*x+(c*h-b*i)*y+(b*f-c*e)*z,?_⟩,
    ⟨(f*g-d*i)*x+(a*i-c*g)*y+(c*d-a*f)*z,?_⟩,
    ⟨(d*h-e*g)*x+(b*g-a*h)*y+(a*e-b*d)*z,?_⟩⟩
  · linear_combination hp
  · linear_combination hq
  · linear_combination hr

theorem bloch_unit_frame_global_divisibility {M : ℝ → ℝ} {T U V W : ℝ}
    (I : RigidityBlochInvariant M T) (J : RigidityBlochInvariant M U)
    (K : RigidityBlochInvariant M V) (L : RigidityBlochInvariant M W) (s : Polynomial ℝ) (b : ℝ)
    (hd : polyTriple (J.P b) (J.Q b) (J.R b) (K.P b) (K.Q b) (K.R b) (L.P b) (L.Q b) (L.R b)=1)
    (hp : s ∣ I.P b) (hq : s ∣ I.Q b) (hr : s ∣ I.R b) :
    ∀ t, s ∣ I.P t ∧ s ∣ I.Q t ∧ s ∣ I.R t := by
  intro t
  exact polyPair_unit_frame_divisibility s _ _ _ _ _ _ _ _ _ _ _ _
    ((polyTriple_conserved J K L b t).trans hd)
    (polyPair_divisor_transport I J s b t hp hq hr)
    (polyPair_divisor_transport I K s b t hp hq hr)
    (polyPair_divisor_transport I L s b t hp hq hr)

theorem bloch_unit_frame_primitive_reduction {M : ℝ → ℝ} {T U V W : ℝ}
    (I : RigidityBlochInvariant M T) (J : RigidityBlochInvariant M U)
    (K : RigidityBlochInvariant M V) (L : RigidityBlochInvariant M W) (b : ℝ)
    (hd : polyTriple (J.P b) (J.Q b) (J.R b) (K.P b) (K.Q b) (K.R b) (L.P b) (L.Q b) (L.R b)=1) :
    ∃ s : Polynomial ℝ, ∃ N : RigidityBlochInvariant M T,
      (∀ k : ℝ, s.eval k ≠ 0) ∧ PrimitiveBlochTriple (N.P b) (N.Q b) (N.R b) ∧
      (∀ t, I.P t=s*N.P t ∧ I.Q t=s*N.Q t ∧ I.R t=s*N.R t) := by
  obtain ⟨s,x,y,z,hs,hp,hq,hr,hprim⟩ := bloch_primitive_slice_exists I b
  have hdiv := bloch_unit_frame_global_divisibility I J K L s b hd ⟨x,hp⟩ ⟨y,hq⟩ ⟨z,hr⟩
  exact ⟨s,blochUngauge I s hs hdiv,hs,
    bloch_global_division_primitive_at_base I s hs hdiv b x y z hp hq hr hprim,
    bloch_global_division_components I s hs hdiv⟩

/-! R76: replace unimodularity by a Bezout condition on the transported
 determinant and the divisor. This is a conditional transport theorem. -/
theorem divisor_cancel_bezout (s d p u v : Polynomial ℝ)
    (hb : u*s+v*d=1) (h : s ∣ d*p) : s ∣ p := by
  obtain ⟨x,hx⟩ := h
  refine ⟨u*p+v*x,?_⟩
  calc
    p = (u*s+v*d)*p := by rw [hb,one_mul]
    _ = s*(u*p+v*x) := by linear_combination v*hx

theorem polyPair_frame_scaled_divisibility (s p q r a b c d e f g h i : Polynomial ℝ)
    (h1 : s ∣ polyPair p q r a b c) (h2 : s ∣ polyPair p q r d e f)
    (h3 : s ∣ polyPair p q r g h i) :
    s ∣ polyTriple a b c d e f g h i*p ∧
    s ∣ polyTriple a b c d e f g h i*q ∧
    s ∣ polyTriple a b c d e f g h i*r := by
  obtain ⟨x,hx⟩ := h1
  obtain ⟨y,hy⟩ := h2
  obtain ⟨z,hz⟩ := h3
  obtain ⟨hp,hq,hr⟩ := polyPair_adjugate p q r a b c d e f g h i
  rw [hx,hy,hz] at hp hq hr
  refine ⟨⟨(e*i-f*h)*x+(c*h-b*i)*y+(b*f-c*e)*z,?_⟩,
    ⟨(f*g-d*i)*x+(a*i-c*g)*y+(c*d-a*f)*z,?_⟩,
    ⟨(d*h-e*g)*x+(b*g-a*h)*y+(a*e-b*d)*z,?_⟩⟩
  · linear_combination hp
  · linear_combination hq
  · linear_combination hr

theorem polyPair_bezout_frame_divisibility (s p q r a b c d e f g h i u v : Polynomial ℝ)
    (hb : u*s+v*polyTriple a b c d e f g h i=1)
    (h1 : s ∣ polyPair p q r a b c) (h2 : s ∣ polyPair p q r d e f)
    (h3 : s ∣ polyPair p q r g h i) : s ∣ p ∧ s ∣ q ∧ s ∣ r := by
  obtain ⟨hp,hq,hr⟩ := polyPair_frame_scaled_divisibility s p q r a b c d e f g h i h1 h2 h3
  exact ⟨divisor_cancel_bezout _ _ _ _ _ hb hp,divisor_cancel_bezout _ _ _ _ _ hb hq,
    divisor_cancel_bezout _ _ _ _ _ hb hr⟩

theorem bloch_bezout_frame_global_divisibility {M : ℝ → ℝ} {T U V W : ℝ}
    (I : RigidityBlochInvariant M T) (J : RigidityBlochInvariant M U)
    (K : RigidityBlochInvariant M V) (L : RigidityBlochInvariant M W) (s u v : Polynomial ℝ) (b : ℝ)
    (hb : u*s+v*polyTriple (J.P b) (J.Q b) (J.R b) (K.P b) (K.Q b) (K.R b) (L.P b) (L.Q b) (L.R b)=1)
    (hp : s ∣ I.P b) (hq : s ∣ I.Q b) (hr : s ∣ I.R b) :
    ∀ t, s ∣ I.P t ∧ s ∣ I.Q t ∧ s ∣ I.R t := by
  intro t
  apply polyPair_bezout_frame_divisibility s _ _ _ (J.P t) (J.Q t) (J.R t)
    (K.P t) (K.Q t) (K.R t) (L.P t) (L.Q t) (L.R t) u v
  · rw [polyTriple_conserved J K L b t]; exact hb
  · exact polyPair_divisor_transport I J s b t hp hq hr
  · exact polyPair_divisor_transport I K s b t hp hq hr
  · exact polyPair_divisor_transport I L s b t hp hq hr

theorem bloch_bezout_frame_divisibility_iff {M : ℝ → ℝ} {T U V W : ℝ}
    (I : RigidityBlochInvariant M T) (J : RigidityBlochInvariant M U)
    (K : RigidityBlochInvariant M V) (L : RigidityBlochInvariant M W) (s u v : Polynomial ℝ) (b t : ℝ)
    (hb : u*s+v*polyTriple (J.P b) (J.Q b) (J.R b) (K.P b) (K.Q b) (K.R b) (L.P b) (L.Q b) (L.R b)=1) :
    (s ∣ I.P b ∧ s ∣ I.Q b ∧ s ∣ I.R b) ↔ (s ∣ I.P t ∧ s ∣ I.Q t ∧ s ∣ I.R t) := by
  constructor
  · rintro ⟨hp,hq,hr⟩
    exact bloch_bezout_frame_global_divisibility I J K L s u v b hb hp hq hr t
  · rintro ⟨hp,hq,hr⟩
    have ht : u*s+v*polyTriple (J.P t) (J.Q t) (J.R t) (K.P t) (K.Q t) (K.R t) (L.P t) (L.Q t) (L.R t)=1 := by
      rw [polyTriple_conserved J K L b t]; exact hb
    exact bloch_bezout_frame_global_divisibility I J K L s u v t ht hp hq hr b

theorem bezout_of_divisor (s S d u v : Polynomial ℝ) (hs : s ∣ S)
    (hb : u*S+v*d=1) : ∃ a : Polynomial ℝ, a*s+v*d=1 := by
  obtain ⟨x,hx⟩ := hs
  refine ⟨u*x,?_⟩
  rw [hx] at hb
  linear_combination hb

theorem bloch_bezout_spectrum_transport {M : ℝ → ℝ} {T U V W : ℝ}
    (I : RigidityBlochInvariant M T) (J : RigidityBlochInvariant M U)
    (K : RigidityBlochInvariant M V) (L : RigidityBlochInvariant M W) (u v : Polynomial ℝ) (b t : ℝ)
    (hb : u*(I.P b^2+I.Q b^2+I.R b^2)+v*polyTriple (J.P b) (J.Q b) (J.R b) (K.P b) (K.Q b) (K.R b) (L.P b) (L.Q b) (L.R b)=1)
    (s : Polynomial ℝ) :
    (s ∣ I.P b ∧ s ∣ I.Q b ∧ s ∣ I.R b) ↔ (s ∣ I.P t ∧ s ∣ I.Q t ∧ s ∣ I.R t) := by
  have aux : ∀ a : ℝ, (s ∣ I.P a ∧ s ∣ I.Q a ∧ s ∣ I.R a) →
      ∃ w : Polynomial ℝ, w*s+v*polyTriple (J.P b) (J.Q b) (J.R b) (K.P b) (K.Q b) (K.R b) (L.P b) (L.Q b) (L.R b)=1 := by
    intro a h
    obtain ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩ := h
    apply bezout_of_divisor s (I.P b^2+I.Q b^2+I.R b^2) _ u v _ hb
    refine ⟨s*(x^2+y^2+z^2),?_⟩
    rw [bloch_spectrum_polynomial_conserved I b a,hx,hy,hz]
    ring
  constructor
  · intro h
    obtain ⟨w,hw⟩ := aux b h
    exact (bloch_bezout_frame_divisibility_iff I J K L s w v b t hw).mp h
  · intro h
    obtain ⟨w,hw⟩ := aux t h
    exact (bloch_bezout_frame_divisibility_iff I J K L s w v b t hw).mpr h

theorem bloch_bezout_spectrum_primitive_reduction {M : ℝ → ℝ} {T U V W : ℝ}
    (I : RigidityBlochInvariant M T) (J : RigidityBlochInvariant M U)
    (K : RigidityBlochInvariant M V) (L : RigidityBlochInvariant M W) (u v : Polynomial ℝ) (b : ℝ)
    (hb : u*(I.P b^2+I.Q b^2+I.R b^2)+v*polyTriple (J.P b) (J.Q b) (J.R b) (K.P b) (K.Q b) (K.R b) (L.P b) (L.Q b) (L.R b)=1) :
    ∃ s : Polynomial ℝ, ∃ N : RigidityBlochInvariant M T,
      (∀ k : ℝ, s.eval k ≠ 0) ∧ PrimitiveBlochTriple (N.P b) (N.Q b) (N.R b) ∧
      (∀ t, I.P t=s*N.P t ∧ I.Q t=s*N.Q t ∧ I.R t=s*N.R t) := by
  obtain ⟨s,x,y,z,hs,hp,hq,hr,hprim⟩ := bloch_primitive_slice_exists I b
  have hdiv : ∀ t, s ∣ I.P t ∧ s ∣ I.Q t ∧ s ∣ I.R t := by
    intro t
    exact (bloch_bezout_spectrum_transport I J K L u v b t hb s).mp ⟨⟨x,hp⟩,⟨y,hq⟩,⟨z,hr⟩⟩
  exact ⟨s,blochUngauge I s hs hdiv,hs,
    bloch_global_division_primitive_at_base I s hs hdiv b x y z hp hq hr hprim,
    bloch_global_division_components I s hs hdiv⟩

/-! R77: energy uniqueness for the realification of complex Bloch dynamics.
The evaluation/jet transfer from real polynomial evaluations is a separate step. -/
theorem bloch_complex_energy_bound (b p q r x y z : ℝ) :
    |8*b*(p*y-x*q)| ≤ 4 * |b| * (p^2+q^2+r^2+x^2+y^2+z^2) := by
  have h : |2*(p*y-x*q)| ≤ p^2+q^2+x^2+y^2 := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (p+y),sq_nonneg (p-y),sq_nonneg (x+q),sq_nonneg (x-q)]
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 4 * |b| by positivity)
  calc
    |8*b*(p*y-x*q)| = 4 * |b| * |2*(p*y-x*q)| := by
      rw [show 8*b*(p*y-x*q)= (4*b)*(2*(p*y-x*q)) by ring, abs_mul (4*b), abs_mul (4:ℝ), abs_of_nonneg (show (0:ℝ) ≤ 4 by norm_num)]
    _ ≤ 4 * |b| * (p^2+q^2+x^2+y^2) := hh
    _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg r,sq_nonneg z]) (by positivity)

theorem bloch_energy_zero_transport (E F : ℝ → ℝ) (c b : ℝ)
    (hn : ∀ t, 0 ≤ E t) (hd : ∀ t, HasDerivAt E (F t) t)
    (hb : ∀ t, |F t| ≤ c*E t) (hz : E b=0) : ∀ t, E t=0 := by
  have hminus (t : ℝ) : HasDerivAt (fun u => Real.exp (-c*u)*E u)
      (Real.exp (-c*t)*(F t-c*E t)) t := by
    have hlin : HasDerivAt (fun u : ℝ => -c*u) (-c) t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (-c)
    convert hlin.exp.mul (hd t) using 1; ring
  have hplus (t : ℝ) : HasDerivAt (fun u => Real.exp (c*u)*E u)
      (Real.exp (c*t)*(F t+c*E t)) t := by
    have hlin : HasDerivAt (fun u : ℝ => c*u) c t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul c
    convert hlin.exp.mul (hd t) using 1; ring
  have hm : Antitone (fun u => Real.exp (-c*u)*E u) := by
    apply antitone_of_deriv_nonpos
    · exact fun t => (hminus t).differentiableAt
    · intro t
      rw [(hminus t).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [(abs_le.mp (hb t)).2])
  have hp : Monotone (fun u => Real.exp (c*u)*E u) := by
    apply monotone_of_deriv_nonneg
    · exact fun t => (hplus t).differentiableAt
    · intro t
      rw [(hplus t).deriv]
      exact mul_nonneg (Real.exp_pos _).le (by linarith [(abs_le.mp (hb t)).1])
  intro t
  rcases le_total b t with h | h
  · have hh := hm h
    simp only [hz,mul_zero] at hh
    apply le_antisymm _ (hn t)
    by_contra! hpos
    exact (not_lt_of_ge hh) (mul_pos (Real.exp_pos _) hpos)
  · have hh := hp h
    simp only [hz,mul_zero] at hh
    apply le_antisymm _ (hn t)
    by_contra! hpos
    exact (not_lt_of_ge hh) (mul_pos (Real.exp_pos _) hpos)

theorem bloch_realified_energy_derivative (M p q r x y z : ℝ → ℝ) (a b t : ℝ)
    (hp : HasDerivAt p (-2*a*q t+2*b*y t) t)
    (hq : HasDerivAt q (2*a*p t-2*b*x t-2*M t*r t) t)
    (hr : HasDerivAt r (2*M t*q t) t)
    (hx : HasDerivAt x (-2*a*y t-2*b*q t) t)
    (hy : HasDerivAt y (2*a*x t+2*b*p t-2*M t*z t) t)
    (hz : HasDerivAt z (2*M t*y t) t) :
    HasDerivAt (fun u => p u^2+q u^2+r u^2+x u^2+y u^2+z u^2)
      (8*b*(p t*y t-x t*q t)) t := by
  convert (((((hp.pow 2).add (hq.pow 2)).add (hr.pow 2)).add (hx.pow 2)).add (hy.pow 2)).add (hz.pow 2) using 1
  ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem bloch_realified_zero_unique (M p q r x y z : ℝ → ℝ) (a b s : ℝ)
    (hp : ∀ t, HasDerivAt p (-2*a*q t+2*b*y t) t)
    (hq : ∀ t, HasDerivAt q (2*a*p t-2*b*x t-2*M t*r t) t)
    (hr : ∀ t, HasDerivAt r (2*M t*q t) t)
    (hx : ∀ t, HasDerivAt x (-2*a*y t-2*b*q t) t)
    (hy : ∀ t, HasDerivAt y (2*a*x t+2*b*p t-2*M t*z t) t)
    (hz : ∀ t, HasDerivAt z (2*M t*y t) t)
    (h0 : p s=0 ∧ q s=0 ∧ r s=0 ∧ x s=0 ∧ y s=0 ∧ z s=0) :
    ∀ t, p t=0 ∧ q t=0 ∧ r t=0 ∧ x t=0 ∧ y t=0 ∧ z t=0 := by
  have hinit : p s^2+q s^2+r s^2+x s^2+y s^2+z s^2=0 := by
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h0
    simp [h1,h2,h3,h4,h5,h6]
  have h : ∀ t, p t^2+q t^2+r t^2+x t^2+y t^2+z t^2=0 :=
    bloch_energy_zero_transport
      (fun u => p u^2+q u^2+r u^2+x u^2+y u^2+z u^2)
      (fun u => 8*b*(p u*y u-x u*q u)) (4 * |b|) s
      (fun t => by positivity)
      (fun t => bloch_realified_energy_derivative M p q r x y z a b t (hp t) (hq t) (hr t) (hx t) (hy t) (hz t))
      (fun t => bloch_complex_energy_bound b (p t) (q t) (r t) (x t) (y t) (z t)) hinit
  intro t
  have he := h t
  have zero_of_square (u : ℝ) (hu : u^2 = 0) : u = 0 := by
    rw [pow_two] at hu
    rcases mul_eq_zero.mp hu with hzero | hzero
    · exact hzero
    · exact hzero
  have hp2 : p t^2 = 0 := le_antisymm
    (by linarith only [he, sq_nonneg (q t), sq_nonneg (r t), sq_nonneg (x t), sq_nonneg (y t), sq_nonneg (z t)]) (sq_nonneg (p t))
  have hq2 : q t^2 = 0 := le_antisymm
    (by linarith only [he, sq_nonneg (p t), sq_nonneg (r t), sq_nonneg (x t), sq_nonneg (y t), sq_nonneg (z t)]) (sq_nonneg (q t))
  have hr2 : r t^2 = 0 := le_antisymm
    (by linarith only [he, sq_nonneg (p t), sq_nonneg (q t), sq_nonneg (x t), sq_nonneg (y t), sq_nonneg (z t)]) (sq_nonneg (r t))
  have hx2 : x t^2 = 0 := le_antisymm
    (by linarith only [he, sq_nonneg (p t), sq_nonneg (q t), sq_nonneg (r t), sq_nonneg (y t), sq_nonneg (z t)]) (sq_nonneg (x t))
  have hy2 : y t^2 = 0 := le_antisymm
    (by linarith only [he, sq_nonneg (p t), sq_nonneg (q t), sq_nonneg (r t), sq_nonneg (x t), sq_nonneg (z t)]) (sq_nonneg (y t))
  have hz2 : z t^2 = 0 := le_antisymm
    (by linarith only [he, sq_nonneg (p t), sq_nonneg (q t), sq_nonneg (r t), sq_nonneg (x t), sq_nonneg (y t)]) (sq_nonneg (z t))
  exact ⟨zero_of_square _ hp2, zero_of_square _ hq2, zero_of_square _ hr2,
    zero_of_square _ hx2, zero_of_square _ hy2, zero_of_square _ hz2⟩

/-! R78: jet induction and consequences of exact common-divisor transport.
The jet realization from polynomial evaluations remains a separate obligation. -/
def BlochJetSystem (M : ℝ → ℝ) (a b : ℝ)
    (p q r x y z : ℕ → ℝ → ℝ) : Prop :=
  ∀ n t, HasDerivAt (p n) (-2*a*q n t+2*b*y n t-2*(if n=0 then 0 else q (n-1) t)) t ∧
    HasDerivAt (q n) (2*a*p n t-2*b*x n t-2*M t*r n t+2*(if n=0 then 0 else p (n-1) t)) t ∧
    HasDerivAt (r n) (2*M t*q n t) t ∧
    HasDerivAt (x n) (-2*a*y n t-2*b*q n t-2*(if n=0 then 0 else y (n-1) t)) t ∧
    HasDerivAt (y n) (2*a*x n t+2*b*p n t-2*M t*z n t+2*(if n=0 then 0 else x (n-1) t)) t ∧
    HasDerivAt (z n) (2*M t*y n t) t

def BlochJetZero (p q r x y z : ℕ → ℝ → ℝ) (n : ℕ) (t : ℝ) : Prop :=
  p n t=0 ∧ q n t=0 ∧ r n t=0 ∧ x n t=0 ∧ y n t=0 ∧ z n t=0

theorem bloch_jet_zero_base (M : ℝ → ℝ) (a b s : ℝ)
    (p q r x y z : ℕ → ℝ → ℝ) (h : BlochJetSystem M a b p q r x y z)
    (h0 : BlochJetZero p q r x y z 0 s) : ∀ t, BlochJetZero p q r x y z 0 t := by
  apply bloch_realified_zero_unique M (p 0) (q 0) (r 0) (x 0) (y 0) (z 0) a b s
  · intro t; simpa using (h 0 t).1
  · intro t; simpa using (h 0 t).2.1
  · exact fun t => (h 0 t).2.2.1
  · intro t; simpa using (h 0 t).2.2.2.1
  · intro t; simpa using (h 0 t).2.2.2.2.1
  · exact fun t => (h 0 t).2.2.2.2.2
  · exact h0

theorem bloch_jet_zero_step (M : ℝ → ℝ) (a b s : ℝ)
    (p q r x y z : ℕ → ℝ → ℝ) (h : BlochJetSystem M a b p q r x y z) (n : ℕ)
    (hl : ∀ t, BlochJetZero p q r x y z n t)
    (h0 : BlochJetZero p q r x y z (n+1) s) : ∀ t, BlochJetZero p q r x y z (n+1) t := by
  apply bloch_realified_zero_unique M (p (n+1)) (q (n+1)) (r (n+1)) (x (n+1)) (y (n+1)) (z (n+1)) a b s
  · intro t; have e := (hl t).2.1; simpa [e] using (h (n+1) t).1
  · intro t; have e := (hl t).1; simpa [e] using (h (n+1) t).2.1
  · exact fun t => (h (n+1) t).2.2.1
  · intro t; have e := (hl t).2.2.2.2.1; simpa [e] using (h (n+1) t).2.2.2.1
  · intro t; have e := (hl t).2.2.2.1; simpa [e] using (h (n+1) t).2.2.2.2.1
  · exact fun t => (h (n+1) t).2.2.2.2.2
  · exact h0

theorem bloch_jet_zero_prefix (M : ℝ → ℝ) (a b s : ℝ)
    (p q r x y z : ℕ → ℝ → ℝ) (h : BlochJetSystem M a b p q r x y z)
    (N : ℕ) (h0 : ∀ n ≤ N, BlochJetZero p q r x y z n s) :
    ∀ n ≤ N, ∀ t, BlochJetZero p q r x y z n t := by
  intro n
  induction n with
  | zero => intro hn; exact bloch_jet_zero_base M a b s p q r x y z h (h0 0 hn)
  | succ n ih =>
    intro hn
    exact bloch_jet_zero_step M a b s p q r x y z h n (ih (by omega)) (h0 (n+1) hn)

theorem bloch_jet_zero_prefix_iff (M : ℝ → ℝ) (a b s t : ℝ)
    (p q r x y z : ℕ → ℝ → ℝ) (h : BlochJetSystem M a b p q r x y z) (N : ℕ) :
    (∀ n ≤ N, BlochJetZero p q r x y z n s) ↔ (∀ n ≤ N, BlochJetZero p q r x y z n t) := by
  constructor
  · intro hs n hn; exact bloch_jet_zero_prefix M a b s p q r x y z h N hs n hn t
  · intro ht n hn; exact bloch_jet_zero_prefix M a b t p q r x y z h N ht n hn s

def BlochDivisorTransport {M : ℝ → ℝ} {T : ℝ} (I : RigidityBlochInvariant M T) : Prop :=
  ∀ (g : Polynomial ℝ) (s t : ℝ),
    (g ∣ I.P s ∧ g ∣ I.Q s ∧ g ∣ I.R s) → (g ∣ I.P t ∧ g ∣ I.Q t ∧ g ∣ I.R t)

theorem bloch_divisor_transport_iff {M : ℝ → ℝ} {T : ℝ} (I : RigidityBlochInvariant M T)
    (h : BlochDivisorTransport I) (g : Polynomial ℝ) (s t : ℝ) :
    (g ∣ I.P s ∧ g ∣ I.Q s ∧ g ∣ I.R s) ↔ (g ∣ I.P t ∧ g ∣ I.Q t ∧ g ∣ I.R t) :=
  ⟨h g s t,h g t s⟩

theorem bloch_divisor_transport_primitive {M : ℝ → ℝ} {T : ℝ} (I : RigidityBlochInvariant M T)
    (h : BlochDivisorTransport I) (s : ℝ) (hs : PrimitiveBlochTriple (I.P s) (I.Q s) (I.R s)) :
    ∀ t, PrimitiveBlochTriple (I.P t) (I.Q t) (I.R t) := by
  intro t
  obtain ⟨g,x,y,z,hg,hp,hq,hr,hprim⟩ := bloch_primitive_slice_exists I t
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩,⟨w,hw⟩⟩ := h g t s ⟨⟨x,hp⟩,⟨y,hq⟩,⟨z,hr⟩⟩
  have hd := primitive_slice_no_nonconstant_common_factor _ _ _ _ _ _ _ hs hu hv hw
  have gn : g ≠ 0 := by intro e; exact hg 0 (by simp [e])
  exact primitive_constant_factor_transfer _ _ _ _ _ _ _ gn hd hp hq hr hprim

theorem bloch_divisor_transport_primitive_iff {M : ℝ → ℝ} {T : ℝ} (I : RigidityBlochInvariant M T)
    (h : BlochDivisorTransport I) (s t : ℝ) :
    PrimitiveBlochTriple (I.P s) (I.Q s) (I.R s) ↔ PrimitiveBlochTriple (I.P t) (I.Q t) (I.R t) :=
  ⟨fun hs => bloch_divisor_transport_primitive I h s hs t,fun ht => bloch_divisor_transport_primitive I h t ht s⟩

theorem bloch_divisor_transport_reduction {M : ℝ → ℝ} {T : ℝ} (I : RigidityBlochInvariant M T)
    (h : BlochDivisorTransport I) (s : ℝ) :
    ∃ (g : Polynomial ℝ) (J : RigidityBlochInvariant M T), (∀ k : ℝ, g.eval k ≠ 0) ∧
      PrimitiveBlochTriple (J.P s) (J.Q s) (J.R s) ∧
      ∀ t, I.P t=g*J.P t ∧ I.Q t=g*J.Q t ∧ I.R t=g*J.R t := by
  obtain ⟨g,x,y,z,hg,hp,hq,hr,hprim⟩ := bloch_primitive_slice_exists I s
  have hd : ∀ t, g ∣ I.P t ∧ g ∣ I.Q t ∧ g ∣ I.R t := fun t => h g s t ⟨⟨x,hp⟩,⟨y,hq⟩,⟨z,hr⟩⟩
  exact ⟨g,blochUngauge I g hg hd,hg,bloch_global_division_primitive_at_base I g hg hd s x y z hp hq hr hprim,bloch_global_division_components I g hg hd⟩

theorem bloch_divisor_transport_descends {M : ℝ → ℝ} {T U : ℝ}
    (I : RigidityBlochInvariant M T) (J : RigidityBlochInvariant M U) (g : Polynomial ℝ)
    (hg : g ≠ 0) (h : BlochDivisorTransport I)
    (hf : ∀ t, I.P t=g*J.P t ∧ I.Q t=g*J.Q t ∧ I.R t=g*J.R t) : BlochDivisorTransport J := by
  intro d s t hs
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩,⟨w,hw⟩⟩ := hs
  obtain ⟨a,b,c⟩ := hf s
  have hd : g*d ∣ I.P s ∧ g*d ∣ I.Q s ∧ g*d ∣ I.R s := by
    exact ⟨⟨u,by rw [a,hu]; ring⟩,⟨v,by rw [b,hv]; ring⟩,⟨w,by rw [c,hw]; ring⟩⟩
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩⟩ := h (g*d) s t hd
  obtain ⟨e,f,l⟩ := hf t
  refine ⟨⟨i,mul_left_cancel₀ hg ?_⟩,⟨j,mul_left_cancel₀ hg ?_⟩,⟨k,mul_left_cancel₀ hg ?_⟩⟩
  · rw [← e,hi]; ring
  · rw [← f,hj]; ring
  · rw [← l,hk]; ring

theorem bloch_divisor_transport_global_reduction {M : ℝ → ℝ} {T : ℝ} (I : RigidityBlochInvariant M T)
    (h : BlochDivisorTransport I) (s : ℝ) :
    ∃ (g : Polynomial ℝ) (J : RigidityBlochInvariant M T), (∀ k : ℝ, g.eval k ≠ 0) ∧
      (∀ t, PrimitiveBlochTriple (J.P t) (J.Q t) (J.R t)) ∧
      ∀ t, I.P t=g*J.P t ∧ I.Q t=g*J.Q t ∧ I.R t=g*J.R t := by
  obtain ⟨g,J,hg,hp,hf⟩ := bloch_divisor_transport_reduction I h s
  have gn : g ≠ 0 := by intro e; exact hg 0 (by simp [e])
  exact ⟨g,J,hg,bloch_divisor_transport_primitive J (bloch_divisor_transport_descends I J g gn h hf) s hp,hf⟩

/-! R83: finite real evaluation realization of the complex jet equations. -/
open scoped BigOperators

noncomputable def blochSample (S : Finset ℝ) (w : ℝ → ℝ) (P : Polynomial ℝ) : ℝ :=
  ∑ k ∈ S, w k * P.eval k

theorem bloch_sample_derivative (S : Finset ℝ) (w : ℝ → ℝ)
    (P : ℝ → Polynomial ℝ) (F : Polynomial ℝ) (t : ℝ)
    (h : ∀ k, HasDerivAt (fun u => (P u).eval k) (F.eval k) t) :
    HasDerivAt (fun u => blochSample S w (P u)) (blochSample S w F) t := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa [blochSample] using (hasDerivAt_const t (0 : ℝ))
  | @insert k S hk ih =>
    have hd : HasDerivAt (fun u => w k * (P u).eval k + blochSample S w (P u))
        (w k * F.eval k + blochSample S w F) t :=
      ((h k).const_mul (w k)).add ih
    have he : (fun u => blochSample (insert k S) w (P u)) =
        (fun u => w k * (P u).eval k + blochSample S w (P u)) := by
      funext u
      simp only [blochSample, Finset.sum_insert hk]
    rw [he]
    rw [show blochSample (insert k S) w F = w k * F.eval k + blochSample S w F by
      simp only [blochSample, Finset.sum_insert hk]]
    exact hd

theorem bloch_sample_add (S : Finset ℝ) (w : ℝ → ℝ) (P Q : Polynomial ℝ) :
    blochSample S w (P+Q) = blochSample S w P + blochSample S w Q := by
  simp only [blochSample, Polynomial.eval_add, mul_add, Finset.sum_add_distrib]

theorem bloch_sample_sub (S : Finset ℝ) (w : ℝ → ℝ) (P Q : Polynomial ℝ) :
    blochSample S w (P-Q) = blochSample S w P - blochSample S w Q := by
  simp only [blochSample, Polynomial.eval_sub, mul_sub, Finset.sum_sub_distrib]

theorem bloch_sample_scale (S : Finset ℝ) (w : ℝ → ℝ) (c : ℝ) (P : Polynomial ℝ) :
    blochSample S w (Polynomial.C c * P) = c * blochSample S w P := by
  simp only [blochSample, Polynomial.eval_mul, Polynomial.eval_C, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem bloch_sample_P {M : ℝ → ℝ} {T : ℝ} (I : RigidityBlochInvariant M T)
    (S : Finset ℝ) (w : ℝ → ℝ) (t : ℝ) :
    HasDerivAt (fun u => blochSample S w (I.P u))
      (-2 * blochSample S w (Polynomial.X * I.Q t)) t := by
  rw [← bloch_sample_scale S w (-2)]
  apply bloch_sample_derivative
  intro k
  simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, ← mul_assoc] using (I.exact_bloch k t).1

theorem bloch_sample_Q {M : ℝ → ℝ} {T : ℝ} (I : RigidityBlochInvariant M T)
    (S : Finset ℝ) (w : ℝ → ℝ) (t : ℝ) :
    HasDerivAt (fun u => blochSample S w (I.Q u))
      (2 * blochSample S w (Polynomial.X * I.P t) - 2*M t*blochSample S w (I.R t)) t := by
  rw [← bloch_sample_scale S w 2, ← bloch_sample_scale S w (2*M t), ← bloch_sample_sub]
  apply bloch_sample_derivative
  intro k
  simpa only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, ← mul_assoc] using (I.exact_bloch k t).2.1

theorem bloch_sample_R {M : ℝ → ℝ} {T : ℝ} (I : RigidityBlochInvariant M T)
    (S : Finset ℝ) (w : ℝ → ℝ) (t : ℝ) :
    HasDerivAt (fun u => blochSample S w (I.R u))
      (2*M t*blochSample S w (I.Q t)) t := by
  rw [← bloch_sample_scale S w (2*M t)]
  apply bloch_sample_derivative
  intro k
  simpa only [Polynomial.eval_mul, Polynomial.eval_C] using (I.exact_bloch k t).2.2

theorem bloch_sample_jet_system {M : ℝ → ℝ} {T : ℝ} (I : RigidityBlochInvariant M T)
    (S : Finset ℝ) (w v : ℕ → ℝ → ℝ) (a b : ℝ)
    (hr : ∀ n t (P : Polynomial ℝ), (P = I.P t ∨ P = I.Q t) →
      blochSample S (w n) (Polynomial.X * P) = a*blochSample S (w n) P-b*blochSample S (v n) P+
        (if n=0 then 0 else blochSample S (w (n-1)) P))
    (hi : ∀ n t (P : Polynomial ℝ), (P = I.P t ∨ P = I.Q t) →
      blochSample S (v n) (Polynomial.X * P) = a*blochSample S (v n) P+b*blochSample S (w n) P+
        (if n=0 then 0 else blochSample S (v (n-1)) P)) :
    BlochJetSystem M a b
      (fun n t => blochSample S (w n) (I.P t)) (fun n t => blochSample S (w n) (I.Q t))
      (fun n t => blochSample S (w n) (I.R t)) (fun n t => blochSample S (v n) (I.P t))
      (fun n t => blochSample S (v n) (I.Q t)) (fun n t => blochSample S (v n) (I.R t)) := by
  intro n t
  have hp := bloch_sample_P I S (w n) t
  have hq := bloch_sample_Q I S (w n) t
  have hx := bloch_sample_P I S (v n) t
  have hy := bloch_sample_Q I S (v n) t
  rw [hr n t _ (Or.inr rfl)] at hp
  rw [hr n t _ (Or.inl rfl)] at hq
  rw [hi n t _ (Or.inr rfl)] at hx
  rw [hi n t _ (Or.inl rfl)] at hy
  refine ⟨?_, ?_, bloch_sample_R I S (w n) t, ?_, ?_, bloch_sample_R I S (v n) t⟩
  · convert hp using 1; ring
  · convert hq using 1; ring
  · convert hx using 1; ring
  · convert hy using 1; ring


/-! R85: uniform degree control and finite-sampling reduction. -/
theorem bloch_square_top_coeff (p : Polynomial ℝ) (N : ℕ) (h : p.natDegree ≤ N) :
    (p^2).coeff (2*N) = if p.natDegree = N then p.leadingCoeff^2 else 0 := by
  by_cases hz : p = 0
  · subst p; simp
  by_cases he : p.natDegree = N
  · simp only [he, ite_true]
    have hd : (p^2).natDegree = 2*N := by
      rw [Polynomial.natDegree_pow, he]
    rw [← hd, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_pow]
  · simp only [he, ite_false]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [Polynomial.natDegree_pow]; omega

theorem bloch_sum_square_top_coeff (p q r : Polynomial ℝ) (N : ℕ)
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N) (hr : r.natDegree ≤ N) :
    (p^2+q^2+r^2).coeff (2*N) =
      (if p.natDegree=N then p.leadingCoeff^2 else 0) +
      (if q.natDegree=N then q.leadingCoeff^2 else 0) +
      (if r.natDegree=N then r.leadingCoeff^2 else 0) := by
  simp only [Polynomial.coeff_add, bloch_square_top_coeff p N hp,
    bloch_square_top_coeff q N hq, bloch_square_top_coeff r N hr]

theorem bloch_sum_square_degree_bound (p q r : Polynomial ℝ) :
    2 * max p.natDegree (max q.natDegree r.natDegree) ≤ (p^2+q^2+r^2).natDegree := by
  let N := max p.natDegree (max q.natDegree r.natDegree)
  change 2*N ≤ _
  have hp : p.natDegree ≤ N := by dsimp [N]; omega
  have hq : q.natDegree ≤ N := by dsimp [N]; omega
  have hr : r.natDegree ≤ N := by dsimp [N]; omega
  by_contra! h
  have hn : 0 < N := by omega
  have hc := Polynomial.coeff_eq_zero_of_natDegree_lt h
  rw [bloch_sum_square_top_coeff p q r N hp hq hr] at hc
  have hm : p.natDegree=N ∨ q.natDegree=N ∨ r.natDegree=N := by dsimp [N]; omega
  have nonneg (u : Polynomial ℝ) : 0 ≤ (if u.natDegree=N then u.leadingCoeff^2 else 0) := by
    split <;> positivity
  rcases hm with he | he | he
  · have hz : p ≠ 0 := by intro e; simp [e] at he; omega
    have hl : p.leadingCoeff ≠ 0 := by simpa using hz
    simp only [he, ite_true] at hc
    nlinarith [nonneg q, nonneg r, sq_pos_of_ne_zero hl]
  · have hz : q ≠ 0 := by intro e; simp [e] at he; omega
    have hl : q.leadingCoeff ≠ 0 := by simpa using hz
    simp only [he, ite_true] at hc
    nlinarith [nonneg p, nonneg r, sq_pos_of_ne_zero hl]
  · have hz : r ≠ 0 := by intro e; simp [e] at he; omega
    have hl : r.leadingCoeff ≠ 0 := by simpa using hz
    simp only [he, ite_true] at hc
    nlinarith [nonneg p, nonneg q, sq_pos_of_ne_zero hl]

theorem bloch_uniform_degree_bound {M : ℝ → ℝ} {T : ℝ} (I : RigidityBlochInvariant M T)
    (s t : ℝ) :
    2*(I.P t).natDegree ≤ (I.P s^2+I.Q s^2+I.R s^2).natDegree ∧
    2*(I.Q t).natDegree ≤ (I.P s^2+I.Q s^2+I.R s^2).natDegree ∧
    2*(I.R t).natDegree ≤ (I.P s^2+I.Q s^2+I.R s^2).natDegree := by
  have h := bloch_sum_square_degree_bound (I.P t) (I.Q t) (I.R t)
  rw [bloch_spectrum_polynomial_conserved I t s] at h
  omega

theorem bloch_uniform_shifted_degree_bound {M : ℝ → ℝ} {T : ℝ} (I : RigidityBlochInvariant M T)
    (s t : ℝ) :
    (Polynomial.X*I.P t).natDegree ≤ (I.P s^2+I.Q s^2+I.R s^2).natDegree+1 ∧
    (Polynomial.X*I.Q t).natDegree ≤ (I.P s^2+I.Q s^2+I.R s^2).natDegree+1 := by
  obtain ⟨hp,hq,_⟩ := bloch_uniform_degree_bound I s t
  have h (p : Polynomial ℝ) : (Polynomial.X*p).natDegree ≤ p.natDegree+1 := by
    by_cases hz : p=0
    · simp [hz]
    · rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hz, Polynomial.natDegree_X]; omega
  have h1 := h (I.P t)
  have h2 := h (I.Q t)
  omega

noncomputable def blochSampleReconstruct (S : Finset ℝ) (L : ℝ → Polynomial ℝ)
    (p : Polynomial ℝ) : Polynomial ℝ := ∑ k ∈ S, Polynomial.C (p.eval k) * L k

theorem bloch_sample_reconstruct_add (S : Finset ℝ) (L : ℝ → Polynomial ℝ) (p q : Polynomial ℝ) :
    blochSampleReconstruct S L (p+q) = blochSampleReconstruct S L p+blochSampleReconstruct S L q := by
  simp only [blochSampleReconstruct, Polynomial.eval_add, map_add, add_mul, Finset.sum_add_distrib]

theorem bloch_sample_reconstruct_scale (S : Finset ℝ) (L : ℝ → Polynomial ℝ) (c : ℝ) (p : Polynomial ℝ) :
    blochSampleReconstruct S L (Polynomial.C c*p) = Polynomial.C c*blochSampleReconstruct S L p := by
  simp only [blochSampleReconstruct, Polynomial.eval_mul, Polynomial.eval_C, map_mul, Finset.mul_sum, mul_assoc]

theorem bloch_sample_reconstruct_coeff (S : Finset ℝ) (L : ℝ → Polynomial ℝ) (p : Polynomial ℝ) (n : ℕ) :
    (blochSampleReconstruct S L p).coeff n = blochSample S (fun k => (L k).coeff n) p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [blochSampleReconstruct, blochSample]
  | @insert k S hk ih =>
    simp only [blochSampleReconstruct, blochSample, Finset.sum_insert hk, Polynomial.coeff_add, Polynomial.coeff_C_mul] at *
    rw [ih]; ring

theorem bloch_sample_coeff_realization (S : Finset ℝ) (L : ℝ → Polynomial ℝ) (N : ℕ)
    (h : ∀ p : Polynomial ℝ, p.natDegree ≤ N → blochSampleReconstruct S L p=p)
    (p : Polynomial ℝ) (hp : p.natDegree ≤ N) (n : ℕ) :
    blochSample S (fun k => (L k).coeff n) p = p.coeff n := by
  rw [← bloch_sample_reconstruct_coeff, h p hp]

theorem bloch_sample_coeff_derivative (S : Finset ℝ) (L : ℝ → Polynomial ℝ) (N : ℕ)
    (h : ∀ p : Polynomial ℝ, p.natDegree ≤ N → blochSampleReconstruct S L p=p)
    (P : ℝ → Polynomial ℝ) (F : Polynomial ℝ) (t : ℝ) (n : ℕ)
    (hp : ∀ u, (P u).natDegree ≤ N) (hf : F.natDegree ≤ N)
    (hd : ∀ k, HasDerivAt (fun u => (P u).eval k) (F.eval k) t) :
    HasDerivAt (fun u => (P u).coeff n) (F.coeff n) t := by
  have e : (fun u => blochSample S (fun k => (L k).coeff n) (P u)) = (fun u => (P u).coeff n) := by
    funext u; exact bloch_sample_coeff_realization S L N h (P u) (hp u) n
  have hh := bloch_sample_derivative S (fun k => (L k).coeff n) P F t hd
  rw [e, bloch_sample_coeff_realization S L N h F hf n] at hh
  exact hh

/-! R87: unconditional finite interpolation and coefficient dynamics. -/
theorem bloch_lagrange_reconstruction (S : Finset ℝ) (N : ℕ)
    (hc : S.card = N+1) (p : Polynomial ℝ) (hp : p.natDegree ≤ N) :
    blochSampleReconstruct S (Lagrange.basis S id) p = p := by
  have hdeg : p.degree < (S.card : WithBot ℕ) := by
    apply lt_of_le_of_lt Polynomial.degree_le_natDegree
    exact_mod_cast (show p.natDegree < S.card by omega)
  have hpol := Lagrange.eq_interpolate (s := S) (v := id) (f := p)
    (fun _ _ _ _ he => he) hdeg
  rw [Lagrange.interpolate_apply] at hpol
  simpa only [blochSampleReconstruct, id_eq] using hpol.symm

theorem bloch_interpolation_exists (N : ℕ) :
    ∃ (S : Finset ℝ) (L : ℝ → Polynomial ℝ), S.card = N+1 ∧
      ∀ p : Polynomial ℝ, p.natDegree ≤ N → blochSampleReconstruct S L p = p := by
  obtain ⟨S,_,hc⟩ := (Set.infinite_univ : (Set.univ : Set ℝ).Infinite).exists_subset_card_eq (N+1)
  exact ⟨S,Lagrange.basis S id,hc,bloch_lagrange_reconstruction S N hc⟩

theorem bloch_interpolation_uniform {M : ℝ → ℝ} {T : ℝ} (I : RigidityBlochInvariant M T) (s : ℝ) :
    ∃ (S : Finset ℝ) (L : ℝ → Polynomial ℝ), ∀ t,
      blochSampleReconstruct S L (I.P t) = I.P t ∧
      blochSampleReconstruct S L (I.Q t) = I.Q t ∧
      blochSampleReconstruct S L (I.R t) = I.R t ∧
      blochSampleReconstruct S L (Polynomial.X*I.P t) = Polynomial.X*I.P t ∧
      blochSampleReconstruct S L (Polynomial.X*I.Q t) = Polynomial.X*I.Q t := by
  let N := (I.P s^2+I.Q s^2+I.R s^2).natDegree+1
  obtain ⟨S,L,_,h⟩ := bloch_interpolation_exists N
  refine ⟨S,L,fun t => ?_⟩
  obtain ⟨hp,hq,hr⟩ := bloch_uniform_degree_bound I s t
  obtain ⟨hx,hy⟩ := bloch_uniform_shifted_degree_bound I s t
  exact ⟨h _ (by dsimp [N]; omega),h _ (by dsimp [N]; omega),h _ (by dsimp [N]; omega),h _ hx,h _ hy⟩

theorem bloch_linear_sample_realization (S : Finset ℝ) (L : ℝ → Polynomial ℝ)
    (f : Polynomial ℝ →ₗ[ℝ] ℝ) (p : Polynomial ℝ)
    (h : blochSampleReconstruct S L p = p) :
    blochSample S (fun k => f (L k)) p = f p := by
  have he := congrArg (fun q : Polynomial ℝ => f q) h
  change f (blochSampleReconstruct S L p) = f p at he
  rw [blochSampleReconstruct, map_sum] at he
  have hs (k : ℝ) : f (Polynomial.C (p.eval k) * L k) = p.eval k * f (L k) := by
    calc
      f (Polynomial.C (p.eval k) * L k) = f (p.eval k • L k) := by rw [Polynomial.smul_eq_C_mul]
      _ = p.eval k * f (L k) := map_smul f _ _
  simp only [hs] at he
  unfold blochSample
  rw [← he]
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem bloch_linear_P_derivative {M : ℝ → ℝ} {T : ℝ} (I : RigidityBlochInvariant M T)
    (f : Polynomial ℝ →ₗ[ℝ] ℝ) (t : ℝ) :
    HasDerivAt (fun u => f (I.P u)) (-2*f (Polynomial.X*I.Q t)) t := by
  obtain ⟨S,L,h⟩ := bloch_interpolation_uniform I t
  have e : (fun u => blochSample S (fun k => f (L k)) (I.P u)) = (fun u => f (I.P u)) := by
    funext u; exact bloch_linear_sample_realization S L f _ (h u).1
  have hd := bloch_sample_P I S (fun k => f (L k)) t
  rw [e,bloch_linear_sample_realization S L f _ (h t).2.2.2.2] at hd
  exact hd

theorem bloch_linear_Q_derivative {M : ℝ → ℝ} {T : ℝ} (I : RigidityBlochInvariant M T)
    (f : Polynomial ℝ →ₗ[ℝ] ℝ) (t : ℝ) :
    HasDerivAt (fun u => f (I.Q u)) (2*f (Polynomial.X*I.P t)-2*M t*f (I.R t)) t := by
  obtain ⟨S,L,h⟩ := bloch_interpolation_uniform I t
  have e : (fun u => blochSample S (fun k => f (L k)) (I.Q u)) = (fun u => f (I.Q u)) := by
    funext u; exact bloch_linear_sample_realization S L f _ (h u).2.1
  have hd := bloch_sample_Q I S (fun k => f (L k)) t
  rw [e,bloch_linear_sample_realization S L f _ (h t).2.2.2.1,
    bloch_linear_sample_realization S L f _ (h t).2.2.1] at hd
  exact hd

theorem bloch_linear_R_derivative {M : ℝ → ℝ} {T : ℝ} (I : RigidityBlochInvariant M T)
    (f : Polynomial ℝ →ₗ[ℝ] ℝ) (t : ℝ) :
    HasDerivAt (fun u => f (I.R u)) (2*M t*f (I.Q t)) t := by
  obtain ⟨S,L,h⟩ := bloch_interpolation_uniform I t
  have e : (fun u => blochSample S (fun k => f (L k)) (I.R u)) = (fun u => f (I.R u)) := by
    funext u; exact bloch_linear_sample_realization S L f _ (h u).2.2.1
  have hd := bloch_sample_R I S (fun k => f (L k)) t
  rw [e,bloch_linear_sample_realization S L f _ (h t).2.1] at hd
  exact hd

theorem bloch_linear_dynamics {M : ℝ → ℝ} {T : ℝ} (I : RigidityBlochInvariant M T)
    (f : Polynomial ℝ →ₗ[ℝ] ℝ) (t : ℝ) :
    HasDerivAt (fun u => f (I.P u)) (-2*f (Polynomial.X*I.Q t)) t ∧
    HasDerivAt (fun u => f (I.Q u)) (2*f (Polynomial.X*I.P t)-2*M t*f (I.R t)) t ∧
    HasDerivAt (fun u => f (I.R u)) (2*M t*f (I.Q t)) t :=
  ⟨bloch_linear_P_derivative I f t,bloch_linear_Q_derivative I f t,bloch_linear_R_derivative I f t⟩

/-! R88: linear jet transfer and concrete complex translated coefficients. -/
theorem bloch_linear_jet_system {M : ℝ → ℝ} {T : ℝ} (I : RigidityBlochInvariant M T)
    (f g : ℕ → Polynomial ℝ →ₗ[ℝ] ℝ) (a b : ℝ)
    (hr : ∀ n P, f n (Polynomial.X * P) = a*f n P-b*g n P+
      (if n=0 then 0 else f (n-1) P))
    (hi : ∀ n P, g n (Polynomial.X * P) = a*g n P+b*f n P+
      (if n=0 then 0 else g (n-1) P)) :
    BlochJetSystem M a b
      (fun n t => f n (I.P t)) (fun n t => f n (I.Q t))
      (fun n t => f n (I.R t)) (fun n t => g n (I.P t))
      (fun n t => g n (I.Q t)) (fun n t => g n (I.R t)) := by
  intro n t
  have hp := bloch_linear_P_derivative I (f n) t
  have hq := bloch_linear_Q_derivative I (f n) t
  have hx := bloch_linear_P_derivative I (g n) t
  have hy := bloch_linear_Q_derivative I (g n) t
  rw [hr] at hp hq
  rw [hi] at hx hy
  refine ⟨?_, ?_, bloch_linear_R_derivative I (f n) t, ?_, ?_, bloch_linear_R_derivative I (g n) t⟩
  · convert hp using 1; ring
  · convert hq using 1; ring
  · convert hx using 1; ring
  · convert hy using 1; ring

noncomputable def blochShiftHom (c : ℂ) : Polynomial ℝ →+* Polynomial ℂ :=
  Polynomial.eval₂RingHom (Polynomial.C.comp Complex.ofRealHom) (Polynomial.X + Polynomial.C c)

theorem bloch_shift_X (c : ℂ) : blochShiftHom c Polynomial.X = Polynomial.X + Polynomial.C c := by
  simp [blochShiftHom]

theorem bloch_shift_C (c : ℂ) (r : ℝ) : blochShiftHom c (Polynomial.C r) = Polynomial.C (r : ℂ) := by
  simp [blochShiftHom]

noncomputable def blochJetRe (c : ℂ) (n : ℕ) : Polynomial ℝ →ₗ[ℝ] ℝ where
  toFun p := ((blochShiftHom c p).coeff n).re
  map_add' p q := by simp
  map_smul' r p := by
    change ((blochShiftHom c (r • p)).coeff n).re = r * ((blochShiftHom c p).coeff n).re
    rw [Polynomial.smul_eq_C_mul, map_mul, bloch_shift_C, Polynomial.coeff_C_mul]
    simp [Complex.mul_re]

noncomputable def blochJetIm (c : ℂ) (n : ℕ) : Polynomial ℝ →ₗ[ℝ] ℝ where
  toFun p := ((blochShiftHom c p).coeff n).im
  map_add' p q := by simp
  map_smul' r p := by
    change ((blochShiftHom c (r • p)).coeff n).im = r * ((blochShiftHom c p).coeff n).im
    rw [Polynomial.smul_eq_C_mul, map_mul, bloch_shift_C, Polynomial.coeff_C_mul]
    simp [Complex.mul_im]

theorem bloch_shift_coeff_X (c : ℂ) (n : ℕ) (p : Polynomial ℝ) :
    (blochShiftHom c (Polynomial.X*p)).coeff n =
      c*(blochShiftHom c p).coeff n + (if n=0 then 0 else (blochShiftHom c p).coeff (n-1)) := by
  rw [map_mul, bloch_shift_X, add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
  cases n with
  | zero => simp
  | succ n => simp [Polynomial.coeff_X_mul]; ring

theorem bloch_jet_re_X (c : ℂ) (n : ℕ) (p : Polynomial ℝ) :
    blochJetRe c n (Polynomial.X*p) = c.re*blochJetRe c n p-c.im*blochJetIm c n p+
      (if n=0 then 0 else blochJetRe c (n-1) p) := by
  change ((blochShiftHom c (Polynomial.X*p)).coeff n).re = _
  rw [bloch_shift_coeff_X]
  by_cases h : n=0 <;> simp [h, blochJetRe, blochJetIm, Complex.mul_re]

theorem bloch_jet_im_X (c : ℂ) (n : ℕ) (p : Polynomial ℝ) :
    blochJetIm c n (Polynomial.X*p) = c.re*blochJetIm c n p+c.im*blochJetRe c n p+
      (if n=0 then 0 else blochJetIm c (n-1) p) := by
  change ((blochShiftHom c (Polynomial.X*p)).coeff n).im = _
  rw [bloch_shift_coeff_X]
  by_cases h : n=0 <;> simp [h, blochJetRe, blochJetIm, Complex.mul_im, add_comm]

theorem bloch_complex_jet_system {M : ℝ → ℝ} {T : ℝ} (I : RigidityBlochInvariant M T) (c : ℂ) :
    BlochJetSystem M c.re c.im
      (fun n t => blochJetRe c n (I.P t)) (fun n t => blochJetRe c n (I.Q t))
      (fun n t => blochJetRe c n (I.R t)) (fun n t => blochJetIm c n (I.P t))
      (fun n t => blochJetIm c n (I.Q t)) (fun n t => blochJetIm c n (I.R t)) :=
  bloch_linear_jet_system I (blochJetRe c) (blochJetIm c) c.re c.im (bloch_jet_re_X c) (bloch_jet_im_X c)

theorem bloch_complex_jet_transport {M : ℝ → ℝ} {T : ℝ} (I : RigidityBlochInvariant M T)
    (c : ℂ) (s t : ℝ) (N : ℕ) :
    (∀ n ≤ N, (blochShiftHom c (I.P s)).coeff n=0 ∧ (blochShiftHom c (I.Q s)).coeff n=0 ∧ (blochShiftHom c (I.R s)).coeff n=0) →
    (∀ n ≤ N, (blochShiftHom c (I.P t)).coeff n=0 ∧ (blochShiftHom c (I.Q t)).coeff n=0 ∧ (blochShiftHom c (I.R t)).coeff n=0) := by
  intro h
  have hz : ∀ n ≤ N, BlochJetZero
      (fun n t => blochJetRe c n (I.P t)) (fun n t => blochJetRe c n (I.Q t))
      (fun n t => blochJetRe c n (I.R t)) (fun n t => blochJetIm c n (I.P t))
      (fun n t => blochJetIm c n (I.Q t)) (fun n t => blochJetIm c n (I.R t)) n s := by
    intro n hn
    obtain ⟨hp,hq,hr⟩ := h n hn
    simp [BlochJetZero, blochJetRe, blochJetIm, hp,hq,hr]
  intro n hn
  obtain ⟨hp,hq,hr,hx,hy,hz'⟩ := bloch_jet_zero_prefix M c.re c.im s _ _ _ _ _ _ (bloch_complex_jet_system I c) N hz n hn t
  refine ⟨?_,?_,?_⟩
  · apply Complex.ext
    · simpa [blochJetRe] using hp
    · simpa [blochJetIm] using hx
  · apply Complex.ext
    · simpa [blochJetRe] using hq
    · simpa [blochJetIm] using hy
  · apply Complex.ext
    · simpa [blochJetRe] using hr
    · simpa [blochJetIm] using hz'


/-! R89: multiplicity transport and global primitive reduction. -/
theorem bloch_shift_pow_dvd_iff (c : ℂ) (p : Polynomial ℝ) (N : ℕ) :
    Polynomial.X ^ N ∣ blochShiftHom c p ↔
      ∀ n < N, (blochShiftHom c p).coeff n = 0 := by
  exact?

theorem bloch_shift_pow_transport {M : ℝ → ℝ} {T : ℝ}
    (I : RigidityBlochInvariant M T) (c : ℂ) (s t : ℝ) (N : ℕ)
    (h : Polynomial.X^N ∣ blochShiftHom c (I.P s) ∧
      Polynomial.X^N ∣ blochShiftHom c (I.Q s) ∧ Polynomial.X^N ∣ blochShiftHom c (I.R s)) :
    Polynomial.X^N ∣ blochShiftHom c (I.P t) ∧
      Polynomial.X^N ∣ blochShiftHom c (I.Q t) ∧ Polynomial.X^N ∣ blochShiftHom c (I.R t) := by
  cases N with
  | zero => simp
  | succ N =>
    obtain ⟨hp,hq,hr⟩ := h
    have hz := bloch_complex_jet_transport I c s t N (fun n hn =>
      ⟨(bloch_shift_pow_dvd_iff c _ _).mp hp n (by omega),
       (bloch_shift_pow_dvd_iff c _ _).mp hq n (by omega),
       (bloch_shift_pow_dvd_iff c _ _).mp hr n (by omega)⟩)
    exact ⟨(bloch_shift_pow_dvd_iff c _ _).mpr (fun n hn => (hz n (by omega)).1),
      (bloch_shift_pow_dvd_iff c _ _).mpr (fun n hn => (hz n (by omega)).2.1),
      (bloch_shift_pow_dvd_iff c _ _).mpr (fun n hn => (hz n (by omega)).2.2)⟩

theorem bloch_shift_pow_transport_iff {M : ℝ → ℝ} {T : ℝ}
    (I : RigidityBlochInvariant M T) (c : ℂ) (s t : ℝ) (N : ℕ) :
    (Polynomial.X^N ∣ blochShiftHom c (I.P s) ∧ Polynomial.X^N ∣ blochShiftHom c (I.Q s) ∧ Polynomial.X^N ∣ blochShiftHom c (I.R s)) ↔
    (Polynomial.X^N ∣ blochShiftHom c (I.P t) ∧ Polynomial.X^N ∣ blochShiftHom c (I.Q t) ∧ Polynomial.X^N ∣ blochShiftHom c (I.R t)) :=
  ⟨bloch_shift_pow_transport I c s t N, bloch_shift_pow_transport I c t s N⟩

theorem bloch_shift_factor_forward (c : ℂ) (g p : Polynomial ℝ) (N : ℕ)
    (h : g ∣ p) (hg : Polynomial.X^N ∣ blochShiftHom c g) :
    Polynomial.X^N ∣ blochShiftHom c p := by
  obtain ⟨q,hq⟩ := h
  obtain ⟨r,hr⟩ := hg
  refine ⟨r*blochShiftHom c q,?_⟩
  rw [hq,map_mul,hr]; ring

-- The remaining algebraic separation statement is isolated explicitly.
def BlochShiftDivisorSeparation : Prop :=
  ∀ g p : Polynomial ℝ, g ≠ 0 →
    (∀ (c : ℂ) (N : ℕ), Polynomial.X^N ∣ blochShiftHom c g →
      Polynomial.X^N ∣ blochShiftHom c p) → g ∣ p

theorem bloch_divisor_transport_of_separation {M : ℝ → ℝ} {T : ℝ}
    (I : RigidityBlochInvariant M T) (hsep : BlochShiftDivisorSeparation) : BlochDivisorTransport I := by
  intro g s t hs
  have hg : g ≠ 0 := by
    intro e
    obtain ⟨⟨p,hp⟩,⟨q,hq⟩,⟨r,hr⟩⟩ := hs
    have h := I.positive_norm s 0
    simp [e,hp,hq,hr] at h
  have ht : ∀ (c : ℂ) (N : ℕ), Polynomial.X^N ∣ blochShiftHom c g →
      Polynomial.X^N ∣ blochShiftHom c (I.P t) ∧ Polynomial.X^N ∣ blochShiftHom c (I.Q t) ∧ Polynomial.X^N ∣ blochShiftHom c (I.R t) := by
    intro c N hc
    exact bloch_shift_pow_transport I c s t N ⟨bloch_shift_factor_forward c g _ N hs.1 hc,
      bloch_shift_factor_forward c g _ N hs.2.1 hc,bloch_shift_factor_forward c g _ N hs.2.2 hc⟩
  exact ⟨hsep g _ hg (fun c N hc => (ht c N hc).1),
    hsep g _ hg (fun c N hc => (ht c N hc).2.1),hsep g _ hg (fun c N hc => (ht c N hc).2.2)⟩

theorem bloch_global_primitive_of_separation {M : ℝ → ℝ} {T : ℝ}
    (I : RigidityBlochInvariant M T) (hsep : BlochShiftDivisorSeparation) (s : ℝ) :
    ∃ (g : Polynomial ℝ) (J : RigidityBlochInvariant M T), (∀ k : ℝ, g.eval k ≠ 0) ∧
      (∀ t, PrimitiveBlochTriple (J.P t) (J.Q t) (J.R t)) ∧
      ∀ t, I.P t=g*J.P t ∧ I.Q t=g*J.Q t ∧ I.R t=g*J.R t :=
  bloch_divisor_transport_global_reduction I (bloch_divisor_transport_of_separation I hsep) s

theorem bloch_common_divisors_iff_of_separation {M : ℝ → ℝ} {T : ℝ}
    (I : RigidityBlochInvariant M T) (hsep : BlochShiftDivisorSeparation) (g : Polynomial ℝ) (s t : ℝ) :
    (g ∣ I.P s ∧ g ∣ I.Q s ∧ g ∣ I.R s) ↔ (g ∣ I.P t ∧ g ∣ I.Q t ∧ g ∣ I.R t) :=
  bloch_divisor_transport_iff I (bloch_divisor_transport_of_separation I hsep) g s t

theorem bloch_primitive_iff_of_separation {M : ℝ → ℝ} {T : ℝ}
    (I : RigidityBlochInvariant M T) (hsep : BlochShiftDivisorSeparation) (s t : ℝ) :
    PrimitiveBlochTriple (I.P s) (I.Q s) (I.R s) ↔ PrimitiveBlochTriple (I.P t) (I.Q t) (I.R t) :=
  bloch_divisor_transport_primitive_iff I (bloch_divisor_transport_of_separation I hsep) s t

/-! R90: algebraic separation by induction on complex polynomial degree. -/
noncomputable def blochComplexShift (c : ℂ) : Polynomial ℂ →+* Polynomial ℂ :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.X + Polynomial.C c)

theorem bloch_complex_shift_X_sub (c : ℂ) :
    blochComplexShift c (Polynomial.X - Polynomial.C c) = Polynomial.X := by
  simp [blochComplexShift]

theorem bloch_complex_shift_map (c : ℂ) (p : Polynomial ℝ) :
    blochComplexShift c (p.map Complex.ofRealHom) = blochShiftHom c p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a => simp [← Polynomial.C_mul_X_pow_eq_monomial, blochComplexShift, blochShiftHom]

theorem bloch_complex_shift_coeff_zero (c : ℂ) (p : Polynomial ℂ) :
    (blochComplexShift c p).coeff 0 = p.eval c := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    simp [← Polynomial.C_mul_X_pow_eq_monomial, blochComplexShift, Polynomial.coeff_zero_eq_eval_zero]

theorem bloch_complex_shift_linear_dvd (c : ℂ) (p : Polynomial ℂ)
    (h : Polynomial.X ∣ blochComplexShift c p) : Polynomial.X - Polynomial.C c ∣ p := by
  have hz : (blochComplexShift c p).coeff 0 = 0 := by
    obtain ⟨q,hq⟩ := h
    rw [hq]
    simp
  rw [bloch_complex_shift_coeff_zero] at hz
  exact Polynomial.dvd_iff_isRoot.mpr hz

set_option maxHeartbeats 4000000 in
theorem bloch_complex_shift_separation (g p : Polynomial ℂ) (hg : g ≠ 0)
    (h : ∀ (c : ℂ) (N : ℕ), Polynomial.X^N ∣ blochComplexShift c g →
      Polynomial.X^N ∣ blochComplexShift c p) : g ∣ p := by
  induction hn : g.natDegree using Nat.strong_induction_on generalizing g p with
  | ind n ih =>
    by_cases hz : g.natDegree = 0
    · have he : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hz
      have hc : g.coeff 0 ≠ 0 := by
        intro hc
        apply hg
        rw [he,hc,map_zero]
      refine ⟨Polynomial.C (g.coeff 0)⁻¹ * p, ?_⟩
      calc
        p = (1 : Polynomial ℂ) * p := by simp
        _ = (Polynomial.C (g.coeff 0) * Polynomial.C (g.coeff 0)⁻¹) * p := by
          rw [← map_mul, mul_inv_cancel₀ hc, map_one]
        _ = g * (Polynomial.C (g.coeff 0)⁻¹ * p) := by rw [← he, mul_assoc]
    · have hr : ∃ c : ℂ, g.IsRoot c := by
        apply IsAlgClosed.exists_root
        intro he
        apply hz
        rw [Polynomial.degree_eq_natDegree hg] at he
        exact_mod_cast he
      obtain ⟨c,hc⟩ := hr
      obtain ⟨q,hq⟩ := Polynomial.dvd_iff_isRoot.mpr hc
      have hq0 : q ≠ 0 := by
        intro e
        apply hg
        simp [hq,e]
      have hd : q.natDegree < n := by
        have he : g.natDegree = 1 + q.natDegree := by
          have hlin : (Polynomial.X - Polynomial.C c : Polynomial ℂ) ≠ 0 := by
            intro hzero
            have hh := congrArg Polynomial.natDegree hzero
            simp at hh
          rw [hq, Polynomial.natDegree_mul hlin hq0, Polynomial.natDegree_X_sub_C]
        omega
      have hx : Polynomial.X ∣ blochComplexShift c g := by
        rw [hq,map_mul,bloch_complex_shift_X_sub]
        exact dvd_mul_right _ _
      have hpX : (Polynomial.X : Polynomial ℂ) ∣ blochComplexShift c p := by
        simpa only [pow_one] using h c 1 (by simpa only [pow_one] using hx)
      obtain ⟨r,hr⟩ := bloch_complex_shift_linear_dvd c p hpX
      have ht : ∀ (a : ℂ) (N : ℕ), Polynomial.X^N ∣ blochComplexShift a q →
          Polynomial.X^N ∣ blochComplexShift a r := by
        intro a N ha
        by_cases e : a = c
        · subst a
          have hb : Polynomial.X^(N+1) ∣ blochComplexShift c g := by
            rw [hq,map_mul,bloch_complex_shift_X_sub,pow_succ']
            exact mul_dvd_mul_left _ ha
          have hh := h c (N+1) hb
          rw [hr,map_mul,bloch_complex_shift_X_sub,pow_succ'] at hh
          exact (mul_dvd_mul_iff_left (by simp : (Polynomial.X : Polynomial ℂ) ≠ 0)).mp hh
        · have hb : Polynomial.X^N ∣ blochComplexShift a g := by
            rw [hq,map_mul]
            exact dvd_mul_of_dvd_right ha _
          have hh := h a N hb
          rw [hr,map_mul] at hh
          have hu : IsCoprime (Polynomial.X : Polynomial ℂ) (blochComplexShift a (Polynomial.X - Polynomial.C c)) := by
            have hne : a-c ≠ 0 := sub_ne_zero.mpr e
            refine ⟨-Polynomial.C (a-c)⁻¹, Polynomial.C (a-c)⁻¹, ?_⟩
            have he : blochComplexShift a (Polynomial.X - Polynomial.C c) = Polynomial.X + Polynomial.C (a-c) := by
              simp [blochComplexShift, map_sub]; ring
            rw [he]
            calc
              -Polynomial.C (a-c)⁻¹ * Polynomial.X + Polynomial.C (a-c)⁻¹ * (Polynomial.X + Polynomial.C (a-c)) = Polynomial.C (a-c)⁻¹ * Polynomial.C (a-c) := by ring
              _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hne, map_one]
          have huN : IsCoprime ((Polynomial.X : Polynomial ℂ)^N) (blochComplexShift a (Polynomial.X - Polynomial.C c)) := hu.pow_left
          exact huN.dvd_of_dvd_mul_left hh
      obtain ⟨v,hv⟩ := ih q.natDegree hd q r hq0 ht rfl
      refine ⟨v,?_⟩
      rw [hq,hr,hv]; ring

set_option maxHeartbeats 8000000 in
theorem bloch_shift_divisor_separation : BlochShiftDivisorSeparation := by
  intro g p hg h
  have hg' : g.map Complex.ofRealHom ≠ 0 := by
    intro hz
    apply hg
    exact (Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective) (by simpa using hz)
  have hd : g.map Complex.ofRealHom ∣ p.map Complex.ofRealHom := by
    apply bloch_complex_shift_separation _ _ hg'
    intro c N hc
    rw [bloch_complex_shift_map] at hc ⊢
    exact h c N hc
  change g.map (algebraMap ℝ ℂ) ∣ p.map (algebraMap ℝ ℂ) at hd
  rw [Polynomial.map_dvd_map' (algebraMap ℝ ℂ)] at hd
  exact hd


theorem bloch_global_divisor_transport {M : ℝ → ℝ} {T : ℝ}
    (I : RigidityBlochInvariant M T) : BlochDivisorTransport I :=
  bloch_divisor_transport_of_separation I bloch_shift_divisor_separation

theorem bloch_global_primitive_normalization {M : ℝ → ℝ} {T : ℝ}
    (I : RigidityBlochInvariant M T) (s : ℝ) :
    ∃ (g : Polynomial ℝ) (J : RigidityBlochInvariant M T), (∀ k : ℝ, g.eval k ≠ 0) ∧
      (∀ t, PrimitiveBlochTriple (J.P t) (J.Q t) (J.R t)) ∧
      ∀ t, I.P t=g*J.P t ∧ I.Q t=g*J.Q t ∧ I.R t=g*J.R t :=
  bloch_global_primitive_of_separation I bloch_shift_divisor_separation s

theorem bloch_global_common_divisors_iff {M : ℝ → ℝ} {T : ℝ}
    (I : RigidityBlochInvariant M T) (g : Polynomial ℝ) (s t : ℝ) :
    (g ∣ I.P s ∧ g ∣ I.Q s ∧ g ∣ I.R s) ↔ (g ∣ I.P t ∧ g ∣ I.Q t ∧ g ∣ I.R t) :=
  bloch_common_divisors_iff_of_separation I bloch_shift_divisor_separation g s t

theorem bloch_global_primitive_iff {M : ℝ → ℝ} {T : ℝ}
    (I : RigidityBlochInvariant M T) (s t : ℝ) :
    PrimitiveBlochTriple (I.P s) (I.Q s) (I.R s) ↔ PrimitiveBlochTriple (I.P t) (I.Q t) (I.R t) :=
  bloch_primitive_iff_of_separation I bloch_shift_divisor_separation s t

/-! R96: inverse rigidity for projective trajectories, canonical primitive
normalization, and constructive degree-two realization. -/

theorem mixed_bloch_dot_derivative {M N : ℝ → ℝ} {T U : ℝ}
    (I : RigidityBlochInvariant M T) (J : RigidityBlochInvariant N U) (k t : ℝ) :
    HasDerivAt (fun u => (I.P u).eval k*(J.P u).eval k +
      (I.Q u).eval k*(J.Q u).eval k + (I.R u).eval k*(J.R u).eval k)
      (2*(M t-N t)*((I.Q t).eval k*(J.R t).eval k-(I.R t).eval k*(J.Q t).eval k)) t := by
  obtain ⟨hp,hq,hr⟩ := I.exact_bloch k t
  obtain ⟨jp,jq,jr⟩ := J.exact_bloch k t
  convert ((hp.mul jp).add (hq.mul jq)).add (hr.mul jr) using 1
  ring

theorem mixed_bloch_dot_conserved {M N : ℝ → ℝ} {T U : ℝ}
    (I : RigidityBlochInvariant M T) (J : RigidityBlochInvariant N U) (k b t : ℝ)
    (h : ∀ u, (I.Q u).eval k*(J.R u).eval k=(I.R u).eval k*(J.Q u).eval k) :
    (I.P t).eval k*(J.P t).eval k+(I.Q t).eval k*(J.Q t).eval k+(I.R t).eval k*(J.R t).eval k =
    (I.P b).eval k*(J.P b).eval k+(I.Q b).eval k*(J.Q b).eval k+(I.R b).eval k*(J.R b).eval k := by
  refine rigidity_global_const (fun u => (I.P u).eval k*(J.P u).eval k +
    (I.Q u).eval k*(J.Q u).eval k + (I.R u).eval k*(J.R u).eval k) ?_ t b
  intro u
  simpa only [h u, sub_self, mul_zero] using mixed_bloch_dot_derivative I J k u

theorem mixed_bloch_weighted_transport {M N : ℝ → ℝ} {T U : ℝ}
    (I : RigidityBlochInvariant M T) (J : RigidityBlochInvariant N U) (k b t a d : ℝ)
    (h : ∀ u, (I.Q u).eval k*(J.R u).eval k=(I.R u).eval k*(J.Q u).eval k)
    (hp : a*(I.P b).eval k=d*(J.P b).eval k)
    (hq : a*(I.Q b).eval k=d*(J.Q b).eval k)
    (hr : a*(I.R b).eval k=d*(J.R b).eval k) :
    a*(I.P t).eval k=d*(J.P t).eval k ∧
    a*(I.Q t).eval k=d*(J.Q t).eval k ∧
    a*(I.R t).eval k=d*(J.R t).eval k := by
  have hn : (a*(I.P t).eval k-d*(J.P t).eval k)^2+
      (a*(I.Q t).eval k-d*(J.Q t).eval k)^2+
      (a*(I.R t).eval k-d*(J.R t).eval k)^2=0 := by
    calc
      _ = a^2*(((I.P t).eval k)^2+((I.Q t).eval k)^2+((I.R t).eval k)^2)+
        d^2*(((J.P t).eval k)^2+((J.Q t).eval k)^2+((J.R t).eval k)^2)-
        2*a*d*((I.P t).eval k*(J.P t).eval k+(I.Q t).eval k*(J.Q t).eval k+(I.R t).eval k*(J.R t).eval k) := by ring
      _ = _ := by
        rw [bloch_norm_conserved I k t b,bloch_norm_conserved J k t b,mixed_bloch_dot_conserved I J k b t h]
        calc
          _ = (a*(I.P b).eval k-d*(J.P b).eval k)^2+
              (a*(I.Q b).eval k-d*(J.Q b).eval k)^2+
              (a*(I.R b).eval k-d*(J.R b).eval k)^2 := by ring
          _ = 0 := by rw [hp,hq,hr]; ring
  exact ⟨by nlinarith [sq_nonneg (a*(I.Q t).eval k-d*(J.Q t).eval k),sq_nonneg (a*(I.R t).eval k-d*(J.R t).eval k)],
    by nlinarith [sq_nonneg (a*(I.P t).eval k-d*(J.P t).eval k),sq_nonneg (a*(I.R t).eval k-d*(J.R t).eval k)],
    by nlinarith [sq_nonneg (a*(I.P t).eval k-d*(J.P t).eval k),sq_nonneg (a*(I.Q t).eval k-d*(J.Q t).eval k)]⟩

theorem mixed_bloch_projective_inverse {M N : ℝ → ℝ} {T U : ℝ}
    (I : RigidityBlochInvariant M T) (J : RigidityBlochInvariant N U) (b : ℝ)
    (hprim : PrimitiveBlochTriple (I.P b) (I.Q b) (I.R b))
    (h1 : I.P b*J.Q b=I.Q b*J.P b) (h2 : I.P b*J.R b=I.R b*J.P b)
    (h3 : ∀ t, I.Q t*J.R t=I.R t*J.Q t)
    (hm : Continuous M) (hn : Continuous N) : M=N := by
  obtain ⟨A,hp,hq,hr⟩ := primitive_projective_factor _ _ _ _ _ _ hprim h1 h2 (h3 b)
  have hA (k : ℝ) : A.eval k ≠ 0 := by
    intro hz
    have pos := J.positive_norm b k
    rw [hp,hq,hr] at pos
    simp [Polynomial.eval_mul,hz] at pos
  let G := blochGauge I A hA
  have ht (t k : ℝ) := mixed_bloch_weighted_transport I J k b t (A.eval k) 1
    (fun u => by simpa only [Polynomial.eval_mul] using congrArg (Polynomial.eval k) (h3 u))
    (by simp [hp,Polynomial.eval_mul]) (by simp [hq,Polynomial.eval_mul]) (by simp [hr,Polynomial.eval_mul])
  apply bloch_full_frame_continuous_mass_unique G J _ _ _ hm hn
  · funext t; apply Polynomial.funext; intro k
    simpa [G,blochGauge,Polynomial.eval_mul] using (ht t k).1
  · funext t; apply Polynomial.funext; intro k
    simpa [G,blochGauge,Polynomial.eval_mul] using (ht t k).2.1
  · funext t; apply Polynomial.funext; intro k
    simpa [G,blochGauge,Polynomial.eval_mul] using (ht t k).2.2

theorem global_primitive_normalization_unique {M : ℝ → ℝ} {T U V : ℝ}
    (I : RigidityBlochInvariant M T) (J : RigidityBlochInvariant M U) (K : RigidityBlochInvariant M V)
    (g h : Polynomial ℝ) (hg : g ≠ 0) (hh : h ≠ 0) (b : ℝ)
    (hj : PrimitiveBlochTriple (J.P b) (J.Q b) (J.R b))
    (hk : PrimitiveBlochTriple (K.P b) (K.Q b) (K.R b))
    (hJ : I.P b=g*J.P b ∧ I.Q b=g*J.Q b ∧ I.R b=g*J.R b)
    (hK : I.P b=h*K.P b ∧ I.Q b=h*K.Q b ∧ I.R b=h*K.R b) :
    ∃ A B : Polynomial ℝ, A*B=1 ∧ K.P=(fun t => A*J.P t) ∧
      K.Q=(fun t => A*J.Q t) ∧ K.R=(fun t => A*J.R t) := by
  obtain ⟨A,B,hab,hp,hq,hr⟩ := primitive_slice_two_factorizations _ _ _ g h _ _ _ _ _ _ hg hh
    hJ.1 hJ.2.1 hJ.2.2 hK.1 hK.2.1 hK.2.2 hj hk
  have hA := gauge_factor_necessary J K A b hp hq hr
  exact ⟨A,B,hab,gauge_polynomial_transport J K A hA b hp hq hr⟩

theorem degree_two_crossing_primitive (m v c : ℝ) (hv : v ≠ 0) :
    PrimitiveBlochTriple (Polynomial.C m*Polynomial.X) (Polynomial.C (-v/2))
      (Polynomial.X^2+Polynomial.C (c-m^2/2)) := by
  refine ⟨0,Polynomial.C (-v/2)⁻¹,0,?_⟩
  have hn : -v/2 ≠ 0 := by exact div_ne_zero (neg_ne_zero.mpr hv) (by norm_num)
  simp only [zero_mul,zero_add,add_zero,← map_mul,inv_mul_cancel₀ hn,map_one]

noncomputable def degreeTwoFrame (m v : ℝ → ℝ) (c T b : ℝ)
    (hm : ∀ t, HasDerivAt m (v t) t) (hv : ∀ t, HasDerivAt v (4*c*m t-2*m t^3) t)
    (pm : Function.Periodic m T) (pv : Function.Periodic v T) (hb : m b=0) (hn : v b ≠ 0) :
    RigidityBlochInvariant m T where
  P t := Polynomial.C (m t)*Polynomial.X
  Q t := Polynomial.C (-v t/2)
  R t := Polynomial.X^2+Polynomial.C (c-m t^2/2)
  positive_norm t k := by
    simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_add,Polynomial.eval_pow]
    have he := degree_two_spectral_polynomial m v c b t k hm hv hb
    rw [add_sub_assoc] at he
    rw [he]
    exact degree_two_spectral_positive c (v b) k hn
  periodic_P t := by
    change Polynomial.C (m (t+T))*Polynomial.X = Polynomial.C (m t)*Polynomial.X
    rw [pm t]
  periodic_Q t := by
    change Polynomial.C (-v (t+T)/2) = Polynomial.C (-v t/2)
    rw [pv t]
  periodic_R t := by
    change Polynomial.X^2+Polynomial.C (c-m (t+T)^2/2) = Polynomial.X^2+Polynomial.C (c-m t^2/2)
    rw [pm t]
  exact_bloch k t := by
    simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_add,Polynomial.eval_pow]
    constructor
    · convert (hm t).mul_const k using 1 ; ring
    constructor
    · convert (hv t).neg.div_const 2 using 1 ; ring
    · convert (hasDerivAt_const t (k^2)).add ((hasDerivAt_const t c).sub (((hm t).pow 2).div_const 2)) using 1 ; ring

theorem degree_two_frame_global_primitive (m v : ℝ → ℝ) (c T b : ℝ)
    (hm : ∀ t, HasDerivAt m (v t) t) (hv : ∀ t, HasDerivAt v (4*c*m t-2*m t^3) t)
    (pm : Function.Periodic m T) (pv : Function.Periodic v T) (hb : m b=0) (hn : v b ≠ 0) (t : ℝ) :
    let I := degreeTwoFrame m v c T b hm hv pm pv hb hn
    PrimitiveBlochTriple (I.P t) (I.Q t) (I.R t) := by
  dsimp only
  apply (bloch_global_primitive_iff (degreeTwoFrame m v c T b hm hv pm pv hb hn) b t).mp
  exact degree_two_crossing_primitive (m b) (v b) c hn

/-! R98: spectral identification from finite observations and mixed-frame
inverse rigidity without a prescribed common mass. -/

theorem mixed_bloch_equal_spectrum_inverse {M N : ℝ → ℝ} {T U : ℝ}
    (I : RigidityBlochInvariant M T) (J : RigidityBlochInvariant N U) (b : ℝ)
    (hp : PrimitiveBlochTriple (I.P b) (I.Q b) (I.R b))
    (h1 : I.P b*J.Q b=I.Q b*J.P b) (h2 : I.P b*J.R b=I.R b*J.P b)
    (h3 : ∀ t, I.Q t*J.R t=I.R t*J.Q t)
    (hs : J.P b^2+J.Q b^2+J.R b^2=I.P b^2+I.Q b^2+I.R b^2)
    (hm : Continuous M) (hn : Continuous N) :
    M=N ∧ ∃ A : Polynomial ℝ, (A=1 ∨ A= -1) ∧
      J.P=(fun t => A*I.P t) ∧ J.Q=(fun t => A*I.Q t) ∧ J.R=(fun t => A*I.R t) := by
  have h := mixed_bloch_projective_inverse I J b hp h1 h2 h3 hm hn
  subst N
  exact ⟨rfl, primitive_equal_spectrum_sign I J b hp h1 h2 (h3 b) hs⟩

theorem degree_two_two_frequency_inverse (c d e f x y : ℝ) (hxy : x^2 ≠ y^2)
    (hx : (x^2+c)^2+d^2/4=(x^2+e)^2+f^2/4)
    (hy : (y^2+c)^2+d^2/4=(y^2+e)^2+f^2/4) : c=e ∧ d^2=f^2 := by
  have h : (x^2-y^2)*(c-e)=0 := by linear_combination (hx-hy)/2
  have hc : c=e := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hxy))
  subst e
  exact ⟨rfl, by nlinarith⟩

theorem degree_two_frequency_reconstruction (c d x y Sx Sy : ℝ) (hxy : x^2 ≠ y^2)
    (hx : Sx=(x^2+c)^2+d^2/4) (hy : Sy=(y^2+c)^2+d^2/4) :
    c=(Sx-Sy-x^4+y^4)/(2*(x^2-y^2)) ∧ d^2=4*(Sx-(x^2+c)^2) := by
  constructor
  · apply (eq_div_iff (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hxy))).2
    rw [hx,hy]
    ring
  · rw [hx]
    ring

theorem degree_two_crossing_speed_identified (c d e f x y : ℝ) (hxy : x^2 ≠ y^2)
    (hx : (x^2+c)^2+d^2/4=(x^2+e)^2+f^2/4)
    (hy : (y^2+c)^2+d^2/4=(y^2+e)^2+f^2/4) : c=e ∧ (d=f ∨ d= -f) := by
  obtain ⟨hc,hd⟩ := degree_two_two_frequency_inverse c d e f x y hxy hx hy
  have hh : (d-f)*(d+f)=0 := by linear_combination hd
  refine ⟨hc,?_⟩
  rcases mul_eq_zero.mp hh with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (by linarith)

theorem degree_two_turning_amplitude_identified (c d m : ℝ) (hd : d ≠ 0)
    (h : 0=d^2+4*c*m^2-m^4) : m^2=2*c+Real.sqrt (4*c^2+d^2) := by
  have hs : 0 ≤ 4*c^2+d^2 := by positivity
  have he := Real.sq_sqrt hs
  have hp : 0 < Real.sqrt (4*c^2+d^2) := Real.sqrt_pos.2 (by positivity)
  have hgt : 2*c < Real.sqrt (4*c^2+d^2) := by
    by_contra! hh
    have hmul := mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 2*c+Real.sqrt (4*c^2+d^2) by linarith)
    nlinarith [sq_pos_of_ne_zero hd]
  have hf : (m^2-2*c-Real.sqrt (4*c^2+d^2))*(m^2-2*c+Real.sqrt (4*c^2+d^2))=0 := by
    nlinarith
  have hn : m^2-2*c+Real.sqrt (4*c^2+d^2) ≠ 0 := by nlinarith [sq_nonneg m]
  have hz := (mul_eq_zero.mp hf).resolve_right hn
  linarith

/-! R99: global nonlinear inverse uniqueness in the degree-two sector. -/

theorem degree_two_uniform_square_bound (m v : ℝ → ℝ) (c b : ℝ)
    (hm : ∀ t, HasDerivAt m (v t) t) (hv : ∀ t, HasDerivAt v (4*c*m t-2*m t^3) t)
    (hb : m b=0) (t : ℝ) : m t^2 ≤ 1+v b^2+16*c^2 := by
  have he := degree_two_boundary_energy m v c b t hm hv hb
  nlinarith [sq_nonneg (v t), sq_nonneg (m t^2-4*c), sq_nonneg (m t^2-1)]

theorem degree_two_difference_energy (m v n w : ℝ → ℝ) (c t : ℝ)
    (hm : HasDerivAt m (v t) t) (hn : HasDerivAt n (w t) t)
    (hv : HasDerivAt v (4*c*m t-2*m t^3) t)
    (hw : HasDerivAt w (4*c*n t-2*n t^3) t) :
    HasDerivAt (fun u => (m u-n u)^2+(v u-w u)^2)
      (2*(m t-n t)*(v t-w t)*(1+4*c-2*(m t^2+m t*n t+n t^2))) t := by
  have h := ((hm.sub hn).pow 2).add ((hv.sub hw).pow 2)
  change HasDerivAt (fun u => (m u-n u)^2+(v u-w u)^2) _ t at h
  convert h using 1
  simp only [Pi.sub_apply, Nat.reduceSub, pow_one]
  ring

theorem degree_two_difference_bound (m n v w c B : ℝ)
    (hm : m^2 ≤ B) (hn : n^2 ≤ B) :
    |2*(m-n)*(v-w)*(1+4*c-2*(m^2+m*n+n^2))| ≤
      (1+4*|c|+6*B)*((m-n)^2+(v-w)^2) := by
  have hB : 0 ≤ B := le_trans (sq_nonneg m) hm
  have hs : 0 ≤ m^2+m*n+n^2 := by nlinarith [sq_nonneg (m+n)]
  have ht : m^2+m*n+n^2 ≤ 3*B := by nlinarith [sq_nonneg (m-n)]
  have hc : |1+4*c-2*(m^2+m*n+n^2)| ≤ 1+4*|c|+6*B := by
    apply abs_le.mpr
    constructor
    · linarith [le_abs_self c, neg_abs_le c]
    · linarith [le_abs_self c, neg_abs_le c]
  have hp : |2*(m-n)*(v-w)| ≤ (m-n)^2+(v-w)^2 := by
    apply abs_le.mpr
    constructor
    · nlinarith [sq_nonneg ((m-n)+(v-w))]
    · nlinarith [sq_nonneg ((m-n)+(v-w)), sq_nonneg ((m-n)-(v-w))]
  rw [abs_mul]
  calc
    _ ≤ ((m-n)^2+(v-w)^2)*(1+4*|c|+6*B) :=
      mul_le_mul hp hc (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem degree_two_global_ivp_unique (m v n w : ℝ → ℝ) (c b : ℝ)
    (hm : ∀ t, HasDerivAt m (v t) t) (hn : ∀ t, HasDerivAt n (w t) t)
    (hv : ∀ t, HasDerivAt v (4*c*m t-2*m t^3) t)
    (hw : ∀ t, HasDerivAt w (4*c*n t-2*n t^3) t)
    (hmb : m b=0) (hnb : n b=0) (hvb : v b=w b) : m=n ∧ v=w := by
  let B := 1+v b^2+16*c^2
  have he := bloch_energy_zero_transport
    (fun t => (m t-n t)^2+(v t-w t)^2)
    (fun t => 2*(m t-n t)*(v t-w t)*(1+4*c-2*(m t^2+m t*n t+n t^2)))
    (1+4*|c|+6*B) b (fun t => by positivity)
    (fun t => degree_two_difference_energy m v n w c t (hm t) (hn t) (hv t) (hw t))
    (fun t => degree_two_difference_bound (m t) (n t) (v t) (w t) c B
      (degree_two_uniform_square_bound m v c b hm hv hmb t)
      (by dsimp [B]; rw [hvb]; exact degree_two_uniform_square_bound n w c b hn hw hnb t))
    (by simp [hmb,hnb,hvb])
  constructor
  · funext t
    have hz : (m t-n t)^2 = 0 := le_antisymm (by linarith [he t, sq_nonneg (v t-w t)]) (sq_nonneg _)
    have hh := mul_eq_zero.mp (by simpa only [pow_two] using hz : (m t-n t)*(m t-n t)=0)
    exact sub_eq_zero.mp (hh.elim id id)
  · funext t
    have hz : (v t-w t)^2 = 0 := le_antisymm (by linarith [he t, sq_nonneg (m t-n t)]) (sq_nonneg _)
    have hh := mul_eq_zero.mp (by simpa only [pow_two] using hz : (v t-w t)*(v t-w t)=0)
    exact sub_eq_zero.mp (hh.elim id id)

theorem degree_two_spectral_global_inverse (m v n w : ℝ → ℝ) (c e b x y : ℝ)
    (hm : ∀ t, HasDerivAt m (v t) t) (hn : ∀ t, HasDerivAt n (w t) t)
    (hv : ∀ t, HasDerivAt v (4*c*m t-2*m t^3) t)
    (hw : ∀ t, HasDerivAt w (4*e*n t-2*n t^3) t)
    (hmb : m b=0) (hnb : n b=0) (hxy : x^2 ≠ y^2)
    (hx : (x^2+c)^2+v b^2/4=(x^2+e)^2+w b^2/4)
    (hy : (y^2+c)^2+v b^2/4=(y^2+e)^2+w b^2/4) :
    c=e ∧ ((m=n ∧ v=w) ∨ (m=(fun t => -n t) ∧ v=(fun t => -w t))) := by
  obtain ⟨hc,hd⟩ := degree_two_crossing_speed_identified c (v b) e (w b) x y hxy hx hy
  subst e
  refine ⟨rfl,?_⟩
  rcases hd with hd | hd
  · exact Or.inl (degree_two_global_ivp_unique m v n w c b hm hn hv hw hmb hnb hd)
  · apply Or.inr
    apply degree_two_global_ivp_unique m v (fun t => -n t) (fun t => -w t) c b hm
      (fun t => (hn t).neg) hv
    · intro t
      convert (hw t).neg using 1
      ring
    · exact hmb
    · simp [hnb]
    · exact hd

/-! R102: phase-independent inverse rigidity and fourth-order spectral obstructions. -/

theorem degree_two_phase_inverse (m v n w : ℝ → ℝ) (c e b a x y : ℝ)
    (hm : ∀ t, HasDerivAt m (v t) t) (hn : ∀ t, HasDerivAt n (w t) t)
    (hv : ∀ t, HasDerivAt v (4*c*m t-2*m t^3) t)
    (hw : ∀ t, HasDerivAt w (4*e*n t-2*n t^3) t)
    (hb : m b=0) (ha : n a=0) (hxy : x^2 ≠ y^2)
    (hx : (x^2+c)^2+v b^2/4=(x^2+e)^2+w a^2/4)
    (hy : (y^2+c)^2+v b^2/4=(y^2+e)^2+w a^2/4) :
    c=e ∧ ((∀ t, m (t+b)=n (t+a) ∧ v (t+b)=w (t+a)) ∨
      (∀ t, m (t+b)= -n (t+a) ∧ v (t+b)= -w (t+a))) := by
  have h := degree_two_spectral_global_inverse
    (fun t => m (t+b)) (fun t => v (t+b)) (fun t => n (t+a)) (fun t => w (t+a)) c e 0 x y
    (fun t => by
      have hs : HasDerivAt (fun u : ℝ => u+b) 1 t :=
        (hasDerivAt_id t).add_const b
      simpa only [Function.comp_def, mul_one] using (hm (t+b)).comp t hs)
    (fun t => by
      have hs : HasDerivAt (fun u : ℝ => u+a) 1 t :=
        (hasDerivAt_id t).add_const a
      simpa only [Function.comp_def, mul_one] using (hn (t+a)).comp t hs)
    (fun t => by
      have hs : HasDerivAt (fun u : ℝ => u+b) 1 t :=
        (hasDerivAt_id t).add_const b
      simpa only [Function.comp_def, mul_one] using (hv (t+b)).comp t hs)
    (fun t => by
      have hs : HasDerivAt (fun u : ℝ => u+a) 1 t :=
        (hasDerivAt_id t).add_const a
      simpa only [Function.comp_def, mul_one] using (hw (t+a)).comp t hs)
    (by simpa using hb) (by simpa using ha) hxy (by simpa using hx) (by simpa using hy)
  refine ⟨h.1,?_⟩
  rcases h.2 with ⟨hp,hq⟩ | ⟨hp,hq⟩
  · exact Or.inl (fun t => ⟨congrFun hp t,congrFun hq t⟩)
  · exact Or.inr (fun t => ⟨congrFun hp t,congrFun hq t⟩)

theorem fourth_crossing_jet_reconstruction (v w j c d p q r : ℝ)
    (hp : fourthP 0 w c=p) (hq : fourthQ 0 v j c=q)
    (hr : fourthR 0 v w c d=r) :
    w= -4*p ∧ j=8*q+4*c*v ∧ v^2=8*(d-r) := by
  unfold fourthP at hp
  unfold fourthQ at hq
  unfold fourthR at hr
  exact ⟨by linarith,by linarith,by linarith⟩

theorem fourth_crossing_positive_example (k : ℝ) :
    (k^4+7/8)^2 ≤ (-k/4)^2+(-k^2/2)^2+(k^4+7/8)^2 := by
  nlinarith [sq_nonneg (k/4),sq_nonneg (k^2/2)]

theorem fourth_crossing_positive_isospectral_jets (k : ℝ) :
    let S := fun w : ℝ => (fourthP 0 w 0*k)^2+
      (-1/2*k^2+fourthQ 0 1 0 0)^2+(k^4+fourthR 0 1 w 0 1)^2
    S 1=S (-1) ∧ 0<S 1 := by
  dsimp
  unfold fourthP fourthQ fourthR
  constructor
  · ring
  · have h : 0 < k^4+7/8 := by nlinarith [sq_nonneg (k^2)]
    have hs := sq_pos_of_pos h
    nlinarith [sq_nonneg (k/4),sq_nonneg (k^2/2)]

theorem fourth_crossing_spectral_jet_constraint (v w j c d A B : ℝ)
    (ha : fourthA 0 v w j c d=A) (hb : fourthB 0 v w j c d=B) :
    w^2=16*A-4*c*v^2+2*v*j-32*c*d ∧
    (j-4*c*v)^2+(8*d-v^2)^2=64*B := by
  rw [fourth_crossing_A] at ha
  rw [fourth_crossing_B] at hb
  exact ⟨by linarith,by nlinarith⟩

theorem fourth_crossing_speed_bound (v w j c d : ℝ) :
    v^2 ≤ 8*d+8*Real.sqrt (fourthB 0 v w j c d) := by
  have hb := fourth_B_nonnegative 0 v w j c d
  have hs := Real.sq_sqrt hb
  have hn := Real.sqrt_nonneg (fourthB 0 v w j c d)
  have he : (Real.sqrt (fourthB 0 v w j c d))^2 =
      (-c*v/2+j/8)^2+(d-v^2/8)^2 :=
    hs.trans (fourth_crossing_B v w j c d)
  by_contra! h
  have hp : 0 < v^2/8-d-Real.sqrt (fourthB 0 v w j c d) := by linarith
  have hq : 0 < v^2/8-d+Real.sqrt (fourthB 0 v w j c d) := by linarith
  have hprod := mul_pos hp hq
  have hdiff : 0 < (d-v^2/8)^2-(Real.sqrt (fourthB 0 v w j c d))^2 := by
    calc
      0 < (v^2/8-d-Real.sqrt (fourthB 0 v w j c d))*
          (v^2/8-d+Real.sqrt (fourthB 0 v w j c d)) := hprod
      _ = _ := by ring
  rw [he] at hdiff
  linarith [sq_nonneg (-c*v/2+j/8)]


-- R105: exact crossing fibre and spectral obstruction to quadratic reduction.
theorem fourth_crossing_fibre_iff (v w j c d A B : ℝ) :
    (fourthA 0 v w j c d=A ∧ fourthB 0 v w j c d=B) ↔
    (w^2=16*A-4*c*v^2+2*v*j-32*c*d ∧
      (j-4*c*v)^2+(8*d-v^2)^2=64*B) := by
  constructor
  · rintro ⟨ha,hb⟩
    exact fourth_crossing_spectral_jet_constraint v w j c d A B ha hb
  · rintro ⟨ha,hb⟩
    rw [fourth_crossing_A, fourth_crossing_B]
    exact ⟨by linarith, by nlinarith⟩

theorem fourth_crossing_fibre_parameterization (v q r c d A B : ℝ)
    (hr : r=d-v^2/8) (hb : q^2+r^2=B)
    (ha : 0 ≤ A+v*q-2*c*r) :
    ∃ w j : ℝ, fourthA 0 v w j c d=A ∧ fourthB 0 v w j c d=B := by
  refine ⟨4*Real.sqrt (A+v*q-2*c*r),8*q+4*c*v,?_⟩
  have hs := Real.sq_sqrt ha
  rw [fourth_crossing_A, fourth_crossing_B]
  constructor
  · calc
      _ = (Real.sqrt (A+v*q-2*c*r))^2-v*q+2*c*(d-v^2/8) := by ring
      _ = A := by rw [hs, ← hr]; ring
  · calc
      _ = q^2+(d-v^2/8)^2 := by ring
      _ = B := by rw [← hr]; exact hb

theorem fourth_crossing_fibre_fixed_speed (v w j u l c d : ℝ)
    (ha : fourthA 0 v w j c d=fourthA 0 v u l c d)
    (hb : fourthB 0 v w j c d=fourthB 0 v u l c d) :
    (j=l ∧ w^2=u^2) ∨ (j+l=8*c*v ∧ w^2-u^2=2*v*(j-l)) := by
  rw [fourth_crossing_A, fourth_crossing_A] at ha
  rw [fourth_crossing_B, fourth_crossing_B] at hb
  have hz : (j-l)*(j+l-8*c*v)=0 := by nlinarith
  rcases mul_eq_zero.mp hz with h | h
  · left
    have hj : j=l := by linarith
    exact ⟨hj,by rw [hj] at ha; linarith⟩
  · right
    exact ⟨by linarith,by linarith⟩

theorem fourth_quadratic_reduction_coefficients (c d A B e f H : ℝ)
    (h6 : 2*c=2*(e+f)) (h4 : c^2+2*d=e^2+4*e*f+H)
    (h2 : A=2*e*H+2*e^2*f) (h0 : B=e^2*H) :
    A=4*e*d+2*e*c^2-6*e^2*c+4*e^3 ∧
    B=e^2*(c^2+2*d+3*e^2-4*e*c) := by
  have hf : f=c-e := by linarith
  rw [hf] at h4 h2
  have hh : H=c^2+2*d+3*e^2-4*e*c := by linarith
  rw [hh] at h2 h0
  constructor
  · calc
      A = _ := h2
      _ = _ := by ring
  · exact h0

theorem fourth_quadratic_reduction_discriminant (c d A B e f H : ℝ)
    (h6 : 2*c=2*(e+f)) (h4 : c^2+2*d=e^2+4*e*f+H)
    (h2 : A=2*e*H+2*e^2*f) (h0 : B=e^2*H) :
    4*e^3-6*c*e^2+2*(c^2+2*d)*e-A=0 ∧
    3*e^4-4*c*e^3+(c^2+2*d)*e^2-B=0 := by
  obtain ⟨ha,hb⟩ := fourth_quadratic_reduction_coefficients c d A B e f H h6 h4 h2 h0
  rw [ha,hb]
  constructor <;> ring

theorem fourth_positive_reduction_obstruction (c d A B e f H : ℝ)
    (hp : ∀ k : ℝ, 0 < (k^2+e)^2*(k^4+2*f*k^2+H))
    (h6 : 2*c=2*(e+f)) (h4 : c^2+2*d=e^2+4*e*f+H)
    (h2 : A=2*e*H+2*e^2*f) (h0 : B=e^2*H)
    (hc : c ≤ 0) (hd : 0 ≤ d) : 0 < A := by
  have he := fourth_positive_excludes_real_factor e f H hp
  have ⟨ha,_⟩ := fourth_quadratic_reduction_coefficients c d A B e f H h6 h4 h2 h0
  rw [ha]
  have h1 : 0 ≤ 4*e*d := mul_nonneg (by linarith) hd
  have h2' : 0 ≤ 2*e*c^2 := mul_nonneg (by linarith) (sq_nonneg c)
  have h3 : 0 ≤ -(6*e^2*c) := neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) hc)
  have h4' : 0 < 4*e^3 := by positivity
  linarith

-- R106: exact crossing fibre, reduction converse, and quantitative obstruction.
theorem fourth_crossing_fibre_coordinates (v w j c d : ℝ) :
    fourthA 0 v w j c d = w^2/16-v*(-c*v/2+j/8)+2*c*(d-v^2/8) := by
  rw [fourth_crossing_A]
  ring

theorem fourth_crossing_fibre_exact (v c d A B : ℝ) :
    (∃ w j : ℝ, fourthA 0 v w j c d=A ∧ fourthB 0 v w j c d=B) ↔
    ∃ q : ℝ, q^2+(d-v^2/8)^2=B ∧ 0 ≤ A+v*q-2*c*(d-v^2/8) := by
  constructor
  · rintro ⟨w,j,ha,hb⟩
    refine ⟨-c*v/2+j/8,?_,?_⟩
    · exact (fourth_crossing_B v w j c d).symm.trans hb
    · rw [fourth_crossing_fibre_coordinates] at ha
      linarith [sq_nonneg w]
  · rintro ⟨q,hb,ha⟩
    exact fourth_crossing_fibre_parameterization v q (d-v^2/8) c d A B rfl hb ha

theorem fourth_crossing_reduction_jet (v w j c e D : ℝ)
    (hw : w=0) (hj : j=4*c*v) (hD : D=v^2) (k : ℝ) :
    (fourthP 0 w (c+e)*k)^2+(-v/2*k^2+fourthQ 0 v j (c+e))^2+
      (k^4+(c+e)*k^2+fourthR 0 v w (c+e) (c*e+D/8))^2 =
      (k^2+e)^2*((k^2+c)^2+v^2/4) := by
  rw [hw,hj,hD]
  unfold fourthP fourthQ fourthR
  ring

theorem fourth_quadratic_reduction_converse (c d A B e : ℝ)
    (ha : A=4*e*d+2*e*c^2-6*e^2*c+4*e^3)
    (hb : B=e^2*(c^2+2*d+3*e^2-4*e*c)) (k : ℝ) :
    k^8+2*c*k^6+(c^2+2*d)*k^4+A*k^2+B =
    (k^2+e)^2*(k^4+2*(c-e)*k^2+(c^2+2*d+3*e^2-4*e*c)) := by
  rw [ha,hb]
  ring

theorem fourth_reduction_positive_parameter_bound (d A e : ℝ)
    (he : 0 < e) (ha : A=4*e*d+4*e^3) :
    4*e*d < A := by
  have h : 0 < 4*e^3 := by positivity
  linarith

theorem fourth_example_no_positive_quadratic_factor (e : ℝ) (he : 0 < e) :
    ¬ (1/16=4*e+4*e^3 ∧ 49/64=e^2*(2+3*e^2)) := by
  rintro ⟨ha,hb⟩
  have h := fourth_reduction_positive_parameter_bound 1 (1/16) e he (by simpa using ha)
  have hsmall : e < 1/64 := by linarith
  have h1 : e^2 < 1/4096 := by nlinarith [mul_pos (sub_pos.mpr hsmall) (show 0 < 1/64+e by positivity)]
  have h2 : e^4 < 1/16777216 := by
    nlinarith [mul_pos (sub_pos.mpr h1) (show 0 < 1/4096+e^2 by positivity)]
  nlinarith

theorem fourth_positive_example_no_quadratic_reduction (e f H : ℝ)
    (hp : ∀ k : ℝ, 0 < (k^2+e)^2*(k^4+2*f*k^2+H))
    (h6 : 0=2*(e+f)) (h4 : 2=e^2+4*e*f+H)
    (h2 : 1/16=2*e*H+2*e^2*f) (h0 : 49/64=e^2*H) : False := by
  have he := fourth_positive_excludes_real_factor e f H hp
  have ⟨ha,hb⟩ := fourth_quadratic_reduction_coefficients 0 1 (1/16) (49/64) e f H
    (by simpa using h6) (by simpa using h4) h2 h0
  apply fourth_example_no_positive_quadratic_factor e he
  constructor
  · calc
      1/16 = _ := ha
      _ = _ := by ring
  · calc
      49/64 = _ := hb
      _ = _ := by ring

theorem fourth_example_positive_spectral_obstruction (k : ℝ) :
    0 < k^8+2*k^4+k^2/16+49/64 := by
  nlinarith [sq_nonneg (k^4),sq_nonneg (k^2),sq_nonneg k]

-- R107: coercive spectral levels, dynamical spectral fibres and general reduction.
theorem fourth_level_norm (m v w j c d k : ℝ) :
    (m*k^3+fourthP m w c*k)^2+(-v/2*k^2+fourthQ m v j c)^2+
      (k^4+(c-m^2/2)*k^2+fourthR m v w c d)^2 =
    k^8+2*c*k^6+(c^2+2*d)*k^4+fourthA m v w j c d*k^2+fourthB m v w j c d := by
  simpa only [fourthA, fourthB, add_assoc] using fourth_norm_expansion m v w j c d k

theorem fourth_level_mass_bound (m v w j c d : ℝ) :
    36*m^2 ≤ 2*(256+128*c+16*(c^2+2*d)+4*fourthA m v w j c d+fourthB m v w j c d)+
      8*(1+2*c+(c^2+2*d)+fourthA m v w j c d+fourthB m v w j c d) := by
  have h1 := fourth_level_norm m v w j c d 1
  have h2 := fourth_level_norm m v w j c d 2
  norm_num at h1 h2
  nlinarith [sq_nonneg (-v/2+fourthQ m v j c),
    sq_nonneg (1+(c-m^2/2)+fourthR m v w c d),
    sq_nonneg (-v/2*4+fourthQ m v j c),
    sq_nonneg (16+(c-m^2/2)*4+fourthR m v w c d),
    sq_nonneg ((m*8+fourthP m w c*2)+2*(m+fourthP m w c))]

theorem fourth_level_velocity_bound (m v w j c d : ℝ) :
    v^2 ≤ 8*(1+2*c+(c^2+2*d)+fourthA m v w j c d+2*fourthB m v w j c d) := by
  have h1 := fourth_level_norm m v w j c d 1
  norm_num at h1
  unfold fourthB at *
  nlinarith [sq_nonneg (m+fourthP m w c),
    sq_nonneg (1+(c-m^2/2)+fourthR m v w c d),
    sq_nonneg (fourthR m v w c d), sq_nonneg (-v/2+2*fourthQ m v j c)]

theorem fourth_level_jet_coordinates (m v w j c : ℝ) :
    w=4*c*m-2*m^3-4*fourthP m w c ∧
    j=8*fourthQ m v j c+4*c*v-6*m^2*v := by
  unfold fourthP fourthQ
  constructor <;> ring

theorem fourth_level_auxiliary_bounds (m v w j c d : ℝ) :
    (fourthP m w c)^2 ≤ 2*(1+2*c+(c^2+2*d)+fourthA m v w j c d+fourthB m v w j c d)+2*m^2 ∧
    (fourthQ m v j c)^2 ≤ fourthB m v w j c d := by
  have h := fourth_level_norm m v w j c d 1
  norm_num at h
  constructor
  · nlinarith [sq_nonneg (-v/2+fourthQ m v j c),
      sq_nonneg (1+(c-m^2/2)+fourthR m v w c d),sq_nonneg (2*m+fourthP m w c)]
  · unfold fourthB
    nlinarith [sq_nonneg (fourthR m v w c d)]

theorem fourth_example_realized_jet :
    fourthA 0 1 1 0 0 1=1/16 ∧ fourthB 0 1 1 0 0 1=49/64 := by
  rw [fourth_crossing_A, fourth_crossing_B]
  norm_num

theorem fourth_example_dynamic_spectrum (m v w j : ℝ → ℝ) (b t k : ℝ)
    (hm : ∀ t, HasDerivAt m (v t) t) (hv : ∀ t, HasDerivAt v (w t) t)
    (hw : ∀ t, HasDerivAt w (j t) t)
    (hj : ∀ t, HasDerivAt j (fourthFlow (m t) (v t) (w t) 0 1) t)
    (hmb : m b=0) (hvb : v b=1) (hwb : w b=1) (hjb : j b=0) :
    (m t*k^3+fourthP (m t) (w t) 0*k)^2+
      (-v t/2*k^2+fourthQ (m t) (v t) (j t) 0)^2+
      (k^4+(0-m t^2/2)*k^2+fourthR (m t) (v t) (w t) 0 1)^2 =
      k^8+2*k^4+k^2/16+49/64 := by
  rw [fourth_level_norm, fourth_A_global m v w j 0 1 t b hm hv hw hj,
    fourth_B_global m v w j 0 1 t b hm hv hw hj,hmb,hvb,hwb,hjb,
    fourth_example_realized_jet.1,fourth_example_realized_jet.2]
  ring

theorem fourth_spectral_fibre_two_samples (A B E F : ℝ) (x y : ℝ)
    (hxy : x^2 ≠ y^2) (hx : A*x^2+B=E*x^2+F)
    (hy : A*y^2+B=E*y^2+F) : A=E ∧ B=F := by
  have h : (A-E)*(x^2-y^2)=0 := by nlinarith
  have ha : A=E := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hxy))
  exact ⟨ha,by rw [ha] at hx; linarith⟩

theorem fourth_spectral_fibre_global (m v w j n u z l : ℝ → ℝ) (c d b a : ℝ)
    (hm : ∀ t, HasDerivAt m (v t) t) (hv : ∀ t, HasDerivAt v (w t) t)
    (hw : ∀ t, HasDerivAt w (j t) t)
    (hj : ∀ t, HasDerivAt j (fourthFlow (m t) (v t) (w t) c d) t)
    (hn : ∀ t, HasDerivAt n (u t) t) (hu : ∀ t, HasDerivAt u (z t) t)
    (hz : ∀ t, HasDerivAt z (l t) t)
    (hl : ∀ t, HasDerivAt l (fourthFlow (n t) (u t) (z t) c d) t)
    (ha : fourthA (m b) (v b) (w b) (j b) c d=fourthA (n a) (u a) (z a) (l a) c d)
    (hb : fourthB (m b) (v b) (w b) (j b) c d=fourthB (n a) (u a) (z a) (l a) c d) :
    ∀ t s, fourthA (m t) (v t) (w t) (j t) c d=fourthA (n s) (u s) (z s) (l s) c d ∧
      fourthB (m t) (v t) (w t) (j t) c d=fourthB (n s) (u s) (z s) (l s) c d := by
  intro t s
  rw [fourth_A_global m v w j c d t b hm hv hw hj,
    fourth_B_global m v w j c d t b hm hv hw hj,
    fourth_A_global n u z l c d s a hn hu hz hl,
    fourth_B_global n u z l c d s a hn hu hz hl]
  exact ⟨ha,hb⟩

theorem bloch_general_reduction_obstruction {M : ℝ → ℝ} {T : ℝ}
    (I : RigidityBlochInvariant M T) (b : ℝ) (g : Polynomial ℝ)
    (h : ¬ g^2 ∣ I.P b^2+I.Q b^2+I.R b^2) :
    ∀ t, ¬ (g ∣ I.P t ∧ g ∣ I.Q t ∧ g ∣ I.R t) := by
  intro t ht
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩ := ht
  exact h (bloch_common_factor_spectrum_bound I b t g x y z hx hy hz)

theorem bloch_general_reduction_degree_obstruction {M : ℝ → ℝ} {T : ℝ}
    (I : RigidityBlochInvariant M T) (b : ℝ) (g : Polynomial ℝ)
    (h : (I.P b^2+I.Q b^2+I.R b^2).natDegree < 2*g.natDegree) :
    ∀ t, ¬ (g ∣ I.P t ∧ g ∣ I.Q t ∧ g ∣ I.R t) := by
  intro t ht
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩ := ht
  exact (not_lt_of_ge (bloch_common_factor_degree_bound I b t g x y z hx hy hz)) h

-- R108: coercive full jets, explicit crossing criterion, primitive example.
theorem fourth_crossing_fibre_closed (v c d A B : ℝ) :
    (∃ w j : ℝ, fourthA 0 v w j c d=A ∧ fourthB 0 v w j c d=B) ↔
    0 ≤ B-(d-v^2/8)^2 ∧
      0 ≤ A+|v| * Real.sqrt (B-(d-v^2/8)^2)-2*c*(d-v^2/8) := by
  rw [fourth_crossing_fibre_exact]
  constructor
  · rintro ⟨q,hq,ha⟩
    have h : 0 ≤ B-(d-v^2/8)^2 := by nlinarith [sq_nonneg q]
    have hs : Real.sqrt (B-(d-v^2/8)^2)=|q| := by
      rw [show B-(d-v^2/8)^2=q^2 by linarith, Real.sqrt_sq_eq_abs]
    refine ⟨h,?_⟩
    rw [hs, ← abs_mul]
    linarith [le_abs_self (v*q)]
  · rintro ⟨h,ha⟩
    let s := Real.sqrt (B-(d-v^2/8)^2)
    have hs : s^2=B-(d-v^2/8)^2 := Real.sq_sqrt h
    by_cases hv : 0 ≤ v
    · refine ⟨s,by linarith,?_⟩
      simpa only [abs_of_nonneg hv, s] using ha
    · refine ⟨-s,by nlinarith,?_⟩
      rw [abs_of_neg (lt_of_not_ge hv)] at ha
      change 0 ≤ A+(-v)*s-2*c*(d-v^2/8) at ha
      linarith

set_option maxHeartbeats 4000000 in
theorem fourth_jet_abs_bound (m v w j c H : ℝ)
    (hm : |m| ≤ H) (hv : |v| ≤ H)
    (hp : |fourthP m w c| ≤ H) (hq : |fourthQ m v j c| ≤ H) :
    |w| ≤ 4*|c| * H+2*H^3+4*H ∧
    |j| ≤ 8*H+4*|c| * H+6*H^3 := by
  have hH := le_trans (abs_nonneg m) hm
  have hm2 : |m| ^ 2 ≤ H^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ H+|m| by positivity)]
  have hm3 : |m| ^ 3 ≤ H^3 := by
    calc
      |m| ^ 3 = |m| ^ 2*|m| := by ring
      _ ≤ H^2*H := mul_le_mul hm2 hm (abs_nonneg _) (sq_nonneg _)
      _ = H^3 := by ring
  have hmv : |m| ^ 2*|v| ≤ H^3 := by
    calc
      _ ≤ H^2*H := mul_le_mul hm2 hv (abs_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  obtain ⟨hw,hj⟩ := fourth_level_jet_coordinates m v w j c
  constructor
  · calc
      |w| = |4*c*m-2*m^3-4*fourthP m w c| := congrArg abs hw
      _ ≤ |4*c*m-2*m^3| + |4*fourthP m w c| := abs_sub _ _
      _ ≤ |4*c*m| + |2*m^3| + |4*fourthP m w c| := add_le_add (abs_sub (4*c*m) (2*m^3)) (le_refl |4*fourthP m w c|)
      _ ≤ _ := by
        simp only [abs_mul, abs_pow, abs_of_nonneg (show (0:ℝ) ≤ 4 by norm_num), abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
        nlinarith [mul_le_mul_of_nonneg_left hm (abs_nonneg c)]
  · calc
      |j| = |8*fourthQ m v j c+4*c*v-6*m^2*v| := congrArg abs hj
      _ ≤ |8*fourthQ m v j c+4*c*v| + |6*m^2*v| := abs_sub _ _
      _ ≤ |8*fourthQ m v j c| + |4*c*v| + |6*m^2*v| := add_le_add (abs_add_le (8*fourthQ m v j c) (4*c*v)) (le_refl |6*m^2*v|)
      _ ≤ _ := by
        simp only [abs_mul, abs_pow, abs_of_nonneg (show (0:ℝ) ≤ 8 by norm_num), abs_of_nonneg (show (0:ℝ) ≤ 4 by norm_num), abs_of_nonneg (show (0:ℝ) ≤ 6 by norm_num)]
        nlinarith [mul_le_mul_of_nonneg_left hv (abs_nonneg c)]

theorem fourth_square_to_abs_bound (x H : ℝ) (h : x^2 ≤ H) : |x| ≤ 1+|H| := by
  have hs : |x| ^ 2=x^2 := sq_abs x
  nlinarith [sq_nonneg (|x| - 1),le_abs_self H]

set_option maxHeartbeats 4000000 in
theorem fourth_level_full_jet_bounded (c d A B : ℝ) :
    ∃ L : ℝ, ∀ m v w j : ℝ, fourthA m v w j c d=A → fourthB m v w j c d=B →
      |m| ≤ L ∧ |v| ≤ L ∧ |w| ≤ L ∧ |j| ≤ L := by
  let S := 1+2*c+(c^2+2*d)+A+B
  let U := 2*(256+128*c+16*(c^2+2*d)+4*A+B)+8*S
  let V := 8*(S+B)
  let P := 2*S+2*U
  let H := 1+|U| + |V| + |P| + |B|
  refine ⟨H+(4*|c| * H+2*H^3+4*H)+(8*H+4*|c| * H+6*H^3),?_⟩
  intro m v w j ha hb
  have hm := fourth_level_mass_bound m v w j c d
  have hv := fourth_level_velocity_bound m v w j c d
  have ⟨hp,hq⟩ := fourth_level_auxiliary_bounds m v w j c d
  rw [ha,hb] at hm hv hp
  rw [hb] at hq
  have hm' : m^2 ≤ U := by
    dsimp [U,S]
    linarith only [hm, sq_nonneg m]
  have hv' : v^2 ≤ V := by dsimp [V,S]; linarith
  have hp' : (fourthP m w c)^2 ≤ P := by
    dsimp [P,S,U] at hm' ⊢
    linarith only [hp, hm']
  have h1 : |m| ≤ H := by dsimp [H]; linarith [fourth_square_to_abs_bound m U hm',abs_nonneg V,abs_nonneg P,abs_nonneg B]
  have h2 : |v| ≤ H := by dsimp [H]; linarith [fourth_square_to_abs_bound v V hv',abs_nonneg U,abs_nonneg P,abs_nonneg B]
  have h3 : |fourthP m w c| ≤ H := by dsimp [H]; linarith [fourth_square_to_abs_bound _ P hp',abs_nonneg U,abs_nonneg V,abs_nonneg B]
  have h4 : |fourthQ m v j c| ≤ H := by dsimp [H]; linarith [fourth_square_to_abs_bound _ B hq,abs_nonneg U,abs_nonneg V,abs_nonneg P]
  obtain ⟨hw,hj⟩ := fourth_jet_abs_bound m v w j c H h1 h2 h3 h4
  have hH : 0 ≤ H := le_trans (abs_nonneg m) h1
  have hW : 0 ≤ 4*|c| * H+2*H^3+4*H := by positivity
  have hJ : 0 ≤ 8*H+4*|c| * H+6*H^3 := by positivity
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem fourth_example_primitive : PrimitiveBlochTriple
    (Polynomial.C (-1/4 : ℝ)*Polynomial.X)
    (Polynomial.C (-1/2 : ℝ)*Polynomial.X^2)
    (Polynomial.X^4+Polynomial.C (7/8 : ℝ)) := by
  refine ⟨0,Polynomial.C (16/7 : ℝ)*Polynomial.X^2,Polynomial.C (8/7 : ℝ),?_⟩
  have h : Polynomial.C (16/7 : ℝ)*Polynomial.C (-1/2 : ℝ) = -Polynomial.C (8/7 : ℝ) := by
    rw [← Polynomial.C_mul, ← Polynomial.C_neg]
    congr 1
    norm_num
  have h' : Polynomial.C (8/7 : ℝ)*Polynomial.C (7/8 : ℝ) = 1 := by
    rw [← Polynomial.C_mul]
    norm_num
  calc
    _ = (Polynomial.C (16/7 : ℝ)*Polynomial.C (-1/2 : ℝ))*Polynomial.X^4 +
        Polynomial.C (8/7 : ℝ)*Polynomial.X^4 + Polynomial.C (8/7 : ℝ)*Polynomial.C (7/8 : ℝ) := by ring
    _ = 1 := by rw [h,h']; ring

-- R112: bounded spectral trajectories and exact difference dynamics.
theorem fourth_flow_difference (m v w n u z c d : ℝ) :
    fourthFlow m v w c d-fourthFlow n u z c d =
      (m-n)*(-10*v^2-10*(m+n)*w+8*c*(m^2+m*n+n^2)-
        6*(m^4+m^3*n+m^2*n^2+m*n^3+n^4)-16*d)+
      (v-u)*(-10*n*(v+u))+(w-z)*(4*c-10*n^2) := by
  unfold fourthFlow
  ring

theorem fourth_difference_energy (m v w j n u z l : ℝ → ℝ) (c d t : ℝ)
    (hm : HasDerivAt m (v t) t) (hv : HasDerivAt v (w t) t)
    (hw : HasDerivAt w (j t) t) (hj : HasDerivAt j (fourthFlow (m t) (v t) (w t) c d) t)
    (hn : HasDerivAt n (u t) t) (hu : HasDerivAt u (z t) t)
    (hz : HasDerivAt z (l t) t) (hl : HasDerivAt l (fourthFlow (n t) (u t) (z t) c d) t) :
    HasDerivAt (fun s => (m s-n s)^2+(v s-u s)^2+(w s-z s)^2+(j s-l s)^2)
      (2*(m t-n t)*(v t-u t)+2*(v t-u t)*(w t-z t)+2*(w t-z t)*(j t-l t)+
       2*(j t-l t)*(fourthFlow (m t) (v t) (w t) c d-fourthFlow (n t) (u t) (z t) c d)) t := by
  have h := ((((hm.sub hn).pow 2).add ((hv.sub hu).pow 2)).add ((hw.sub hz).pow 2)).add ((hj.sub hl).pow 2)
  change HasDerivAt (fun s => (m s-n s)^2+(v s-u s)^2+(w s-z s)^2+(j s-l s)^2) _ t at h
  convert h using 1
  simp only [Pi.sub_apply, Nat.reduceSub, pow_one]
  ring

theorem fourth_trajectory_uniform_bound (m v w j : ℝ → ℝ) (c d b : ℝ)
    (hm : ∀ t, HasDerivAt m (v t) t) (hv : ∀ t, HasDerivAt v (w t) t)
    (hw : ∀ t, HasDerivAt w (j t) t)
    (hj : ∀ t, HasDerivAt j (fourthFlow (m t) (v t) (w t) c d) t) :
    ∃ L : ℝ, ∀ t, |m t| ≤ L ∧ |v t| ≤ L ∧ |w t| ≤ L ∧ |j t| ≤ L := by
  obtain ⟨L,hL⟩ := fourth_level_full_jet_bounded c d
    (fourthA (m b) (v b) (w b) (j b) c d) (fourthB (m b) (v b) (w b) (j b) c d)
  exact ⟨L,fun t => hL (m t) (v t) (w t) (j t)
    (fourth_A_global m v w j c d t b hm hv hw hj)
    (fourth_B_global m v w j c d t b hm hv hw hj)⟩

theorem fourth_pair_energy_bound (a b : ℝ) : |2*a*b| ≤ a^2+b^2 := by
  apply abs_le.mpr
  constructor
  · nlinarith [sq_nonneg (a+b)]
  · nlinarith [sq_nonneg (a-b)]

theorem fourth_weighted_pair_bound (a b k H : ℝ) (hk : |k| ≤ H) :
    |2*a*b*k| ≤ H*(a^2+b^2) := by
  rw [abs_mul]
  calc
    |2*a*b| * |k| ≤ (a^2+b^2)*|k| :=
      mul_le_mul_of_nonneg_right (fourth_pair_energy_bound a b) (abs_nonneg k)
    _ ≤ (a^2+b^2)*H :=
      mul_le_mul_of_nonneg_left hk (by positivity)
    _ = _ := by ring



-- R114: global uniqueness and continuation estimates.
theorem fourth_abs_sum_bound (a b A B : ℝ) (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a+b| ≤ A+B := (abs_add_le a b).trans (add_le_add ha hb)

theorem fourth_abs_product_bound (a b A B : ℝ) (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a*b| ≤ A*B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg b) ((abs_nonneg a).trans ha)

set_option maxHeartbeats 4000000 in
theorem fourth_first_coefficient_bound (m n v w c d H : ℝ) (hm : |m| ≤ H) (hn : |n| ≤ H) (hv : |v| ≤ H) (hw : |w| ≤ H) (hc : |c| ≤ H) (hd : |d| ≤ H) :
    |-10*v^2-10*(m+n)*w+8*c*(m^2+m*n+n^2)-6*(m^4+m^3*n+m^2*n^2+m*n^3+n^4)-16*d| ≤ 16*H^1+30*H^2+24*H^3+30*H^4 := by
  have h := (fourth_abs_sum_bound ((-10:ℝ)*v*v+(-10:ℝ)*m*w+(-10:ℝ)*n*w+(8:ℝ)*c*m*m+(8:ℝ)*c*m*n+(8:ℝ)*c*n*n+(-6:ℝ)*m*m*m*m+(-6:ℝ)*m*m*m*n+(-6:ℝ)*m*m*n*n+(-6:ℝ)*m*n*n*n+(-6:ℝ)*n*n*n*n) ((-16:ℝ)*d) (10*H*H+10*H*H+10*H*H+8*H*H*H+8*H*H*H+8*H*H*H+6*H*H*H*H+6*H*H*H*H+6*H*H*H*H+6*H*H*H*H+6*H*H*H*H) (16*H) (fourth_abs_sum_bound ((-10:ℝ)*v*v+(-10:ℝ)*m*w+(-10:ℝ)*n*w+(8:ℝ)*c*m*m+(8:ℝ)*c*m*n+(8:ℝ)*c*n*n+(-6:ℝ)*m*m*m*m+(-6:ℝ)*m*m*m*n+(-6:ℝ)*m*m*n*n+(-6:ℝ)*m*n*n*n) ((-6:ℝ)*n*n*n*n) (10*H*H+10*H*H+10*H*H+8*H*H*H+8*H*H*H+8*H*H*H+6*H*H*H*H+6*H*H*H*H+6*H*H*H*H+6*H*H*H*H) (6*H*H*H*H) (fourth_abs_sum_bound ((-10:ℝ)*v*v+(-10:ℝ)*m*w+(-10:ℝ)*n*w+(8:ℝ)*c*m*m+(8:ℝ)*c*m*n+(8:ℝ)*c*n*n+(-6:ℝ)*m*m*m*m+(-6:ℝ)*m*m*m*n+(-6:ℝ)*m*m*n*n) ((-6:ℝ)*m*n*n*n) (10*H*H+10*H*H+10*H*H+8*H*H*H+8*H*H*H+8*H*H*H+6*H*H*H*H+6*H*H*H*H+6*H*H*H*H) (6*H*H*H*H) (fourth_abs_sum_bound ((-10:ℝ)*v*v+(-10:ℝ)*m*w+(-10:ℝ)*n*w+(8:ℝ)*c*m*m+(8:ℝ)*c*m*n+(8:ℝ)*c*n*n+(-6:ℝ)*m*m*m*m+(-6:ℝ)*m*m*m*n) ((-6:ℝ)*m*m*n*n) (10*H*H+10*H*H+10*H*H+8*H*H*H+8*H*H*H+8*H*H*H+6*H*H*H*H+6*H*H*H*H) (6*H*H*H*H) (fourth_abs_sum_bound ((-10:ℝ)*v*v+(-10:ℝ)*m*w+(-10:ℝ)*n*w+(8:ℝ)*c*m*m+(8:ℝ)*c*m*n+(8:ℝ)*c*n*n+(-6:ℝ)*m*m*m*m) ((-6:ℝ)*m*m*m*n) (10*H*H+10*H*H+10*H*H+8*H*H*H+8*H*H*H+8*H*H*H+6*H*H*H*H) (6*H*H*H*H) (fourth_abs_sum_bound ((-10:ℝ)*v*v+(-10:ℝ)*m*w+(-10:ℝ)*n*w+(8:ℝ)*c*m*m+(8:ℝ)*c*m*n+(8:ℝ)*c*n*n) ((-6:ℝ)*m*m*m*m) (10*H*H+10*H*H+10*H*H+8*H*H*H+8*H*H*H+8*H*H*H) (6*H*H*H*H) (fourth_abs_sum_bound ((-10:ℝ)*v*v+(-10:ℝ)*m*w+(-10:ℝ)*n*w+(8:ℝ)*c*m*m+(8:ℝ)*c*m*n) ((8:ℝ)*c*n*n) (10*H*H+10*H*H+10*H*H+8*H*H*H+8*H*H*H) (8*H*H*H) (fourth_abs_sum_bound ((-10:ℝ)*v*v+(-10:ℝ)*m*w+(-10:ℝ)*n*w+(8:ℝ)*c*m*m) ((8:ℝ)*c*m*n) (10*H*H+10*H*H+10*H*H+8*H*H*H) (8*H*H*H) (fourth_abs_sum_bound ((-10:ℝ)*v*v+(-10:ℝ)*m*w+(-10:ℝ)*n*w) ((8:ℝ)*c*m*m) (10*H*H+10*H*H+10*H*H) (8*H*H*H) (fourth_abs_sum_bound ((-10:ℝ)*v*v+(-10:ℝ)*m*w) ((-10:ℝ)*n*w) (10*H*H+10*H*H) (10*H*H) (fourth_abs_sum_bound ((-10:ℝ)*v*v) ((-10:ℝ)*m*w) (10*H*H) (10*H*H) (fourth_abs_product_bound ((-10:ℝ)*v) v (10*H) H (fourth_abs_product_bound ((-10:ℝ)) v (10) H (show |(-10:ℝ)| ≤ 10 by norm_num) hv) hv) (fourth_abs_product_bound ((-10:ℝ)*m) w (10*H) H (fourth_abs_product_bound ((-10:ℝ)) m (10) H (show |(-10:ℝ)| ≤ 10 by norm_num) hm) hw)) (fourth_abs_product_bound ((-10:ℝ)*n) w (10*H) H (fourth_abs_product_bound ((-10:ℝ)) n (10) H (show |(-10:ℝ)| ≤ 10 by norm_num) hn) hw)) (fourth_abs_product_bound ((8:ℝ)*c*m) m (8*H*H) H (fourth_abs_product_bound ((8:ℝ)*c) m (8*H) H (fourth_abs_product_bound ((8:ℝ)) c (8) H (show |(8:ℝ)| ≤ 8 by norm_num) hc) hm) hm)) (fourth_abs_product_bound ((8:ℝ)*c*m) n (8*H*H) H (fourth_abs_product_bound ((8:ℝ)*c) m (8*H) H (fourth_abs_product_bound ((8:ℝ)) c (8) H (show |(8:ℝ)| ≤ 8 by norm_num) hc) hm) hn)) (fourth_abs_product_bound ((8:ℝ)*c*n) n (8*H*H) H (fourth_abs_product_bound ((8:ℝ)*c) n (8*H) H (fourth_abs_product_bound ((8:ℝ)) c (8) H (show |(8:ℝ)| ≤ 8 by norm_num) hc) hn) hn)) (fourth_abs_product_bound ((-6:ℝ)*m*m*m) m (6*H*H*H) H (fourth_abs_product_bound ((-6:ℝ)*m*m) m (6*H*H) H (fourth_abs_product_bound ((-6:ℝ)*m) m (6*H) H (fourth_abs_product_bound ((-6:ℝ)) m (6) H (show |(-6:ℝ)| ≤ 6 by norm_num) hm) hm) hm) hm)) (fourth_abs_product_bound ((-6:ℝ)*m*m*m) n (6*H*H*H) H (fourth_abs_product_bound ((-6:ℝ)*m*m) m (6*H*H) H (fourth_abs_product_bound ((-6:ℝ)*m) m (6*H) H (fourth_abs_product_bound ((-6:ℝ)) m (6) H (show |(-6:ℝ)| ≤ 6 by norm_num) hm) hm) hm) hn)) (fourth_abs_product_bound ((-6:ℝ)*m*m*n) n (6*H*H*H) H (fourth_abs_product_bound ((-6:ℝ)*m*m) n (6*H*H) H (fourth_abs_product_bound ((-6:ℝ)*m) m (6*H) H (fourth_abs_product_bound ((-6:ℝ)) m (6) H (show |(-6:ℝ)| ≤ 6 by norm_num) hm) hm) hn) hn)) (fourth_abs_product_bound ((-6:ℝ)*m*n*n) n (6*H*H*H) H (fourth_abs_product_bound ((-6:ℝ)*m*n) n (6*H*H) H (fourth_abs_product_bound ((-6:ℝ)*m) n (6*H) H (fourth_abs_product_bound ((-6:ℝ)) m (6) H (show |(-6:ℝ)| ≤ 6 by norm_num) hm) hn) hn) hn)) (fourth_abs_product_bound ((-6:ℝ)*n*n*n) n (6*H*H*H) H (fourth_abs_product_bound ((-6:ℝ)*n*n) n (6*H*H) H (fourth_abs_product_bound ((-6:ℝ)*n) n (6*H) H (fourth_abs_product_bound ((-6:ℝ)) n (6) H (show |(-6:ℝ)| ≤ 6 by norm_num) hn) hn) hn) hn)) (fourth_abs_product_bound ((-16:ℝ)) d (16) H (show |(-16:ℝ)| ≤ 16 by norm_num) hd))
  have he : -10*v^2-10*(m+n)*w+8*c*(m^2+m*n+n^2)-6*(m^4+m^3*n+m^2*n^2+m*n^3+n^4)-16*d = (-10:ℝ)*v*v+(-10:ℝ)*m*w+(-10:ℝ)*n*w+(8:ℝ)*c*m*m+(8:ℝ)*c*m*n+(8:ℝ)*c*n*n+(-6:ℝ)*m*m*m*m+(-6:ℝ)*m*m*m*n+(-6:ℝ)*m*m*n*n+(-6:ℝ)*m*n*n*n+(-6:ℝ)*n*n*n*n+(-16:ℝ)*d := by ring
  rw [he]
  calc
    _ ≤ 10*H*H+10*H*H+10*H*H+8*H*H*H+8*H*H*H+8*H*H*H+6*H*H*H*H+6*H*H*H*H+6*H*H*H*H+6*H*H*H*H+6*H*H*H*H+16*H := h
    _ = _ := by ring

set_option maxHeartbeats 4000000 in
theorem fourth_second_coefficient_bound (n v u H : ℝ) (hn : |n| ≤ H) (hv : |v| ≤ H) (hu : |u| ≤ H) :
    |-10*n*(v+u)| ≤ 20*H^2 := by
  have h := (fourth_abs_sum_bound ((-10:ℝ)*n*v) ((-10:ℝ)*n*u) (10*H*H) (10*H*H) (fourth_abs_product_bound ((-10:ℝ)*n) v (10*H) H (fourth_abs_product_bound ((-10:ℝ)) n (10) H (show |(-10:ℝ)| ≤ 10 by norm_num) hn) hv) (fourth_abs_product_bound ((-10:ℝ)*n) u (10*H) H (fourth_abs_product_bound ((-10:ℝ)) n (10) H (show |(-10:ℝ)| ≤ 10 by norm_num) hn) hu))
  have he : -10*n*(v+u) = (-10:ℝ)*n*v+(-10:ℝ)*n*u := by ring
  rw [he]
  calc
    _ ≤ 10*H*H+10*H*H := h
    _ = _ := by ring

set_option maxHeartbeats 4000000 in
theorem fourth_third_coefficient_bound (n c H : ℝ) (hn : |n| ≤ H) (hc : |c| ≤ H) :
    |4*c-10*n^2| ≤ 4*H^1+10*H^2 := by
  have h := (fourth_abs_sum_bound ((4:ℝ)*c) ((-10:ℝ)*n*n) (4*H) (10*H*H) (fourth_abs_product_bound ((4:ℝ)) c (4) H (show |(4:ℝ)| ≤ 4 by norm_num) hc) (fourth_abs_product_bound ((-10:ℝ)*n) n (10*H) H (fourth_abs_product_bound ((-10:ℝ)) n (10) H (show |(-10:ℝ)| ≤ 10 by norm_num) hn) hn))
  have he : 4*c-10*n^2 = (4:ℝ)*c+(-10:ℝ)*n*n := by ring
  rw [he]
  calc
    _ ≤ 4*H+10*H*H := h
    _ = _ := by ring

set_option maxHeartbeats 4000000 in
theorem fourth_flow_abs_bound (m v w c d H : ℝ) (hm : |m| ≤ H) (hv : |v| ≤ H) (hw : |w| ≤ H) (hc : |c| ≤ H) (hd : |d| ≤ H) :
    |fourthFlow m v w c d| ≤ 20*H^2+20*H^3+8*H^4+6*H^5 := by
  have h := (fourth_abs_sum_bound ((4:ℝ)*c*w+(-10:ℝ)*m*v*v+(-10:ℝ)*m*m*w+(8:ℝ)*c*m*m*m+(-6:ℝ)*m*m*m*m*m) ((-16:ℝ)*d*m) (4*H*H+10*H*H*H+10*H*H*H+8*H*H*H*H+6*H*H*H*H*H) (16*H*H) (fourth_abs_sum_bound ((4:ℝ)*c*w+(-10:ℝ)*m*v*v+(-10:ℝ)*m*m*w+(8:ℝ)*c*m*m*m) ((-6:ℝ)*m*m*m*m*m) (4*H*H+10*H*H*H+10*H*H*H+8*H*H*H*H) (6*H*H*H*H*H) (fourth_abs_sum_bound ((4:ℝ)*c*w+(-10:ℝ)*m*v*v+(-10:ℝ)*m*m*w) ((8:ℝ)*c*m*m*m) (4*H*H+10*H*H*H+10*H*H*H) (8*H*H*H*H) (fourth_abs_sum_bound ((4:ℝ)*c*w+(-10:ℝ)*m*v*v) ((-10:ℝ)*m*m*w) (4*H*H+10*H*H*H) (10*H*H*H) (fourth_abs_sum_bound ((4:ℝ)*c*w) ((-10:ℝ)*m*v*v) (4*H*H) (10*H*H*H) (fourth_abs_product_bound ((4:ℝ)*c) w (4*H) H (fourth_abs_product_bound ((4:ℝ)) c (4) H (show |(4:ℝ)| ≤ 4 by norm_num) hc) hw) (fourth_abs_product_bound ((-10:ℝ)*m*v) v (10*H*H) H (fourth_abs_product_bound ((-10:ℝ)*m) v (10*H) H (fourth_abs_product_bound ((-10:ℝ)) m (10) H (show |(-10:ℝ)| ≤ 10 by norm_num) hm) hv) hv)) (fourth_abs_product_bound ((-10:ℝ)*m*m) w (10*H*H) H (fourth_abs_product_bound ((-10:ℝ)*m) m (10*H) H (fourth_abs_product_bound ((-10:ℝ)) m (10) H (show |(-10:ℝ)| ≤ 10 by norm_num) hm) hm) hw)) (fourth_abs_product_bound ((8:ℝ)*c*m*m) m (8*H*H*H) H (fourth_abs_product_bound ((8:ℝ)*c*m) m (8*H*H) H (fourth_abs_product_bound ((8:ℝ)*c) m (8*H) H (fourth_abs_product_bound ((8:ℝ)) c (8) H (show |(8:ℝ)| ≤ 8 by norm_num) hc) hm) hm) hm)) (fourth_abs_product_bound ((-6:ℝ)*m*m*m*m) m (6*H*H*H*H) H (fourth_abs_product_bound ((-6:ℝ)*m*m*m) m (6*H*H*H) H (fourth_abs_product_bound ((-6:ℝ)*m*m) m (6*H*H) H (fourth_abs_product_bound ((-6:ℝ)*m) m (6*H) H (fourth_abs_product_bound ((-6:ℝ)) m (6) H (show |(-6:ℝ)| ≤ 6 by norm_num) hm) hm) hm) hm) hm)) (fourth_abs_product_bound ((-16:ℝ)*d) m (16*H) H (fourth_abs_product_bound ((-16:ℝ)) d (16) H (show |(-16:ℝ)| ≤ 16 by norm_num) hd) hm))
  have he : fourthFlow m v w c d = (4:ℝ)*c*w+(-10:ℝ)*m*v*v+(-10:ℝ)*m*m*w+(8:ℝ)*c*m*m*m+(-6:ℝ)*m*m*m*m*m+(-16:ℝ)*d*m := by unfold fourthFlow; ring
  rw [he]
  calc
    _ ≤ 4*H*H+10*H*H*H+10*H*H*H+8*H*H*H*H+6*H*H*H*H*H+16*H*H := h
    _ = _ := by ring

set_option maxHeartbeats 4000000 in
theorem fourth_difference_energy_bound (m v w j n u z l c d H : ℝ)
    (hm : |m| ≤ H) (hv : |v| ≤ H) (hw : |w| ≤ H)
    (hn : |n| ≤ H) (hu : |u| ≤ H) (hc : |c| ≤ H) (hd : |d| ≤ H) :
    |2*(m-n)*(v-u)+2*(v-u)*(w-z)+2*(w-z)*(j-l)+
      2*(j-l)*(fourthFlow m v w c d-fourthFlow n u z c d)| ≤
      (3+(16*H^1+30*H^2+24*H^3+30*H^4)+(20*H^2)+(4*H^1+10*H^2))*
        ((m-n)^2+(v-u)^2+(w-z)^2+(j-l)^2) := by
  let A := -10*v^2-10*(m+n)*w+8*c*(m^2+m*n+n^2)-6*(m^4+m^3*n+m^2*n^2+m*n^3+n^4)-16*d
  let B := -10*n*(v+u)
  let C := 4*c-10*n^2
  have hA : |A| ≤ 16*H^1+30*H^2+24*H^3+30*H^4 := fourth_first_coefficient_bound m n v w c d H hm hn hv hw hc hd
  have hB : |B| ≤ 20*H^2 := fourth_second_coefficient_bound n v u H hn hv hu
  have hC : |C| ≤ 4*H^1+10*H^2 := fourth_third_coefficient_bound n c H hn hc
  have he : 2*(m-n)*(v-u)+2*(v-u)*(w-z)+2*(w-z)*(j-l)+
      2*(j-l)*(fourthFlow m v w c d-fourthFlow n u z c d) =
      2*(m-n)*(v-u)+2*(v-u)*(w-z)+2*(w-z)*(j-l)+
      2*(j-l)*(m-n)*A+2*(j-l)*(v-u)*B+2*(j-l)*(w-z)*C := by
    rw [fourth_flow_difference]
    dsimp [A,B,C]
    ring
  rw [he]
  have h1 := fourth_pair_energy_bound (m-n) (v-u)
  have h2 := fourth_pair_energy_bound (v-u) (w-z)
  have h3 := fourth_pair_energy_bound (w-z) (j-l)
  have h4 := fourth_weighted_pair_bound (j-l) (m-n) A _ hA
  have h5 := fourth_weighted_pair_bound (j-l) (v-u) B _ hB
  have h6 := fourth_weighted_pair_bound (j-l) (w-z) C _ hC
  have hs := fourth_abs_sum_bound _ _ _ _ (fourth_abs_sum_bound _ _ _ _ (fourth_abs_sum_bound _ _ _ _ (fourth_abs_sum_bound _ _ _ _ (fourth_abs_sum_bound _ _ _ _ h1 h2) h3) h4) h5) h6
  refine hs.trans ?_
  have hH : 0 ≤ H := (abs_nonneg m).trans hm
  have hA0 : 0 ≤ 16*H^1+30*H^2+24*H^3+30*H^4 := by positivity
  have hB0 : 0 ≤ 20*H^2 := by positivity
  have hC0 : 0 ≤ 4*H^1+10*H^2 := by positivity
  nlinarith only [sq_nonneg (m-n),sq_nonneg (v-u),sq_nonneg (w-z),sq_nonneg (j-l),
    mul_nonneg hA0 (sq_nonneg (v-u)),mul_nonneg hA0 (sq_nonneg (w-z)),
    mul_nonneg hB0 (sq_nonneg (m-n)),mul_nonneg hB0 (sq_nonneg (w-z)),
    mul_nonneg hC0 (sq_nonneg (m-n)),mul_nonneg hC0 (sq_nonneg (v-u))]

set_option maxHeartbeats 4000000 in
theorem fourth_global_ivp_unique (m v w j n u z l : ℝ → ℝ) (c d b : ℝ)
    (hm : ∀ t, HasDerivAt m (v t) t) (hv : ∀ t, HasDerivAt v (w t) t)
    (hw : ∀ t, HasDerivAt w (j t) t)
    (hj : ∀ t, HasDerivAt j (fourthFlow (m t) (v t) (w t) c d) t)
    (hn : ∀ t, HasDerivAt n (u t) t) (hu : ∀ t, HasDerivAt u (z t) t)
    (hz : ∀ t, HasDerivAt z (l t) t)
    (hl : ∀ t, HasDerivAt l (fourthFlow (n t) (u t) (z t) c d) t)
    (hmb : m b=n b) (hvb : v b=u b) (hwb : w b=z b) (hjb : j b=l b) :
    m=n ∧ v=u ∧ w=z ∧ j=l := by
  obtain ⟨L,hL⟩ := fourth_trajectory_uniform_bound m v w j c d b hm hv hw hj
  obtain ⟨K,hK⟩ := fourth_trajectory_uniform_bound n u z l c d b hn hu hz hl
  let H := |L| + |K| + |c| + |d|
  have hLH : L ≤ H := by dsimp [H]; linarith [le_abs_self L,abs_nonneg K,abs_nonneg c,abs_nonneg d]
  have hKH : K ≤ H := by dsimp [H]; linarith [le_abs_self K,abs_nonneg L,abs_nonneg c,abs_nonneg d]
  have hc : |c| ≤ H := by dsimp [H]; linarith [abs_nonneg L,abs_nonneg K,abs_nonneg d]
  have hd : |d| ≤ H := by dsimp [H]; linarith [abs_nonneg L,abs_nonneg K,abs_nonneg c]
  have he := bloch_energy_zero_transport
    (fun t => (m t-n t)^2+(v t-u t)^2+(w t-z t)^2+(j t-l t)^2)
    (fun t => 2*(m t-n t)*(v t-u t)+2*(v t-u t)*(w t-z t)+2*(w t-z t)*(j t-l t)+
      2*(j t-l t)*(fourthFlow (m t) (v t) (w t) c d-fourthFlow (n t) (u t) (z t) c d))
    (3+(16*H^1+30*H^2+24*H^3+30*H^4)+(20*H^2)+(4*H^1+10*H^2)) b (fun t => by positivity)
    (fun t => fourth_difference_energy m v w j n u z l c d t (hm t) (hv t) (hw t) (hj t) (hn t) (hu t) (hz t) (hl t))
    (fun t => fourth_difference_energy_bound (m t) (v t) (w t) (j t) (n t) (u t) (z t) (l t) c d H
      ((hL t).1.trans hLH) ((hL t).2.1.trans hLH) ((hL t).2.2.1.trans hLH)
      ((hK t).1.trans hKH) ((hK t).2.1.trans hKH) hc hd)
    (by simp [hmb,hvb,hwb,hjb])
  have hp (t : ℝ) : m t=n t ∧ v t=u t ∧ w t=z t ∧ j t=l t := by
    have h := he t
    constructor
    · have h0 : (m t-n t)^2=0 := le_antisymm (by linarith [h,sq_nonneg (v t-u t),sq_nonneg (w t-z t),sq_nonneg (j t-l t)]) (sq_nonneg _)
      have h1 := mul_eq_zero.mp (by simpa only [pow_two] using h0 : (m t-n t)*(m t-n t)=0)
      exact sub_eq_zero.mp (h1.elim id id)
    constructor
    · have h0 : (v t-u t)^2=0 := le_antisymm (by linarith [h,sq_nonneg (m t-n t),sq_nonneg (w t-z t),sq_nonneg (j t-l t)]) (sq_nonneg _)
      have h1 := mul_eq_zero.mp (by simpa only [pow_two] using h0 : (v t-u t)*(v t-u t)=0)
      exact sub_eq_zero.mp (h1.elim id id)
    constructor
    · have h0 : (w t-z t)^2=0 := le_antisymm (by linarith [h,sq_nonneg (m t-n t),sq_nonneg (v t-u t),sq_nonneg (j t-l t)]) (sq_nonneg _)
      have h1 := mul_eq_zero.mp (by simpa only [pow_two] using h0 : (w t-z t)*(w t-z t)=0)
      exact sub_eq_zero.mp (h1.elim id id)
    · have h0 : (j t-l t)^2=0 := le_antisymm (by linarith [h,sq_nonneg (m t-n t),sq_nonneg (v t-u t),sq_nonneg (w t-z t)]) (sq_nonneg _)
      have h1 := mul_eq_zero.mp (by simpa only [pow_two] using h0 : (j t-l t)*(j t-l t)=0)
      exact sub_eq_zero.mp (h1.elim id id)
  exact ⟨funext (fun t => (hp t).1),funext (fun t => (hp t).2.1),
    funext (fun t => (hp t).2.2.1),funext (fun t => (hp t).2.2.2)⟩

theorem fourth_trajectory_derivative_bound (m v w j : ℝ → ℝ) (c d b : ℝ)
    (hm : ∀ t, HasDerivAt m (v t) t) (hv : ∀ t, HasDerivAt v (w t) t)
    (hw : ∀ t, HasDerivAt w (j t) t)
    (hj : ∀ t, HasDerivAt j (fourthFlow (m t) (v t) (w t) c d) t) :
    ∃ H : ℝ, ∀ t, |v t| ≤ H ∧ |w t| ≤ H ∧ |j t| ≤ H ∧
      |fourthFlow (m t) (v t) (w t) c d| ≤ H := by
  obtain ⟨L,hL⟩ := fourth_trajectory_uniform_bound m v w j c d b hm hv hw hj
  let H := |L| + |c| + |d|
  have hLH : L ≤ H := by dsimp [H]; linarith [le_abs_self L,abs_nonneg c,abs_nonneg d]
  have hc : |c| ≤ H := by dsimp [H]; linarith [abs_nonneg L,abs_nonneg d]
  have hd : |d| ≤ H := by dsimp [H]; linarith [abs_nonneg L,abs_nonneg c]
  have hH : 0 ≤ H := by dsimp [H]; positivity
  let J := 20*H^2+20*H^3+8*H^4+6*H^5
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  refine ⟨H+J,fun t => ?_⟩
  have h := fourth_flow_abs_bound (m t) (v t) (w t) c d H
    ((hL t).1.trans hLH) ((hL t).2.1.trans hLH) ((hL t).2.2.1.trans hLH) hc hd
  exact ⟨((hL t).2.1.trans hLH).trans (by linarith),
    ((hL t).2.2.1.trans hLH).trans (by linarith),
    ((hL t).2.2.2.trans hLH).trans (by linarith),h.trans (by change J ≤ H+J; linarith)⟩

theorem fourth_example_positive_trajectory (m v w j : ℝ → ℝ) (b t k : ℝ)
    (hm : ∀ t, HasDerivAt m (v t) t) (hv : ∀ t, HasDerivAt v (w t) t)
    (hw : ∀ t, HasDerivAt w (j t) t)
    (hj : ∀ t, HasDerivAt j (fourthFlow (m t) (v t) (w t) 0 1) t)
    (hmb : m b=0) (hvb : v b=1) (hwb : w b=1) (hjb : j b=0) :
    0 < (m t*k^3+fourthP (m t) (w t) 0*k)^2+
      (-v t/2*k^2+fourthQ (m t) (v t) (j t) 0)^2+
      (k^4+(0-m t^2/2)*k^2+fourthR (m t) (v t) (w t) 0 1)^2 := by
  rw [fourth_example_dynamic_spectrum m v w j b t k hm hv hw hj hmb hvb hwb hjb]
  exact fourth_example_positive_spectral_obstruction k

theorem bloch_primitive_global_no_factor {M : ℝ → ℝ} {T : ℝ}
    (I : RigidityBlochInvariant M T) (b : ℝ)
    (hp : PrimitiveBlochTriple (I.P b) (I.Q b) (I.R b)) :
    ∀ t (g : Polynomial ℝ), 0 < g.natDegree →
      ¬ (g ∣ I.P t ∧ g ∣ I.Q t ∧ g ∣ I.R t) := by
  intro t g hg ht
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩ := ht
  have hprim := (bloch_global_primitive_iff I b t).mp hp
  obtain ⟨a,ha⟩ := primitive_common_factor_unit (I.P t) (I.Q t) (I.R t) g x y z hprim hx hy hz
  have hdeg := primitive_factor_degree_zero g a ha
  omega

-- R115: coercive invariant levels, finite frame reconstruction and global IVP closure.
theorem fourth_level_derivative_bound (c d A B : ℝ) :
    ∃ H : ℝ, ∀ m v w j : ℝ, fourthA m v w j c d=A → fourthB m v w j c d=B →
      |v| ≤ H ∧ |w| ≤ H ∧ |j| ≤ H ∧ |fourthFlow m v w c d| ≤ H := by
  obtain ⟨L,hL⟩ := fourth_level_full_jet_bounded c d A B
  let K := |L| + |c| + |d|
  have hLK : L ≤ K := by dsimp [K]; linarith [le_abs_self L,abs_nonneg c,abs_nonneg d]
  have hc : |c| ≤ K := by dsimp [K]; linarith [abs_nonneg L,abs_nonneg d]
  have hd : |d| ≤ K := by dsimp [K]; linarith [abs_nonneg L,abs_nonneg c]
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let J := 20*K^2+20*K^3+8*K^4+6*K^5
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  refine ⟨K+J,fun m v w j ha hb => ?_⟩
  obtain ⟨hm,hv,hw,hj⟩ := hL m v w j ha hb
  have hf := fourth_flow_abs_bound m v w c d K (hm.trans hLK) (hv.trans hLK) (hw.trans hLK) hc hd
  exact ⟨(hv.trans hLK).trans (by linarith),(hw.trans hLK).trans (by linarith),
    (hj.trans hLK).trans (by linarith),hf.trans (by change J ≤ K+J; linarith)⟩

theorem fourth_frame_finite_inverse (m v w j n u z l c d e f : ℝ)
    (hp1 : m+fourthP m w c=n+fourthP n z e)
    (hp2 : 8*m+2*fourthP m w c=8*n+2*fourthP n z e)
    (hq0 : fourthQ m v j c=fourthQ n u l e)
    (hq1 : -v/2+fourthQ m v j c= -u/2+fourthQ n u l e)
    (hr0 : fourthR m v w c d=fourthR n u z e f)
    (hr1 : 1+c-m^2/2+fourthR m v w c d=1+e-n^2/2+fourthR n u z e f) :
    m=n ∧ v=u ∧ w=z ∧ j=l ∧ c=e ∧ d=f := by
  have hm : m=n := by linarith
  have hv : v=u := by linarith
  subst n
  subst u
  have hc : c=e := by linarith
  subst e
  unfold fourthP at hp1
  have hw : w=z := by linarith
  subst z
  unfold fourthQ at hq0
  have hj : j=l := by linarith
  subst l
  unfold fourthR at hr0
  have hd : d=f := by linarith
  subst f
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fourth_spectrum_four_samples (c d A B e f U V : ℝ)
    (h0 : B=V)
    (h1 : 2*c+(c^2+2*d)+A+B=2*e+(e^2+2*f)+U+V)
    (h2 : 128*c+16*(c^2+2*d)+4*A+B=128*e+16*(e^2+2*f)+4*U+V)
    (h3 : 1458*c+81*(c^2+2*d)+9*A+B=1458*e+81*(e^2+2*f)+9*U+V) :
    c=e ∧ d=f ∧ A=U ∧ B=V := by
  have hc : c=e := by linarith
  subst e
  have hd : d=f := by linarith
  subst f
  exact ⟨rfl,rfl,by linarith,h0⟩

theorem fourth_flow_sign (m v w c d : ℝ) :
    fourthFlow (-m) (-v) (-w) c d = -fourthFlow m v w c d := by
  unfold fourthFlow
  ring

theorem fourth_invariants_sign (m v w j c d : ℝ) :
    fourthA (-m) (-v) (-w) (-j) c d=fourthA m v w j c d ∧
    fourthB (-m) (-v) (-w) (-j) c d=fourthB m v w j c d := by
  unfold fourthA fourthB fourthP fourthQ fourthR
  constructor
  · ring
  · ring

theorem fourth_global_mass_unique (m v w j n u z l : ℝ → ℝ) (c d b : ℝ)
    (hm : ∀ t, HasDerivAt m (v t) t) (hv : ∀ t, HasDerivAt v (w t) t)
    (hw : ∀ t, HasDerivAt w (j t) t)
    (hj : ∀ t, HasDerivAt j (fourthFlow (m t) (v t) (w t) c d) t)
    (hn : ∀ t, HasDerivAt n (u t) t) (hu : ∀ t, HasDerivAt u (z t) t)
    (hz : ∀ t, HasDerivAt z (l t) t)
    (hl : ∀ t, HasDerivAt l (fourthFlow (n t) (u t) (z t) c d) t)
    (hp1 : m b+fourthP (m b) (w b) c=n b+fourthP (n b) (z b) c)
    (hp2 : 8*m b+2*fourthP (m b) (w b) c=8*n b+2*fourthP (n b) (z b) c)
    (hq0 : fourthQ (m b) (v b) (j b) c=fourthQ (n b) (u b) (l b) c)
    (hq1 : -v b/2+fourthQ (m b) (v b) (j b) c= -u b/2+fourthQ (n b) (u b) (l b) c)
    (hr0 : fourthR (m b) (v b) (w b) c d=fourthR (n b) (u b) (z b) c d)
    (hr1 : 1+c-(m b)^2/2+fourthR (m b) (v b) (w b) c d=1+c-(n b)^2/2+fourthR (n b) (u b) (z b) c d) :
    m=n ∧ v=u ∧ w=z ∧ j=l := by
  obtain ⟨h1,h2,h3,h4,_,_⟩ := fourth_frame_finite_inverse (m b) (v b) (w b) (j b)
    (n b) (u b) (z b) (l b) c d c d hp1 hp2 hq0 hq1 hr0 hr1
  exact fourth_global_ivp_unique m v w j n u z l c d b hm hv hw hj hn hu hz hl h1 h2 h3 h4

-- R116: constructive inverse coordinates and exact spectral fibre ambiguity.
theorem fourth_frame_finite_surjective (p1 p2 q0 q1 r0 r1 : ℝ) :
    ∃ m v w j c d : ℝ,
      m+fourthP m w c=p1 ∧ 8*m+2*fourthP m w c=p2 ∧
      fourthQ m v j c=q0 ∧ -v/2+fourthQ m v j c=q1 ∧
      fourthR m v w c d=r0 ∧ 1+c-m^2/2+fourthR m v w c d=r1 := by
  let m := (p2-2*p1)/6
  let v := 2*(q0-q1)
  let c := r1-r0-1+m^2/2
  let w := 4*(c*m-m^3/2-p1+m)
  let j := 8*(q0+c*v/2-3*m^2*v/4)
  let d := r0+c*m^2/2-3*m^4/8-m*w/4+v^2/8
  refine ⟨m,v,w,j,c,d,?_,?_,?_,?_,?_,?_⟩
  all_goals dsimp [fourthP,fourthQ,fourthR,d,j,w,c,v,m]; ring

theorem fourth_frame_finite_bijective (p1 p2 q0 q1 r0 r1 : ℝ) :
    ∃ m v w j c d : ℝ,
      m+fourthP m w c=p1 ∧ 8*m+2*fourthP m w c=p2 ∧
      fourthQ m v j c=q0 ∧ -v/2+fourthQ m v j c=q1 ∧
      fourthR m v w c d=r0 ∧ 1+c-m^2/2+fourthR m v w c d=r1 ∧
      (∀ n u z l e f : ℝ,
        n+fourthP n z e=p1 → 8*n+2*fourthP n z e=p2 →
        fourthQ n u l e=q0 → -u/2+fourthQ n u l e=q1 →
        fourthR n u z e f=r0 → 1+e-n^2/2+fourthR n u z e f=r1 →
        m=n ∧ v=u ∧ w=z ∧ j=l ∧ c=e ∧ d=f) := by
  obtain ⟨m,v,w,j,c,d,h1,h2,h3,h4,h5,h6⟩ := fourth_frame_finite_surjective p1 p2 q0 q1 r0 r1
  refine ⟨m,v,w,j,c,d,h1,h2,h3,h4,h5,h6,?_⟩
  intro n u z l e f g1 g2 g3 g4 g5 g6
  exact fourth_frame_finite_inverse m v w j n u z l c d e f
    (h1.trans g1.symm) (h2.trans g2.symm) (h3.trans g3.symm)
    (h4.trans g4.symm) (h5.trans g5.symm) (h6.trans g6.symm)

theorem fourth_example_distinct_crossing_fibre :
    fourthA 0 1 (-1) 0 0 1=1/16 ∧ fourthB 0 1 (-1) 0 0 1=49/64 := by
  rw [fourth_crossing_A, fourth_crossing_B]
  norm_num

theorem fourth_example_crossing_not_sign_related :
    ¬ ((1 : ℝ)=1 ∧ (1 : ℝ)= -1) ∧
    ¬ ((1 : ℝ)= -1 ∧ (1 : ℝ)= -(-1)) := by
  norm_num

theorem fourth_flow_reversal (m v w c d : ℝ) :
    fourthFlow m (-v) w c d = fourthFlow m v w c d := by
  unfold fourthFlow
  ring

theorem fourth_invariants_reversal (m v w j c d : ℝ) :
    fourthA m (-v) w (-j) c d=fourthA m v w j c d ∧
    fourthB m (-v) w (-j) c d=fourthB m v w j c d := by
  unfold fourthA fourthB fourthP fourthQ fourthR
  constructor
  · ring
  · ring

-- R117: compact invariant levels, continuum of crossing speeds, finite general inverse.
theorem fourth_level_compact (c d A B : ℝ) :
    IsCompact {x : ℝ × ℝ × ℝ × ℝ |
      fourthA x.1 x.2.1 x.2.2.1 x.2.2.2 c d=A ∧
      fourthB x.1 x.2.1 x.2.2.1 x.2.2.2 c d=B} := by
  obtain ⟨L,hL⟩ := fourth_level_full_jet_bounded c d A B
  have hA : Continuous (fun x : ℝ × ℝ × ℝ × ℝ =>
      fourthA x.1 x.2.1 x.2.2.1 x.2.2.2 c d) := by
    unfold fourthA fourthP fourthQ fourthR
    fun_prop
  have hB : Continuous (fun x : ℝ × ℝ × ℝ × ℝ =>
      fourthB x.1 x.2.1 x.2.2.1 x.2.2.2 c d) := by
    unfold fourthB fourthQ fourthR
    fun_prop
  have hc : IsClosed {x : ℝ × ℝ × ℝ × ℝ |
      fourthA x.1 x.2.1 x.2.2.1 x.2.2.2 c d=A ∧
      fourthB x.1 x.2.1 x.2.2.1 x.2.2.2 c d=B} :=
    (isClosed_eq hA continuous_const).inter (isClosed_eq hB continuous_const)
  have hi : IsCompact (Set.Icc (-L) L) := isCompact_Icc
  refine (hi.prod (hi.prod (hi.prod hi))).of_isClosed_subset hc ?_
  intro x hx
  obtain ⟨hm,hv,hw,hj⟩ := hL x.1 x.2.1 x.2.2.1 x.2.2.2 hx.1 hx.2
  exact ⟨abs_le.mp hm,abs_le.mp hv,abs_le.mp hw,abs_le.mp hj⟩

theorem fourth_example_crossing_speed_interval (v : ℝ) (hv : 1 ≤ v) (hu : v ≤ 3) :
    ∃ w j : ℝ, fourthA 0 v w j 0 1=1/16 ∧ fourthB 0 v w j 0 1=49/64 := by
  have h1 : 1 ≤ v^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ v+1 by linarith)]
  have h2 : v^2 ≤ 9 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 3+v by linarith)]
  have h3 : 0 ≤ 49/64-(1-v^2/8)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ 7/8-(1-v^2/8) by linarith) (show 0 ≤ 7/8+(1-v^2/8) by linarith)]
  let q := Real.sqrt (49/64-(1-v^2/8)^2)
  have hq : q^2=49/64-(1-v^2/8)^2 := Real.sq_sqrt h3
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  apply fourth_crossing_fibre_parameterization v q (1-v^2/8) 0 1 (1/16) (49/64) rfl
  · linarith
  · have hp := mul_nonneg (show 0 ≤ v by linarith) hq0
    linarith

theorem fourth_example_crossing_speed_not_sign (v u : ℝ) (hv : 1 ≤ v) (hu : 1 ≤ u) (hne : v ≠ u) :
    v ≠ u ∧ v ≠ -u := by
  exact ⟨hne,by intro h; linarith⟩

theorem fourth_example_crossing_speed_not_reversal (v u : ℝ) (hv : 1 ≤ v) (hu : 1 ≤ u) (hne : v ≠ u) :
    v^2 ≠ u^2 := by
  intro h
  have hp : (v-u)*(v+u)=0 := by nlinarith
  rcases mul_eq_zero.mp hp with h1 | h2
  · exact hne (sub_eq_zero.mp h1)
  · linarith

theorem bloch_finite_samples_inverse (N : ℕ) :
    ∃ S : Finset ℝ, S.card=N+1 ∧ ∀ p q : Polynomial ℝ,
      p.natDegree ≤ N → q.natDegree ≤ N →
      (∀ k ∈ S, p.eval k=q.eval k) → p=q := by
  obtain ⟨S,L,hS,hL⟩ := bloch_interpolation_exists N
  refine ⟨S,hS,fun p q hp hq he => ?_⟩
  have h : blochSampleReconstruct S L p=blochSampleReconstruct S L q := by
    unfold blochSampleReconstruct
    apply Finset.sum_congr rfl
    intro k hk
    rw [he k hk]
  rw [hL p hp,hL q hq] at h
  exact h

theorem bloch_finite_global_mass_inverse {M N : ℝ → ℝ} {T U : ℝ}
    (I : RigidityBlochInvariant M T) (J : RigidityBlochInvariant N U)
    (hm : Continuous M) (hn : Continuous N) :
    ∃ S : Finset ℝ, (∀ t k, k ∈ S →
      (I.P t).eval k=(J.P t).eval k ∧ (I.Q t).eval k=(J.Q t).eval k ∧
      (I.R t).eval k=(J.R t).eval k) → M=N := by
  let D := (I.P 0^2+I.Q 0^2+I.R 0^2).natDegree+(J.P 0^2+J.Q 0^2+J.R 0^2).natDegree
  obtain ⟨S,_,hS⟩ := bloch_finite_samples_inverse D
  refine ⟨S,fun he => ?_⟩
  have hb (t : ℝ) : (I.P t).natDegree ≤ D ∧ (I.Q t).natDegree ≤ D ∧ (I.R t).natDegree ≤ D ∧
      (J.P t).natDegree ≤ D ∧ (J.Q t).natDegree ≤ D ∧ (J.R t).natDegree ≤ D := by
    obtain ⟨hp,hq,hr⟩ := bloch_uniform_degree_bound I 0 t
    obtain ⟨hp',hq',hr'⟩ := bloch_uniform_degree_bound J 0 t
    dsimp [D]
    omega
  apply bloch_full_frame_continuous_mass_unique I J _ _ _ hm hn
  · funext t
    exact hS _ _ (hb t).1 (hb t).2.2.2.1 (fun k hk => (he t k hk).1)
  · funext t
    exact hS _ _ (hb t).2.1 (hb t).2.2.2.2.1 (fun k hk => (he t k hk).2.1)
  · funext t
    exact hS _ _ (hb t).2.2.1 (hb t).2.2.2.2.2 (fun k hk => (he t k hk).2.2)

-- R118: conservation on finite solution intervals and uniform continuation bounds.
theorem fourth_interval_levels (m v w j : ℝ → ℝ) (c d a b : ℝ) (hab : a < b)
    (hm : ∀ t ∈ Set.Icc a b, HasDerivAt m (v t) t)
    (hv : ∀ t ∈ Set.Icc a b, HasDerivAt v (w t) t)
    (hw : ∀ t ∈ Set.Icc a b, HasDerivAt w (j t) t)
    (hj : ∀ t ∈ Set.Icc a b, HasDerivAt j (fourthFlow (m t) (v t) (w t) c d) t) :
    fourthA (m a) (v a) (w a) (j a) c d = fourthA (m b) (v b) (w b) (j b) c d ∧
    fourthB (m a) (v a) (w a) (j a) c d = fourthB (m b) (v b) (w b) (j b) c d := by
  constructor
  · apply rigidity_interval_const _ a b hab
    · intro t ht
      exact (fourth_A_deriv m v w j c d t (hm t ht) (hv t ht) (hw t ht) (hj t ht)).continuousAt.continuousWithinAt
    · intro t ht
      have h : t ∈ Set.Icc a b := ⟨le_of_lt ht.1,le_of_lt ht.2⟩
      exact fourth_A_deriv m v w j c d t (hm t h) (hv t h) (hw t h) (hj t h)
  · apply rigidity_interval_const _ a b hab
    · intro t ht
      exact (fourth_B_deriv m v w j c d t (hm t ht) (hv t ht) (hw t ht) (hj t ht)).continuousAt.continuousWithinAt
    · intro t ht
      have h : t ∈ Set.Icc a b := ⟨le_of_lt ht.1,le_of_lt ht.2⟩
      exact fourth_B_deriv m v w j c d t (hm t h) (hv t h) (hw t h) (hj t h)

theorem fourth_interval_uniform_bounds (c d A B : ℝ) :
    ∃ L : ℝ, ∀ (m v w j : ℝ → ℝ) (a b : ℝ), a < b →
    (∀ t ∈ Set.Icc a b, HasDerivAt m (v t) t) →
    (∀ t ∈ Set.Icc a b, HasDerivAt v (w t) t) →
    (∀ t ∈ Set.Icc a b, HasDerivAt w (j t) t) →
    (∀ t ∈ Set.Icc a b, HasDerivAt j (fourthFlow (m t) (v t) (w t) c d) t) →
    fourthA (m a) (v a) (w a) (j a) c d=A → fourthB (m a) (v a) (w a) (j a) c d=B →
    |m b| ≤ L ∧ |v b| ≤ L ∧ |w b| ≤ L ∧ |j b| ≤ L := by
  obtain ⟨L,hL⟩ := fourth_level_full_jet_bounded c d A B
  refine ⟨L,fun m v w j a b hab hm hv hw hj ha hb => ?_⟩
  obtain ⟨hA,hB⟩ := fourth_interval_levels m v w j c d a b hab hm hv hw hj
  exact hL _ _ _ _ (hA.symm.trans ha) (hB.symm.trans hb)

theorem fourth_interval_uniform_derivatives (c d A B : ℝ) :
    ∃ L : ℝ, ∀ (m v w j : ℝ → ℝ) (a b : ℝ), a < b →
    (∀ t ∈ Set.Icc a b, HasDerivAt m (v t) t) →
    (∀ t ∈ Set.Icc a b, HasDerivAt v (w t) t) →
    (∀ t ∈ Set.Icc a b, HasDerivAt w (j t) t) →
    (∀ t ∈ Set.Icc a b, HasDerivAt j (fourthFlow (m t) (v t) (w t) c d) t) →
    fourthA (m a) (v a) (w a) (j a) c d=A → fourthB (m a) (v a) (w a) (j a) c d=B →
    |v b| ≤ L ∧ |w b| ≤ L ∧ |j b| ≤ L ∧ |fourthFlow (m b) (v b) (w b) c d| ≤ L := by
  obtain ⟨L,hL⟩ := fourth_level_derivative_bound c d A B
  refine ⟨L,fun m v w j a b hab hm hv hw hj ha hb => ?_⟩
  obtain ⟨hA,hB⟩ := fourth_interval_levels m v w j c d a b hab hm hv hw hj
  exact hL _ _ _ _ (hA.symm.trans ha) (hB.symm.trans hb)

-- The whole crossing fibre, not only one distinguished jet, has positive spectrum.
theorem fourth_example_fibre_positive (v : ℝ) (hv : 1 ≤ v) (hu : v ≤ 3) :
    ∃ w j : ℝ, fourthA 0 v w j 0 1=1/16 ∧ fourthB 0 v w j 0 1=49/64 ∧
      ∀ k : ℝ, 0 < (0*k^3+fourthP 0 w 0*k)^2+(-v/2*k^2+fourthQ 0 v j 0)^2+
        (k^4+(0-0^2/2)*k^2+fourthR 0 v w 0 1)^2 := by
  obtain ⟨w,j,ha,hb⟩ := fourth_example_crossing_speed_interval v hv hu
  refine ⟨w,j,ha,hb,fun k => ?_⟩
  rw [fourth_level_norm,ha,hb]
  convert fourth_example_positive_spectral_obstruction k using 1
  ring

-- One fixed degree bound gives a common sampling grid for an entire class.
theorem bloch_uniform_sampling_class (D : ℕ) :
    ∃ S : Finset ℝ, S.card=D+1 ∧
      ∀ (M N : ℝ → ℝ) (T U : ℝ) (I : RigidityBlochInvariant M T) (J : RigidityBlochInvariant N U),
      (I.P 0^2+I.Q 0^2+I.R 0^2).natDegree ≤ 2*D →
      (J.P 0^2+J.Q 0^2+J.R 0^2).natDegree ≤ 2*D →
      Continuous M → Continuous N →
      (∀ t k, k ∈ S → (I.P t).eval k=(J.P t).eval k ∧
        (I.Q t).eval k=(J.Q t).eval k ∧ (I.R t).eval k=(J.R t).eval k) → M=N := by
  obtain ⟨S,hcard,hS⟩ := bloch_finite_samples_inverse D
  refine ⟨S,hcard,fun M N T U I J hi hj hm hn he => ?_⟩
  have hb (t : ℝ) : (I.P t).natDegree ≤ D ∧ (I.Q t).natDegree ≤ D ∧ (I.R t).natDegree ≤ D ∧
      (J.P t).natDegree ≤ D ∧ (J.Q t).natDegree ≤ D ∧ (J.R t).natDegree ≤ D := by
    obtain ⟨hp,hq,hr⟩ := bloch_uniform_degree_bound I 0 t
    obtain ⟨hp',hq',hr'⟩ := bloch_uniform_degree_bound J 0 t
    omega
  apply bloch_full_frame_continuous_mass_unique I J _ _ _ hm hn
  · funext t
    exact hS _ _ (hb t).1 (hb t).2.2.2.1 (fun k hk => (he t k hk).1)
  · funext t
    exact hS _ _ (hb t).2.1 (hb t).2.2.2.2.1 (fun k hk => (he t k hk).2.1)
  · funext t
    exact hS _ _ (hb t).2.2.1 (hb t).2.2.2.2.2 (fun k hk => (he t k hk).2.2)

-- R119: two-sided continuation estimates and global spectral fibres.
theorem fourth_interval_backward_bounds (c d A B : ℝ) :
    ∃ L : ℝ, ∀ (m v w j : ℝ → ℝ) (a b : ℝ), a < b →
    (∀ t ∈ Set.Icc a b, HasDerivAt m (v t) t) →
    (∀ t ∈ Set.Icc a b, HasDerivAt v (w t) t) →
    (∀ t ∈ Set.Icc a b, HasDerivAt w (j t) t) →
    (∀ t ∈ Set.Icc a b, HasDerivAt j (fourthFlow (m t) (v t) (w t) c d) t) →
    fourthA (m b) (v b) (w b) (j b) c d=A → fourthB (m b) (v b) (w b) (j b) c d=B →
    |m a| ≤ L ∧ |v a| ≤ L ∧ |w a| ≤ L ∧ |j a| ≤ L := by
  obtain ⟨L,hL⟩ := fourth_level_full_jet_bounded c d A B
  refine ⟨L,fun m v w j a b hab hm hv hw hj ha hb => ?_⟩
  obtain ⟨hA,hB⟩ := fourth_interval_levels m v w j c d a b hab hm hv hw hj
  exact hL _ _ _ _ (hA.trans ha) (hB.trans hb)

theorem fourth_interval_backward_derivatives (c d A B : ℝ) :
    ∃ L : ℝ, ∀ (m v w j : ℝ → ℝ) (a b : ℝ), a < b →
    (∀ t ∈ Set.Icc a b, HasDerivAt m (v t) t) →
    (∀ t ∈ Set.Icc a b, HasDerivAt v (w t) t) →
    (∀ t ∈ Set.Icc a b, HasDerivAt w (j t) t) →
    (∀ t ∈ Set.Icc a b, HasDerivAt j (fourthFlow (m t) (v t) (w t) c d) t) →
    fourthA (m b) (v b) (w b) (j b) c d=A → fourthB (m b) (v b) (w b) (j b) c d=B →
    |v a| ≤ L ∧ |w a| ≤ L ∧ |j a| ≤ L ∧ |fourthFlow (m a) (v a) (w a) c d| ≤ L := by
  obtain ⟨L,hL⟩ := fourth_level_derivative_bound c d A B
  refine ⟨L,fun m v w j a b hab hm hv hw hj ha hb => ?_⟩
  obtain ⟨hA,hB⟩ := fourth_interval_levels m v w j c d a b hab hm hv hw hj
  exact hL _ _ _ _ (hA.trans ha) (hB.trans hb)

theorem fourth_global_fibre_spectrum (m v w j : ℝ → ℝ) (b t k : ℝ)
    (hm : ∀ t, HasDerivAt m (v t) t) (hv : ∀ t, HasDerivAt v (w t) t)
    (hw : ∀ t, HasDerivAt w (j t) t)
    (hj : ∀ t, HasDerivAt j (fourthFlow (m t) (v t) (w t) 0 1) t)
    (ha : fourthA (m b) (v b) (w b) (j b) 0 1=1/16)
    (hb : fourthB (m b) (v b) (w b) (j b) 0 1=49/64) :
    (m t*k^3+fourthP (m t) (w t) 0*k)^2+
      (-v t/2*k^2+fourthQ (m t) (v t) (j t) 0)^2+
      (k^4+(0-m t^2/2)*k^2+fourthR (m t) (v t) (w t) 0 1)^2 =
      k^8+2*k^4+k^2/16+49/64 := by
  rw [fourth_level_norm, fourth_A_global m v w j 0 1 t b hm hv hw hj,
    fourth_B_global m v w j 0 1 t b hm hv hw hj,ha,hb]
  ring

theorem fourth_global_fibre_positive (m v w j : ℝ → ℝ) (b t k : ℝ)
    (hm : ∀ t, HasDerivAt m (v t) t) (hv : ∀ t, HasDerivAt v (w t) t)
    (hw : ∀ t, HasDerivAt w (j t) t)
    (hj : ∀ t, HasDerivAt j (fourthFlow (m t) (v t) (w t) 0 1) t)
    (ha : fourthA (m b) (v b) (w b) (j b) 0 1=1/16)
    (hb : fourthB (m b) (v b) (w b) (j b) 0 1=49/64) :
    0 < (m t*k^3+fourthP (m t) (w t) 0*k)^2+
      (-v t/2*k^2+fourthQ (m t) (v t) (j t) 0)^2+
      (k^4+(0-m t^2/2)*k^2+fourthR (m t) (v t) (w t) 0 1)^2 := by
  rw [fourth_global_fibre_spectrum m v w j b t k hm hv hw hj ha hb]
  positivity

theorem fourth_distinct_crossing_profiles (m v n u : ℝ → ℝ) (b : ℝ)
    (hm : HasDerivAt m (v b) b) (hn : HasDerivAt n (u b) b)
    (hv : v b ≠ u b) : m ≠ n := by
  intro h
  rw [h] at hm
  exact hv (hm.unique hn)

theorem bloch_pointwise_jet_inverse {M : ℝ → ℝ} {T : ℝ}
    (I : RigidityBlochInvariant M T) (t k dq dr : ℝ)
    (h : (I.Q t).eval k ≠ 0 ∨ (I.R t).eval k ≠ 0)
    (hq : HasDerivAt (fun u => (I.Q u).eval k) dq t)
    (hr : HasDerivAt (fun u => (I.R u).eval k) dr t) :
    M t=((I.Q t).eval k*dr+(I.R t).eval k*(2*k*(I.P t).eval k-dq)) /
      (2*((I.Q t).eval k^2+(I.R t).eval k^2)) := by
  obtain ⟨_,d,e⟩ := I.exact_bloch k t
  exact bloch_inverse_two_channels (M t) k ((I.P t).eval k) ((I.Q t).eval k)
    ((I.R t).eval k) dq dr h (hq.unique d) (hr.unique e)

-- Explicit interface to the global ODE existence theorem. No axiom is introduced.
def FourthSolution (c d : ℝ) (m v w j : ℝ → ℝ) : Prop :=
  (∀ t, HasDerivAt m (v t) t) ∧ (∀ t, HasDerivAt v (w t) t) ∧
  (∀ t, HasDerivAt w (j t) t) ∧
  (∀ t, HasDerivAt j (fourthFlow (m t) (v t) (w t) c d) t)

def FourthGlobalExistence : Prop :=
  ∀ c d b x y z l : ℝ, ∃ m v w j : ℝ → ℝ,
    FourthSolution c d m v w j ∧ m b=x ∧ v b=y ∧ w b=z ∧ j b=l

theorem fourth_global_wellposed_of_existence (hex : FourthGlobalExistence)
    (c d b x y z l : ℝ) :
    ∃ m v w j : ℝ → ℝ, FourthSolution c d m v w j ∧
      m b=x ∧ v b=y ∧ w b=z ∧ j b=l ∧
      ∀ n u q r : ℝ → ℝ, FourthSolution c d n u q r →
        n b=x → u b=y → q b=z → r b=l → m=n ∧ v=u ∧ w=q ∧ j=r := by
  obtain ⟨m,v,w,j,hs,hx,hy,hz,hl⟩ := hex c d b x y z l
  refine ⟨m,v,w,j,hs,hx,hy,hz,hl,?_⟩
  intro n u q r ht hn hu hq hr
  exact fourth_global_ivp_unique m v w j n u q r c d b hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
    ht.1 ht.2.1 ht.2.2.1 ht.2.2.2 (hx.trans hn.symm) (hy.trans hu.symm)
    (hz.trans hq.symm) (hl.trans hr.symm)

theorem fourth_global_family_of_existence (hex : FourthGlobalExistence)
    (s : ℝ) (hs : 1 ≤ s) (ht : s ≤ 3) :
    ∃ m v w j : ℝ → ℝ, FourthSolution 0 1 m v w j ∧ m 0=0 ∧ v 0=s ∧
      ∀ t k : ℝ, (m t*k^3+fourthP (m t) (w t) 0*k)^2+
      (-v t/2*k^2+fourthQ (m t) (v t) (j t) 0)^2+
      (k^4+(0-m t^2/2)*k^2+fourthR (m t) (v t) (w t) 0 1)^2 =
      k^8+2*k^4+k^2/16+49/64 := by
  obtain ⟨a,b,ha,hb⟩ := fourth_example_crossing_speed_interval s hs ht
  obtain ⟨m,v,w,j,hsol,hm,hv,hw,hj⟩ := hex 0 1 0 0 s a b
  refine ⟨m,v,w,j,hsol,hm,hv,fun t k => ?_⟩
  apply fourth_global_fibre_spectrum m v w j 0 t k hsol.1 hsol.2.1 hsol.2.2.1 hsol.2.2.2
  · rw [hm,hv,hw,hj]; exact ha
  · rw [hm,hv,hw,hj]; exact hb

/-! R121. Continue the autonomous jet equation on each compact joint level.
The time step may depend on the level, but is uniform over its points. -/

section CompactContinuation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 2000000 in
theorem compact_uniform_ode_step [CompleteSpace E] (F : E → E)
    (hF : ContDiff ℝ 1 F) (K : Set E) (hK : IsCompact K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ a : ℝ, ∃ f : ℝ → E, f a = x ∧
      ∀ t ∈ Icc (a - δ) (a + δ), HasDerivAt f (F (f t)) t := by
  refine hK.induction_on (p := fun S => ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, ∀ a : ℝ,
    ∃ f : ℝ → E, f a = x ∧
      ∀ t ∈ Icc (a - δ) (a + δ), HasDerivAt f (F (f t)) t) ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, fun _ hx => False.elim hx⟩
  · intro S U hSU hU
    obtain ⟨δ, hd, H⟩ := hU
    exact ⟨δ, hd, fun x hx => H x (hSU hx)⟩
  · intro S U hS hU
    obtain ⟨r, hr, H⟩ := hS
    obtain ⟨s, hs, G⟩ := hU
    refine ⟨min r s, lt_min hr hs, ?_⟩
    intro x hx a
    rcases hx with hx | hx
    · obtain ⟨f, hf, df⟩ := H x hx a
      exact ⟨f, hf, fun t ht => df t
        ⟨by linarith only [ht.1, min_le_left r s],
         by linarith only [ht.2, min_le_left r s]⟩⟩
    · obtain ⟨f, hf, df⟩ := G x hx a
      exact ⟨f, hf, fun t ht => df t
        ⟨by linarith only [ht.1, min_le_right r s],
         by linarith only [ht.2, min_le_right r s]⟩⟩
  · intro x _
    have hf : ContDiffAt ℝ 1 F x := hF.contDiffAt
    obtain ⟨r, hr, ε, he, H⟩ :=
      hf.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt 0
    refine ⟨Metric.closedBall x r, mem_nhdsWithin_of_mem_nhds
      (Metric.closedBall_mem_nhds x hr), ε / 2, half_pos he, ?_⟩
    intro y hy a
    obtain ⟨g, hg, dg⟩ := H y hy
    refine ⟨fun t => g (t - a), by simpa only [sub_self] using hg, ?_⟩
    intro t ht
    have hu : t - a ∈ Ioo (0 - ε) (0 + ε) :=
      ⟨by linarith only [ht.1, he], by linarith only [ht.2, he]⟩
    exact HasDerivAt.comp_sub_const t a (dg (t - a) hu)

-- At the join both one-sided derivatives have the same prescribed value.
theorem ode_join_closed (F : E → E) (f g : ℝ → E) (a b c : ℝ)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (F (f t)) t)
    (hg : ∀ t ∈ Icc b c, HasDerivAt g (F (g t)) t) (he : f b = g b) :
    ∃ u : ℝ → E, EqOn u f (Iic b) ∧ EqOn u g (Ici b) ∧
      ∀ t ∈ Icc a c, HasDerivAt u (F (u t)) t := by
  let u : ℝ → E := fun t => if t ≤ b then f t else g t
  have hl : EqOn u f (Iic b) := by
    intro t ht
    change t ≤ b at ht
    simp only [u, ht, ite_true]
  have hr : EqOn u g (Ici b) := by
    intro t ht
    change b ≤ t at ht
    dsimp only [u]
    split
    · rename_i h
      rw [le_antisymm h ht]
      exact he
    · rfl
  refine ⟨u, hl, hr, ?_⟩
  intro t ht
  rcases lt_trichotomy t b with h | h | h
  · rw [hl (show t ∈ Iic b from h.le)]
    exact (hf t ⟨ht.1, h.le⟩).congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds h) (fun y hy => by
        change y < b at hy
        exact hl (show y ∈ Iic b from hy.le)))
  · subst t
    have dl : HasDerivWithinAt u (F (u b)) (Iic b) b := by
      rw [hl (show b ∈ Iic b from (le_refl b))]
      exact (hf b ⟨ht.1, le_rfl⟩).hasDerivWithinAt.congr_of_mem
        (fun _ hy => hl hy) (show b ∈ Iic b from le_refl b)
    have dr : HasDerivWithinAt u (F (u b)) (Ici b) b := by
      rw [hr (show b ∈ Ici b from (le_refl b))]
      exact (hg b ⟨le_rfl, ht.2⟩).hasDerivWithinAt.congr_of_mem
        (fun _ hy => hr hy) (show b ∈ Ici b from le_refl b)
    have hall : Iic b ∪ Ici b = (univ : Set ℝ) :=
      Set.eq_univ_of_forall (fun y => le_total y b)
    have both := dl.union dr
    rw [hall] at both
    exact hasDerivWithinAt_univ.mp both
  · rw [hr (show t ∈ Ici b from h.le)]
    exact (hg t ⟨h.le, ht.2⟩).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds h) (fun y hy => by
        change b < y at hy
        exact hr (show y ∈ Ici b from hy.le)))

-- Only endpoint invariance is needed to restart the equation at either end.
set_option maxHeartbeats 2000000 in
theorem global_ode_on_compact_level [CompleteSpace E] (F : E → E)
    (hF : ContDiff ℝ 1 F) (K : Set E) (hK : IsCompact K)
    (inv : ∀ (f : ℝ → E) (a c : ℝ), a < c →
      (∀ t ∈ Icc a c, HasDerivAt f (F (f t)) t) → (f a ∈ K ↔ f c ∈ K))
    (b : ℝ) (x : E) (hx : x ∈ K) :
    ∃ f : ℝ → E, f b = x ∧ ∀ t : ℝ, HasDerivAt f (F (f t)) t := by
  obtain ⟨δ, hd, step⟩ := compact_uniform_ode_step F hF K hK
  let L : ℕ → ℝ := fun n => b - ((n : ℝ) + 1) * δ
  let R : ℕ → ℝ := fun n => b + ((n : ℝ) + 1) * δ
  have hb (n : ℕ) : b ∈ Ioo (L n) (R n) := by
    have hp : 0 < ((n : ℝ) + 1) * δ := by positivity
    exact ⟨sub_lt_self b hp, lt_add_of_pos_right b hp⟩
  have hL (n : ℕ) : L (n+1) = L n - δ := by
    simp only [L, Nat.cast_add, Nat.cast_one]
    ring
  have hR (n : ℕ) : R (n+1) = R n + δ := by
    simp only [R, Nat.cast_add, Nat.cast_one]
    ring
  let P (n : ℕ) := {f : ℝ → E // f b = x ∧
    ∀ t ∈ Icc (L n) (R n), HasDerivAt f (F (f t)) t}
  have start : Nonempty (P 0) := by
    obtain ⟨f, hf, df⟩ := step x hx b
    refine ⟨⟨f, hf, ?_⟩⟩
    simpa [L, R] using df
  have prolong (n : ℕ) (p : P n) :
      ∃ q : P (n+1), EqOn q.val p.val (Icc (L n) (R n)) := by
    have hmid : p.val b ∈ K := by
      rw [p.property.1]
      exact hx
    have hleft := (inv p.val (L n) b (hb n).1
      (fun t ht => p.property.2 t ⟨ht.1, ht.2.trans (hb n).2.le⟩)).mpr hmid
    have hright := (inv p.val b (R n) (hb n).2
      (fun t ht => p.property.2 t ⟨(hb n).1.le.trans ht.1, ht.2⟩)).mp hmid
    obtain ⟨f, hf, df⟩ := step _ hleft (L n)
    obtain ⟨g, hg, dg⟩ := step _ hright (R n)
    obtain ⟨u, _, hu, du⟩ := ode_join_closed F f p.val (L n - δ) (L n) (R n)
      (fun t ht => df t ⟨ht.1, ht.2.trans (le_add_of_nonneg_right hd.le)⟩)
      p.property.2 hf
    have hLR : L n ≤ R n := (hb n).1.le.trans (hb n).2.le
    obtain ⟨v, hv, _, dv⟩ := ode_join_closed F u g (L n - δ) (R n) (R n + δ)
      du (fun t ht => dg t ⟨(sub_le_self _ hd.le).trans ht.1, ht.2⟩)
      ((hu (show R n ∈ Ici (L n) from hLR)).trans hg.symm)
    have agree : EqOn v p.val (Icc (L n) (R n)) :=
      fun _ ht => (hv ht.2).trans (hu ht.1)
    have hvb : v b = x := (agree ⟨(hb n).1.le, (hb n).2.le⟩).trans p.property.1
    have dv' : ∀ t ∈ Icc (L (n+1)) (R (n+1)), HasDerivAt v (F (v t)) t := by
      rw [hL n, hR n]
      exact dv
    exact ⟨⟨v, hvb, dv'⟩, agree⟩
  let seq : (n : ℕ) → P n := Nat.rec (motive := P) (Classical.choice start)
    (fun n p => Classical.choose (prolong n p))
  have agree (n : ℕ) : EqOn (seq (n+1)).val (seq n).val (Icc (L n) (R n)) :=
    Classical.choose_spec (prolong n (seq n))
  have stable (i j : ℕ) (hij : i ≤ j) (t : ℝ) (ht : t ∈ Icc (L i) (R i)) :
      t ∈ Icc (L j) (R j) ∧ (seq j).val t = (seq i).val t := by
    induction j, hij using Nat.le_induction with
    | base => exact ⟨ht, rfl⟩
    | succ j _ ih =>
      refine ⟨?_, (agree j ih.1).trans ih.2⟩
      rw [hL j, hR j]
      exact ⟨(sub_le_self _ hd.le).trans ih.1.1,
        ih.1.2.trans (le_add_of_nonneg_right hd.le)⟩
  have cover (t : ℝ) : ∃ n : ℕ, t ∈ Ioo (L n) (R n) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (|t - b| / δ)
    have h := abs_lt.mp ((div_lt_iff₀ hd).mp hn)
    refine ⟨n, ?_, ?_⟩
    · dsimp only [L]
      linarith only [h.1, hd]
    · dsimp only [R]
      linarith only [h.2, hd]
  choose N hN using cover
  let f : ℝ → E := fun t => (seq (N t)).val t
  have localEq (n : ℕ) : EqOn f (seq n).val (Ioo (L n) (R n)) := by
    intro t ht
    rcases le_total n (N t) with h | h
    · exact (stable n (N t) h t ⟨ht.1.le, ht.2.le⟩).2
    · exact (stable (N t) n h t ⟨(hN t).1.le, (hN t).2.le⟩).2.symm
  refine ⟨f, (seq (N b)).property.1, ?_⟩
  intro t
  have dt := (seq (N t)).property.2 t ⟨(hN t).1.le, (hN t).2.le⟩
  exact dt.congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioo.mem_nhds (hN t))
    (fun _ hy => localEq (N t) hy))

end CompactContinuation

abbrev FourthJet := ℝ × ℝ × ℝ × ℝ

noncomputable def fourthJetField (c d : ℝ) (p : FourthJet) : FourthJet :=
  (p.2.1, p.2.2.1, p.2.2.2, fourthFlow p.1 p.2.1 p.2.2.1 c d)

theorem fourth_jet_components (c d : ℝ) (f : ℝ → FourthJet) (t : ℝ)
    (h : HasDerivAt f (fourthJetField c d (f t)) t) :
    HasDerivAt (fun s => (f s).1) (f t).2.1 t ∧
    HasDerivAt (fun s => (f s).2.1) (f t).2.2.1 t ∧
    HasDerivAt (fun s => (f s).2.2.1) (f t).2.2.2 t ∧
    HasDerivAt (fun s => (f s).2.2.2)
      (fourthFlow (f t).1 (f t).2.1 (f t).2.2.1 c d) t := by
  have splitD {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {g : ℝ → ℝ × V} {v : ℝ × V} (dg : HasDerivAt g v t) :
      HasDerivAt (fun s => (g s).1) v.1 t ∧ HasDerivAt (fun s => (g s).2) v.2 t :=
    ⟨(ContinuousLinearMap.fst ℝ ℝ V).hasFDerivAt.comp_hasDerivAt t dg,
     (ContinuousLinearMap.snd ℝ ℝ V).hasFDerivAt.comp_hasDerivAt t dg⟩
  obtain ⟨hm, hrest⟩ := splitD h
  obtain ⟨hv, hpair⟩ := splitD hrest
  obtain ⟨hw, hj⟩ := splitD hpair
  exact ⟨hm, hv, hw, hj⟩

theorem fourth_jet_level_transport (c d A B : ℝ) (f : ℝ → FourthJet)
    (a b : ℝ) (hab : a < b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (fourthJetField c d (f t)) t) :
    (fourthA (f a).1 (f a).2.1 (f a).2.2.1 (f a).2.2.2 c d = A ∧
     fourthB (f a).1 (f a).2.1 (f a).2.2.1 (f a).2.2.2 c d = B) ↔
    (fourthA (f b).1 (f b).2.1 (f b).2.2.1 (f b).2.2.2 c d = A ∧
     fourthB (f b).1 (f b).2.1 (f b).2.2.1 (f b).2.2.2 c d = B) := by
  have D := fun t ht => fourth_jet_components c d f t (hf t ht)
  obtain ⟨hA, hB⟩ := fourth_interval_levels (fun t => (f t).1) (fun t => (f t).2.1)
    (fun t => (f t).2.2.1) (fun t => (f t).2.2.2) c d a b hab
    (fun t ht => (D t ht).1) (fun t ht => (D t ht).2.1)
    (fun t ht => (D t ht).2.2.1) (fun t ht => (D t ht).2.2.2)
  exact ⟨fun h => ⟨hA.symm.trans h.1, hB.symm.trans h.2⟩,
    fun h => ⟨hA.trans h.1, hB.trans h.2⟩⟩

set_option maxHeartbeats 2000000 in
theorem fourth_global_existence : FourthGlobalExistence := by
  intro c d b x y z l
  let A := fourthA x y z l c d
  let B := fourthB x y z l c d
  have hF : ContDiff ℝ 1 (fourthJetField c d) := by
    unfold fourthJetField fourthFlow
    fun_prop
  obtain ⟨f, hf, df⟩ := global_ode_on_compact_level (fourthJetField c d) hF _
    (fourth_level_compact c d A B) (fourth_jet_level_transport c d A B)
    b (x, y, z, l) ⟨rfl, rfl⟩
  have D := fun t => fourth_jet_components c d f t (df t)
  refine ⟨fun t => (f t).1, fun t => (f t).2.1, fun t => (f t).2.2.1,
    fun t => (f t).2.2.2, ⟨fun t => (D t).1, fun t => (D t).2.1,
    fun t => (D t).2.2.1, fun t => (D t).2.2.2⟩, ?_⟩
  exact ⟨congrArg (fun p : FourthJet => p.1) hf, congrArg (fun p : FourthJet => p.2.1) hf,
    congrArg (fun p : FourthJet => p.2.2.1) hf, congrArg (fun p : FourthJet => p.2.2.2) hf⟩

theorem fourth_global_wellposed
    (c d b x y z l : ℝ) :
    ∃ m v w j : ℝ → ℝ, FourthSolution c d m v w j ∧
      m b=x ∧ v b=y ∧ w b=z ∧ j b=l ∧
      ∀ n u q r : ℝ → ℝ, FourthSolution c d n u q r →
        n b=x → u b=y → q b=z → r b=l → m=n ∧ v=u ∧ w=q ∧ j=r :=
  fourth_global_wellposed_of_existence fourth_global_existence c d b x y z l

theorem fourth_global_family
    (s : ℝ) (hs : 1 ≤ s) (ht : s ≤ 3) :
    ∃ m v w j : ℝ → ℝ, FourthSolution 0 1 m v w j ∧ m 0=0 ∧ v 0=s ∧
      ∀ t k : ℝ, (m t*k^3+fourthP (m t) (w t) 0*k)^2+
      (-v t/2*k^2+fourthQ (m t) (v t) (j t) 0)^2+
      (k^4+(0-m t^2/2)*k^2+fourthR (m t) (v t) (w t) 0 1)^2 =
      k^8+2*k^4+k^2/16+49/64 :=
  fourth_global_family_of_existence fourth_global_existence s hs ht

-- The profiles are distinguished at a fixed time. No periodicity is assumed.
theorem fourth_global_isospectral_injection :
    ∃ M : Icc (1 : ℝ) 3 → ℝ → ℝ, Function.Injective M ∧
      ∀ s, ∃ v w j : ℝ → ℝ, FourthSolution 0 1 (M s) v w j ∧
        M s 0 = 0 ∧ v 0 = (s : ℝ) ∧
        ∀ t k : ℝ, (M s t*k^3+fourthP (M s t) (w t) 0*k)^2+
          (-v t/2*k^2+fourthQ (M s t) (v t) (j t) 0)^2+
          (k^4+(0-M s t^2/2)*k^2+fourthR (M s t) (v t) (w t) 0 1)^2 =
          k^8+2*k^4+k^2/16+49/64 := by
  have H := fun s : Icc (1 : ℝ) 3 => fourth_global_family s.val s.property.1 s.property.2
  let M : Icc (1 : ℝ) 3 → ℝ → ℝ := fun s => Classical.choose (H s)
  refine ⟨M, ?_, fun s => Classical.choose_spec (H s)⟩
  have D (s : Icc (1 : ℝ) 3) : HasDerivAt (M s) s.val 0 := by
    obtain ⟨v, w, j, sol, _, hv, _⟩ := Classical.choose_spec (H s)
    have ds : HasDerivAt (M s) (v 0) 0 := sol.1 0
    rw [hv] at ds
    exact ds
  intro s r he
  have ds := D s
  rw [he] at ds
  exact Subtype.ext (ds.unique (D r))

theorem fourth_example_crossing_positive_acceleration (v : ℝ) (hv : 1 ≤ v) (hu : v ≤ 3) :
    ∃ w j : ℝ, 0 < w ∧ fourthA 0 v w j 0 1=1/16 ∧ fourthB 0 v w j 0 1=49/64 := by
  have h1 : 1 ≤ v^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ v+1 by linarith)]
  have h2 : v^2 ≤ 9 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 3+v by linarith)]
  have h3 : 0 ≤ 49/64-(1-v^2/8)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ 7/8-(1-v^2/8) by linarith) (show 0 ≤ 7/8+(1-v^2/8) by linarith)]
  let q := Real.sqrt (49/64-(1-v^2/8)^2)
  have hq : q^2=49/64-(1-v^2/8)^2 := Real.sq_sqrt h3
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hp := mul_nonneg (show 0 ≤ v by linarith) hq0
  have ha : 0 < 1/16+v*q := by linarith
  refine ⟨4*Real.sqrt (1/16+v*q),8*q,by positivity,?_⟩
  have hs := Real.sq_sqrt (le_of_lt ha)
  rw [fourth_crossing_A, fourth_crossing_B]
  constructor
  · calc
      _ = (Real.sqrt (1/16+v*q))^2-v*q := by ring
      _ = 1/16 := by rw [hs]; ring
  · calc
      _ = q^2+(1-v^2/8)^2 := by ring
      _ = 49/64 := by rw [hq]; ring

-- R123: actual global profiles outside the quadratic Friedmann class.
theorem fourth_crossing_excludes_quadratic (m v w j : ℝ → ℝ) (c d b : ℝ)
    (hs : FourthSolution c d m v w j) (hm : m b = 0) (hw : w b ≠ 0) :
    ¬ ∃ K L : ℝ, ∀ t : ℝ, HasDerivAt v (-K*m t-L*m t^3) t := by
  rintro ⟨K,L,h⟩
  have he := (hs.2.1 b).unique (h b)
  rw [hm] at he
  apply hw
  simpa using he

theorem fourth_global_nonquadratic_family (s : ℝ) (hs : 1 ≤ s) (ht : s ≤ 3) :
    ∃ m v w j : ℝ → ℝ, FourthSolution 0 1 m v w j ∧ m 0=0 ∧ v 0=s ∧
      0 < w 0 ∧
      (¬ ∃ K L : ℝ, ∀ t : ℝ, HasDerivAt v (-K*m t-L*m t^3) t) ∧
      ∀ t k : ℝ, (m t*k^3+fourthP (m t) (w t) 0*k)^2+
      (-v t/2*k^2+fourthQ (m t) (v t) (j t) 0)^2+
      (k^4+(0-m t^2/2)*k^2+fourthR (m t) (v t) (w t) 0 1)^2 =
      k^8+2*k^4+k^2/16+49/64 := by
  obtain ⟨a,b,hpos,ha,hb⟩ := fourth_example_crossing_positive_acceleration s hs ht
  obtain ⟨m,v,w,j,hsol,hm,hv,hw,hj⟩ := fourth_global_existence 0 1 0 0 s a b
  have hpos' : 0 < w 0 := by rw [hw]; exact hpos
  refine ⟨m,v,w,j,hsol,hm,hv,hpos',
    fourth_crossing_excludes_quadratic m v w j 0 1 0 hsol hm (ne_of_gt hpos'),fun t k => ?_⟩
  apply fourth_global_fibre_spectrum m v w j 0 t k hsol.1 hsol.2.1 hsol.2.2.1 hsol.2.2.2
  · rw [hm,hv,hw,hj]; exact ha
  · rw [hm,hv,hw,hj]; exact hb

theorem fourth_crossing_excludes_friedmann_energy (m v w j : ℝ → ℝ) (c d b : ℝ)
    (hs : FourthSolution c d m v w j) (hm : m b = 0)
    (hv : v b ≠ 0) (hw : w b ≠ 0) :
    ¬ ∃ C K L : ℝ, ∀ t : ℝ, v t^2 = C-K*m t^2-L*m t^4 := by
  rintro ⟨C,K,L,h⟩
  have h1 := (hs.2.1 b).pow 2
  have h2 := ((hasDerivAt_const b C).sub (((hs.1 b).pow 2).const_mul K)).sub
    (((hs.1 b).pow 4).const_mul L)
  have hzero : HasDerivAt (fun t : ℝ => C-K*m t^2-L*m t^4) 0 b := by
    convert h2 using 1; simp [hm]
  have hf : (fun t : ℝ => C-K*m t^2-L*m t^4) = (fun t : ℝ => v t^2) :=
    funext fun t => (h t).symm
  rw [hf] at hzero
  have he := h1.unique hzero
  have he' : 2 * v b * w b = 0 := by simpa using he
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hv) hw) he'


-- R125: exact return criterion for periodicity of the fourth-order flow.
theorem fourth_solution_translate (m v w j : ℝ → ℝ) (c d T : ℝ)
    (h : FourthSolution c d m v w j) :
    FourthSolution c d (fun t => m (t+T)) (fun t => v (t+T))
      (fun t => w (t+T)) (fun t => j (t+T)) := by
  have D (t : ℝ) : HasDerivAt (fun u : ℝ => u+T) 1 t :=
    (hasDerivAt_id t).add_const T
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · simpa only [Function.comp_def, mul_one] using (h.1 (t+T)).comp t (D t)
  · simpa only [Function.comp_def, mul_one] using (h.2.1 (t+T)).comp t (D t)
  · simpa only [Function.comp_def, mul_one] using (h.2.2.1 (t+T)).comp t (D t)
  · simpa only [Function.comp_def, mul_one] using (h.2.2.2 (t+T)).comp t (D t)

theorem fourth_translation_jet_iff (m v w j n u z l : ℝ → ℝ) (c d b T : ℝ)
    (h : FourthSolution c d m v w j) (g : FourthSolution c d n u z l) :
    (∀ t, m (t+T)=n t) ↔
      m (b+T)=n b ∧ v (b+T)=u b ∧ w (b+T)=z b ∧ j (b+T)=l b := by
  have H := fourth_solution_translate m v w j c d T h
  constructor
  · intro e
    have em : (fun t => m (t+T)) = n := funext e
    have ev : (fun t => v (t+T)) = u := by
      funext t
      have D := H.1 t
      rw [em] at D
      exact D.unique (g.1 t)
    have ew : (fun t => w (t+T)) = z := by
      funext t
      have D := H.2.1 t
      rw [ev] at D
      exact D.unique (g.2.1 t)
    have ej : (fun t => j (t+T)) = l := by
      funext t
      have D := H.2.2.1 t
      rw [ew] at D
      exact D.unique (g.2.2.1 t)
    exact ⟨e b, congrFun ev b, congrFun ew b, congrFun ej b⟩
  · rintro ⟨hm,hv,hw,hj⟩
    have E := fourth_global_ivp_unique (fun t => m (t+T)) (fun t => v (t+T))
      (fun t => w (t+T)) (fun t => j (t+T)) n u z l c d b
      H.1 H.2.1 H.2.2.1 H.2.2.2 g.1 g.2.1 g.2.2.1 g.2.2.2 hm hv hw hj
    exact congrFun E.1

theorem fourth_period_iff_jet_return (m v w j : ℝ → ℝ) (c d b T : ℝ)
    (h : FourthSolution c d m v w j) :
    Function.Periodic m T ↔
      m (b+T)=m b ∧ v (b+T)=v b ∧ w (b+T)=w b ∧ j (b+T)=j b :=
  fourth_translation_jet_iff m v w j m v w j c d b T h h

theorem fourth_periodic_full_jet (m v w j : ℝ → ℝ) (c d T : ℝ)
    (h : FourthSolution c d m v w j) (hp : Function.Periodic m T) :
    Function.Periodic v T ∧ Function.Periodic w T ∧ Function.Periodic j T := by
  have E (t : ℝ) := (fourth_period_iff_jet_return m v w j c d t T h).mp hp
  exact ⟨fun t => (E t).2.1, fun t => (E t).2.2.1, fun t => (E t).2.2.2⟩

theorem fourth_periodic_frame (m v w j : ℝ → ℝ) (c d T k : ℝ)
    (h : FourthSolution c d m v w j) (hp : Function.Periodic m T) :
    Function.Periodic (fun t => m t*k^3+fourthP (m t) (w t) c*k) T ∧
    Function.Periodic (fun t => -v t/2*k^2+fourthQ (m t) (v t) (j t) c) T ∧
    Function.Periodic (fun t => k^4+(c-m t^2/2)*k^2+fourthR (m t) (v t) (w t) c d) T := by
  obtain ⟨hv,hw,hj⟩ := fourth_periodic_full_jet m v w j c d T h hp
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_⟩
  · change m (t+T)*k^3+fourthP (m (t+T)) (w (t+T)) c*k =
      m t*k^3+fourthP (m t) (w t) c*k
    rw [hp t, hw t]
  · change -v (t+T)/2*k^2+fourthQ (m (t+T)) (v (t+T)) (j (t+T)) c =
      -v t/2*k^2+fourthQ (m t) (v t) (j t) c
    rw [hp t, hv t, hj t]
  · change k^4+(c-m (t+T)^2/2)*k^2+fourthR (m (t+T)) (v (t+T)) (w (t+T)) c d =
      k^4+(c-m t^2/2)*k^2+fourthR (m t) (v t) (w t) c d
    rw [hp t, hv t, hw t]

-- R127: reversible shooting and periodic non-Friedmann certification.
theorem fourth_solution_reflect (m v w j : ℝ → ℝ) (c d a : ℝ)
    (h : FourthSolution c d m v w j) :
    FourthSolution c d (fun t => m (a-t)) (fun t => -v (a-t))
      (fun t => w (a-t)) (fun t => -j (a-t)) := by
  have D (t : ℝ) : HasDerivAt (fun u : ℝ => a-u) (-1) t := by
    have H := (hasDerivAt_const t a).sub (hasDerivAt_id t)
    change HasDerivAt (fun u : ℝ => a-u) (0-1) t at H
    rw [zero_sub] at H
    exact H
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · have H := (h.1 (a-t)).comp t (D t)
    change HasDerivAt (fun u : ℝ => m (a-u)) (v (a-t) * (-1)) t at H
    rw [mul_neg_one] at H
    exact H
  · have H := ((h.2.1 (a-t)).comp t (D t)).neg
    change HasDerivAt (fun u : ℝ => -v (a-u)) (-(w (a-t) * (-1))) t at H
    rw [mul_neg_one, neg_neg] at H
    exact H
  · have H := (h.2.2.1 (a-t)).comp t (D t)
    change HasDerivAt (fun u : ℝ => w (a-u)) (j (a-t) * (-1)) t at H
    rw [mul_neg_one] at H
    exact H
  · have H := ((h.2.2.2 (a-t)).comp t (D t)).neg
    change HasDerivAt (fun u : ℝ => -j (a-u))
      (-(fourthFlow (m (a-t)) (v (a-t)) (w (a-t)) c d * (-1))) t at H
    rw [mul_neg_one, neg_neg] at H
    change HasDerivAt (fun u : ℝ => -j (a-u))
      (fourthFlow (m (a-t)) (-v (a-t)) (w (a-t)) c d) t
    rw [fourth_flow_reversal]
    exact H

theorem fourth_reflection_at_rest (m v w j : ℝ → ℝ) (c d b : ℝ)
    (h : FourthSolution c d m v w j) (hv : v b = 0) (hj : j b = 0) :
    ∀ t, m (2*b-t) = m t := by
  have H := fourth_solution_reflect m v w j c d (2*b) h
  have e : 2*b-b=b := by ring
  have E := fourth_global_ivp_unique (fun t => m (2*b-t)) (fun t => -v (2*b-t))
    (fun t => w (2*b-t)) (fun t => -j (2*b-t)) m v w j c d b
    H.1 H.2.1 H.2.2.1 H.2.2.2 h.1 h.2.1 h.2.2.1 h.2.2.2
    (by rw [e]) (by rw [e,hv,neg_zero]) (by rw [e]) (by rw [e,hj,neg_zero])
  exact congrFun E.1

theorem fourth_two_rest_period (m v w j : ℝ → ℝ) (c d a b : ℝ)
    (h : FourthSolution c d m v w j)
    (ha : v a=0) (ha' : j a=0) (hb : v b=0) (hb' : j b=0) :
    Function.Periodic m (2*(b-a)) := by
  have A := fourth_reflection_at_rest m v w j c d a h ha ha'
  have B := fourth_reflection_at_rest m v w j c d b h hb hb'
  intro t
  calc
    m (t+2*(b-a)) = m (2*b-(2*a-t)) := by rw [show t+2*(b-a)=2*b-(2*a-t) by ring]
    _ = m (2*a-t) := B _
    _ = m t := A t

theorem fourth_two_rest_positive_period (m v w j : ℝ → ℝ) (c d a b : ℝ)
    (h : FourthSolution c d m v w j) (hab : a < b)
    (ha : v a=0) (ha' : j a=0) (hb : v b=0) (hb' : j b=0) :
    ∃ T : ℝ, 0 < T ∧ Function.Periodic m T :=
  ⟨2*(b-a), by linarith, fourth_two_rest_period m v w j c d a b h ha ha' hb hb'⟩

theorem fourth_periodic_nonfriedmann_certificate (m v w j : ℝ → ℝ) (a b r : ℝ)
    (h : FourthSolution 0 1 m v w j) (hab : a < b)
    (ha : v a=0) (ha' : j a=0) (hb : v b=0) (hb' : j b=0)
    (hm : m r=0) (hv : v r≠0) (hw : w r≠0)
    (hA : fourthA (m r) (v r) (w r) (j r) 0 1=1/16)
    (hB : fourthB (m r) (v r) (w r) (j r) 0 1=49/64) :
    ∃ T : ℝ, 0 < T ∧ Function.Periodic m T ∧
      (¬ ∃ C K L : ℝ, ∀ t : ℝ, v t^2=C-K*m t^2-L*m t^4) ∧
      ∀ k : ℝ,
        Function.Periodic (fun t => m t*k^3+fourthP (m t) (w t) 0*k) T ∧
        Function.Periodic (fun t => -v t/2*k^2+fourthQ (m t) (v t) (j t) 0) T ∧
        Function.Periodic (fun t => k^4+(0-m t^2/2)*k^2+fourthR (m t) (v t) (w t) 0 1) T ∧
        ∀ t : ℝ, 0 < (m t*k^3+fourthP (m t) (w t) 0*k)^2+
          (-v t/2*k^2+fourthQ (m t) (v t) (j t) 0)^2+
          (k^4+(0-m t^2/2)*k^2+fourthR (m t) (v t) (w t) 0 1)^2 := by
  obtain ⟨T,hT,hp⟩ := fourth_two_rest_positive_period m v w j 0 1 a b h hab ha ha' hb hb'
  refine ⟨T,hT,hp,fourth_crossing_excludes_friedmann_energy m v w j 0 1 r h hm hv hw,fun k => ?_⟩
  obtain ⟨P,Q,R⟩ := fourth_periodic_frame m v w j 0 1 T k h hp
  exact ⟨P,Q,R,fun t => fourth_global_fibre_positive m v w j r t k h.1 h.2.1 h.2.2.1 h.2.2.2 hA hB⟩

-- R130: forced quartic oscillator and odd-degree primitive candidate.
noncomputable def forcedField (p : ℝ × ℝ) : ℝ × ℝ := (p.2, 1-2*p.1^3)

noncomputable def forcedEnergy (p : ℝ × ℝ) : ℝ := p.2^2+p.1^4-2*p.1

theorem forced_level_compact : IsCompact {p : ℝ × ℝ | forcedEnergy p = 1} := by
  have hc : Continuous forcedEnergy := by
    unfold forcedEnergy
    fun_prop
  have hi : IsCompact (Icc (-2 : ℝ) 2) := isCompact_Icc
  refine (hi.prod hi).of_isClosed_subset (isClosed_eq hc continuous_const) ?_
  intro p hp
  change forcedEnergy p = 1 at hp
  unfold forcedEnergy at hp
  have H : p.1^2+p.2^2 ≤ 3 := by
    nlinarith [sq_nonneg (p.1^2-1), sq_nonneg (p.1-1)]
  exact ⟨⟨by nlinarith [sq_nonneg p.2], by nlinarith [sq_nonneg p.2]⟩,
    ⟨by nlinarith [sq_nonneg p.1], by nlinarith [sq_nonneg p.1]⟩⟩

theorem forced_energy_derivative (m v : ℝ → ℝ) (t : ℝ)
    (hm : HasDerivAt m (v t) t) (hv : HasDerivAt v (1-2*m t^3) t) :
    HasDerivAt (fun s => v s^2+m s^4-2*m s) 0 t := by
  convert (((hv.pow 2).add (hm.pow 4)).sub (hm.const_mul 2)) using 1
  ring

theorem forced_components (f : ℝ → ℝ × ℝ) (t : ℝ)
    (h : HasDerivAt f (forcedField (f t)) t) :
    HasDerivAt (fun s => (f s).1) (f t).2 t ∧
    HasDerivAt (fun s => (f s).2) (1-2*(f t).1^3) t :=
  ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h,
   (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h⟩

set_option maxHeartbeats 4000000 in
theorem forced_level_transport (f : ℝ → ℝ × ℝ) (a b : ℝ) (hab : a < b)
    (h : ∀ t ∈ Icc a b, HasDerivAt f (forcedField (f t)) t) :
    f a ∈ {p | forcedEnergy p = 1} ↔ f b ∈ {p | forcedEnergy p = 1} := by
  have E : forcedEnergy (f a) = forcedEnergy (f b) := by
    have D (t : ℝ) (ht : t ∈ Icc a b) :
        HasDerivAt (fun s => forcedEnergy (f s)) 0 t := by
      exact forced_energy_derivative (fun s => (f s).1) (fun s => (f s).2) t
        (forced_components f t (h t ht)).1 (forced_components f t (h t ht)).2
    apply rigidity_interval_const (fun t => forcedEnergy (f t)) a b hab
    · intro t ht
      exact (D t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact D t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  change forcedEnergy (f a) = 1 ↔ forcedEnergy (f b) = 1
  rw [E]

set_option maxHeartbeats 4000000 in
theorem forced_global_crossing : ∃ m v : ℝ → ℝ,
    m 0 = 0 ∧ v 0 = 1 ∧ (∀ t, HasDerivAt m (v t) t) ∧
    (∀ t, HasDerivAt v (1-2*m t^3) t) ∧
    (∀ t, v t^2+m t^4-2*m t=1) := by
  have hF : ContDiff ℝ 1 forcedField := by
    unfold forcedField
    fun_prop
  obtain ⟨f,hf,df⟩ := global_ode_on_compact_level forcedField hF _ forced_level_compact
    forced_level_transport 0 (0,1) (by norm_num [forcedEnergy])
  have D := fun t => forced_components f t (df t)
  refine ⟨fun t => (f t).1, fun t => (f t).2, congrArg Prod.fst hf,
    congrArg Prod.snd hf, fun t => (D t).1, fun t => (D t).2, ?_⟩
  intro t
  have E := rigidity_global_const (fun s => forcedEnergy (f s))
    (fun s => forced_energy_derivative (fun r => (f r).1) (fun r => (f r).2) s (D s).1 (D s).2) t 0
  rw [hf] at E
  norm_num [forcedEnergy] at E
  exact E

theorem forced_cubic_bloch (m v k : ℝ) :
    v*k^2 = -2*k*(-v*k/2) ∧
    -(1-2*m^3)*k/2 = 2*k*(m*k^2-1/4)-2*m*(k^3-m^2*k/2) ∧
    -m*v*k = 2*m*(-v*k/2) := by
  constructor
  · ring
  constructor
  · ring
  · ring

theorem forced_cubic_norm (m v k : ℝ) (h : v^2+m^4-2*m=1) :
    (m*k^2-1/4)^2+(-v*k/2)^2+(k^3-m^2*k/2)^2 = k^6+k^2/4+1/16 := by
  calc
    _ = k^6+(v^2+m^4-2*m)*k^2/4+1/16 := by ring
    _ = _ := by rw [h]; ring

theorem forced_cubic_positive (k : ℝ) : 0 < k^6+k^2/4+1/16 := by
  positivity

theorem forced_fourth_embedding (m v : ℝ → ℝ)
    (hm : ∀ t, HasDerivAt m (v t) t)
    (hv : ∀ t, HasDerivAt v (1-2*m t^3) t)
    (he : ∀ t, v t^2+m t^4-2*m t=1) :
    FourthSolution 0 (1/8) m v (fun t => 1-2*m t^3) (fun t => -6*m t^2*v t) := by
  refine ⟨hm,hv,fun t => ?_,fun t => ?_⟩
  · convert ((hasDerivAt_const t (1 : ℝ)).sub (((hm t).pow 3).const_mul 2)) using 1
    ring
  · have H := (((hm t).mul (hm t)).const_mul (-6 : ℝ)).mul (hv t)
    have hf : (fun s : ℝ => (-6 : ℝ) * (m s * m s) * v s) =
        (fun s : ℝ => -6*m s^2*v s) := by
      funext s
      ring
    have hd : (-6 : ℝ) * (v t * m t + m t * v t) * v t +
        (-6 : ℝ) * (m t * m t) * (1-2*m t^3) =
        -12*m t*v t^2-6*m t^2*(1-2*m t^3) := by ring
    have Hraw : HasDerivAt (fun s : ℝ => (-6 : ℝ) * (m s * m s) * v s)
        ((-6 : ℝ) * (v t * m t + m t * v t) * v t +
          (-6 : ℝ) * (m t * m t) * (1-2*m t^3)) t := H
    rw [hf, hd] at Hraw
    have H' := Hraw
    have eq : -12*m t*v t^2-6*m t^2*(1-2*m t^3) =
        fourthFlow (m t) (v t) (1-2*m t^3) 0 (1/8) := by
      have hz : v t^2+m t^4-2*m t-1 = 0 := sub_eq_zero.mpr (he t)
      calc
        _ = fourthFlow (m t) (v t) (1-2*m t^3) 0 (1/8) +
            (-2*m t)*(v t^2+m t^4-2*m t-1) := by
              unfold fourthFlow
              ring
        _ = _ := by rw [hz, mul_zero, add_zero]
    rw [eq] at H'
    exact H'

-- R136: odd-degree periodic invariant and geometric obstruction.
theorem forced_excludes_friedmann (m v : ℝ → ℝ)
    (hm : ∀ t, HasDerivAt m (v t) t)
    (hv : ∀ t, HasDerivAt v (1-2*m t^3) t)
    (he : ∀ t, v t^2+m t^4-2*m t=1)
    (h0 : m 0=0) (h1 : v 0=1) :
    ¬ ∃ C K L : ℝ, ∀ t, v t^2=C-K*m t^2-L*m t^4 := by
  apply fourth_crossing_excludes_friedmann_energy m v (fun t => 1-2*m t^3)
    (fun t => -6*m t^2*v t) 0 (1/8) 0 (forced_fourth_embedding m v hm hv he) h0
  · rw [h1]; norm_num
  · rw [h0]; norm_num

theorem forced_rest_period (m v : ℝ → ℝ) (a b : ℝ)
    (hm : ∀ t, HasDerivAt m (v t) t)
    (hv : ∀ t, HasDerivAt v (1-2*m t^3) t)
    (he : ∀ t, v t^2+m t^4-2*m t=1)
    (hab : a < b) (ha : v a=0) (hb : v b=0) :
    ∃ T : ℝ, 0 < T ∧ Function.Periodic m T ∧ Function.Periodic v T := by
  have H := forced_fourth_embedding m v hm hv he
  obtain ⟨T,hT,hp⟩ := fourth_two_rest_positive_period m v (fun t => 1-2*m t^3)
    (fun t => -6*m t^2*v t) 0 (1/8) a b H hab ha (by rw [ha]; ring) hb (by rw [hb]; ring)
  exact ⟨T,hT,hp,(fourth_periodic_full_jet m v _ _ 0 (1/8) T H hp).1⟩

noncomputable def forcedCubicFrame (m v : ℝ → ℝ) (T : ℝ)
    (hm : ∀ t, HasDerivAt m (v t) t)
    (hv : ∀ t, HasDerivAt v (1-2*m t^3) t)
    (he : ∀ t, v t^2+m t^4-2*m t=1)
    (pm : Function.Periodic m T) (pv : Function.Periodic v T) : RigidityBlochInvariant m T where
  P t := Polynomial.C (m t)*Polynomial.X^2-Polynomial.C (1/4)
  Q t := Polynomial.C (-v t/2)*Polynomial.X
  R t := Polynomial.X^3-Polynomial.C (m t^2/2)*Polynomial.X
  positive_norm t k := by
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_pow]
    calc
      0 < k^6+k^2/4+1/16 := forced_cubic_positive k
      _ = (m t*k^2-1/4)^2+(-v t*k/2)^2+(k^3-m t^2*k/2)^2 :=
        (forced_cubic_norm (m t) (v t) k (he t)).symm
      _ = _ := by ring
  periodic_P t := by
    change Polynomial.C (m (t+T))*Polynomial.X^2-Polynomial.C (1/4) = _
    rw [pm t]
  periodic_Q t := by
    change Polynomial.C (-v (t+T)/2)*Polynomial.X = _
    rw [pv t]
  periodic_R t := by
    change Polynomial.X^3-Polynomial.C (m (t+T)^2/2)*Polynomial.X = _
    rw [pm t]
  exact_bloch k t := by
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_pow]
    constructor
    · convert ((hm t).mul_const (k^2)).sub_const (1/4) using 1 ; ring
    constructor
    · convert (((hv t).neg.div_const 2).mul_const k) using 1 ; ring
    · convert (hasDerivAt_const t (k^3)).sub ((((hm t).pow 2).div_const 2).mul_const k) using 1 ; ring

theorem forced_cubic_global_primitive (m v : ℝ → ℝ) (T : ℝ)
    (hm : ∀ t, HasDerivAt m (v t) t)
    (hv : ∀ t, HasDerivAt v (1-2*m t^3) t)
    (he : ∀ t, v t^2+m t^4-2*m t=1)
    (pm : Function.Periodic m T) (pv : Function.Periodic v T)
    (h0 : m 0=0) (t : ℝ) :
    let I := forcedCubicFrame m v T hm hv he pm pv
    PrimitiveBlochTriple (I.P t) (I.Q t) (I.R t) := by
  dsimp only
  apply (bloch_global_primitive_iff (forcedCubicFrame m v T hm hv he pm pv) 0 t).mp
  refine ⟨Polynomial.C (-4),0,0,?_⟩
  change Polynomial.C (-4)*(Polynomial.C (m 0)*Polynomial.X^2-Polynomial.C (1/4)) + _ + _ = 1
  rw [h0]
  simp only [Polynomial.C_0, zero_mul, zero_sub, add_zero, mul_neg, ← Polynomial.C_mul, ← Polynomial.C_neg]
  norm_num

theorem forced_cubic_periodic_certificate (m v : ℝ → ℝ) (a b : ℝ)
    (hm : ∀ t, HasDerivAt m (v t) t)
    (hv : ∀ t, HasDerivAt v (1-2*m t^3) t)
    (he : ∀ t, v t^2+m t^4-2*m t=1)
    (h0 : m 0=0) (h1 : v 0=1)
    (hab : a < b) (ha : v a=0) (hb : v b=0) :
    ∃ T : ℝ, 0 < T ∧ Function.Periodic m T ∧
      (¬ ∃ C K L : ℝ, ∀ t, v t^2=C-K*m t^2-L*m t^4) ∧
      ∃ I : RigidityBlochInvariant m T, ∀ t, PrimitiveBlochTriple (I.P t) (I.Q t) (I.R t) := by
  obtain ⟨T,hT,pm,pv⟩ := forced_rest_period m v a b hm hv he hab ha hb
  exact ⟨T,hT,pm,forced_excludes_friedmann m v hm hv he h0 h1,
    forcedCubicFrame m v T hm hv he pm pv,
    fun t => forced_cubic_global_primitive m v T hm hv he pm pv h0 t⟩

-- R138: unconditional turning points and periodic realization.
theorem forced_slope (f g : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (h : ∀ t, HasDerivAt f (g t) t) :
    ∃ t ∈ Ioo a b, f b-f a=g t*(b-a) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr (fun t => (h t).continuousAt)
  obtain ⟨t,ht,hs⟩ := exists_deriv_eq_slope f hab hc.continuousOn
    (fun t _ => (h t).differentiableAt.differentiableWithinAt)
  rw [(h t).deriv] at hs
  exact ⟨t,ht,((eq_div_iff (ne_of_gt (sub_pos.mpr hab))).mp hs).symm⟩

theorem forced_bounds (m v : ℝ → ℝ) (he : ∀ t, v t^2+m t^4-2*m t=1) (t : ℝ) :
    |m t| ≤ 2 ∧ |v t| ≤ 2 := by
  have H : m t^2+v t^2 ≤ 3 := by
    nlinarith [he t, sq_nonneg (m t^2-1), sq_nonneg (m t-1)]
  exact ⟨abs_le.mpr ⟨by nlinarith [sq_nonneg (v t)], by nlinarith [sq_nonneg (v t)]⟩,
    abs_le.mpr ⟨by nlinarith [sq_nonneg (m t)], by nlinarith [sq_nonneg (m t)]⟩⟩

theorem forced_forward_rest (m v : ℝ → ℝ)
    (hm : ∀ t, HasDerivAt m (v t) t)
    (hv : ∀ t, HasDerivAt v (1-2*m t^3) t)
    (he : ∀ t, v t^2+m t^4-2*m t=1) (h0 : m 0=0) (h1 : v 0=1) :
    ∃ b : ℝ, 0 < b ∧ v b=0 := by
  by_contra! hn
  have hc : Continuous v := continuous_iff_continuousAt.mpr (fun t => (hv t).continuousAt)
  have hp (t : ℝ) (ht : 0 < t) : 0 < v t := by
    by_contra! h
    obtain ⟨r,hr,hz⟩ := intermediate_value_Icc' ht.le hc.continuousOn
      (show (0:ℝ) ∈ Icc (v t) (v 0) from ⟨h,by rw [h1]; norm_num⟩)
    have hrp : 0 < r := by
      by_contra! hh
      have e : r=0 := le_antisymm hh hr.1
      rw [e,h1] at hz
      norm_num at hz
    exact hn r hrp hz
  have inc (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) : m a < m b := by
    obtain ⟨t,ht,hs⟩ := forced_slope m v a b hab hm
    have H := mul_pos (hp t (lt_of_le_of_lt ha ht.1)) (sub_pos.mpr hab)
    linarith
  have reach : ∃ a : ℝ, 0 < a ∧ 1 ≤ m a := by
    by_contra! h
    obtain ⟨t,ht,hs⟩ := forced_slope m v 0 2 (by norm_num) hm
    have hmpos := inc 0 t le_rfl ht.1
    rw [h0] at hmpos hs
    have hmt := h t ht.1
    have hsquare : m t^2 ≤ 1 := by nlinarith
    have hfour : m t^4 ≤ m t^2 := by nlinarith [mul_nonneg (sq_nonneg (m t)) (sub_nonneg.mpr hsquare)]
    have hvpos := hp t ht.1
    have hvone : 1 ≤ v t := by nlinarith [he t]
    have H := h 2 (by norm_num)
    linarith
  obtain ⟨a,ha,hma⟩ := reach
  obtain ⟨t,ht,hs⟩ := forced_slope v (fun s => 1-2*m s^3) a (a+3) (by linarith) hv
  have hmt : 1 ≤ m t := hma.trans (inc a t ha.le ht.1).le
  have hcub : 1 ≤ m t^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hmt) (sq_nonneg (m t)), sq_nonneg (m t-1)]
  have hb := (abs_le.mp (forced_bounds m v he a).2).2
  have hvp := hp (a+3) (by linarith)
  have hd : a+3-a=3 := by ring
  rw [hd] at hs
  linarith

theorem forced_backward_rest (m v : ℝ → ℝ)
    (hm : ∀ t, HasDerivAt m (v t) t)
    (hv : ∀ t, HasDerivAt v (1-2*m t^3) t) (h0 : m 0=0) (h1 : v 0=1) :
    ∃ a : ℝ, a < 0 ∧ v a=0 := by
  by_contra! hn
  have hc : Continuous v := continuous_iff_continuousAt.mpr (fun t => (hv t).continuousAt)
  have hp (t : ℝ) (ht : t < 0) : 0 < v t := by
    by_contra! h
    obtain ⟨r,hr,hz⟩ := intermediate_value_Icc ht.le hc.continuousOn
      (show (0:ℝ) ∈ Icc (v t) (v 0) from ⟨h,by rw [h1]; norm_num⟩)
    have hrn : r < 0 := by
      by_contra! hh
      have e : r=0 := le_antisymm hr.2 hh
      rw [e,h1] at hz
      norm_num at hz
    exact hn r hrn hz
  have mn (t : ℝ) (ht : t < 0) : m t < 0 := by
    obtain ⟨r,hr,hs⟩ := forced_slope m v t 0 ht hm
    have H := mul_pos (hp r hr.2) (sub_pos.mpr ht)
    rw [h0] at hs
    linarith
  obtain ⟨t,ht,hs⟩ := forced_slope v (fun s => 1-2*m s^3) (-2) 0 (by norm_num) hv
  have H : m t^3 ≤ 0 := by nlinarith [mul_nonpos_of_nonpos_of_nonneg (mn t ht.2).le (sq_nonneg (m t))]
  have hp' := hp (-2) (by norm_num)
  rw [h1] at hs
  norm_num at hs
  linarith

theorem forced_periodic_global_counterexample :
    ∃ m v : ℝ → ℝ, ∃ T : ℝ, 0 < T ∧ m 0=0 ∧ v 0=1 ∧
      (∀ t, HasDerivAt m (v t) t) ∧ Function.Periodic m T ∧
      (¬ ∃ C K L : ℝ, ∀ t, v t^2=C-K*m t^2-L*m t^4) ∧
      ∃ I : RigidityBlochInvariant m T, ∀ t, PrimitiveBlochTriple (I.P t) (I.Q t) (I.R t) := by
  obtain ⟨m,v,h0,h1,hm,hv,he⟩ := forced_global_crossing
  obtain ⟨a,ha,hva⟩ := forced_backward_rest m v hm hv h0 h1
  obtain ⟨b,hb,hvb⟩ := forced_forward_rest m v hm hv he h0 h1
  obtain ⟨T,hT,hp,hn,I,hI⟩ := forced_cubic_periodic_certificate m v a b hm hv he h0 h1 (ha.trans hb) hva hvb
  exact ⟨m,v,T,hT,h0,h1,hm,hp,hn,I,hI⟩

-- R139: normalized periodic Bloch dynamics and projector identities.
theorem bloch_unit_periodic_dynamics {M : ℝ → ℝ} {T : ℝ}
    (I : RigidityBlochInvariant M T) (k : ℝ) :
    ∃ p q r : ℝ → ℝ, Function.Periodic p T ∧ Function.Periodic q T ∧
      Function.Periodic r T ∧ (∀ t, p t^2+q t^2+r t^2=1) ∧
      (∀ t, HasDerivAt p (-2*k*q t) t) ∧
      (∀ t, HasDerivAt q (2*k*p t-2*M t*r t) t) ∧
      (∀ t, HasDerivAt r (2*M t*q t) t) := by
  let S := ((I.P 0).eval k)^2+((I.Q 0).eval k)^2+((I.R 0).eval k)^2
  let d := Real.sqrt S
  have hS : 0 < S := I.positive_norm 0 k
  have hd : d ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hS)
  have hd2 : d^2=S := Real.sq_sqrt hS.le
  refine ⟨fun t => (I.P t).eval k/d, fun t => (I.Q t).eval k/d,
    fun t => (I.R t).eval k/d, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    change (I.P (t+T)).eval k/d = (I.P t).eval k/d
    rw [I.periodic_P t]
  · intro t
    change (I.Q (t+T)).eval k/d = (I.Q t).eval k/d
    rw [I.periodic_Q t]
  · intro t
    change (I.R (t+T)).eval k/d = (I.R t).eval k/d
    rw [I.periodic_R t]
  · intro t
    have H := bloch_norm_conserved I k t 0
    change ((I.P t).eval k)^2+((I.Q t).eval k)^2+((I.R t).eval k)^2=S at H
    calc
      ((I.P t).eval k/d)^2+((I.Q t).eval k/d)^2+((I.R t).eval k/d)^2 =
          (((I.P t).eval k)^2+((I.Q t).eval k)^2+((I.R t).eval k)^2)/d^2 := by ring
      _ = 1 := by rw [H, ← hd2]; exact div_self (pow_ne_zero 2 hd)
  · intro t
    have H := ((I.exact_bloch k t).1).div_const d
    convert H using 1 ; ring
  · intro t
    have H := ((I.exact_bloch k t).2.1).div_const d
    convert H using 1 ; ring
  · intro t
    have H := ((I.exact_bloch k t).2.2).div_const d
    convert H using 1 ; ring

theorem bloch_unit_projector_entries (p q r : ℝ) (h : p^2+q^2+r^2=1) :
    (1+r)/2+(1-r)/2=1 ∧
    ((1+r)/2)^2+(p/2)^2+(q/2)^2=(1+r)/2 ∧
    ((1-r)/2)^2+(p/2)^2+(q/2)^2=(1-r)/2 ∧
    (1+r)/2*(1-r)/2-(p/2)^2-(q/2)^2=0 ∧
    0 ≤ (1+r)/2 ∧ 0 ≤ (1-r)/2 := by
  have hr : r^2 ≤ 1 := by nlinarith [sq_nonneg p,sq_nonneg q]
  refine ⟨by ring,by nlinarith,by nlinarith,by nlinarith,?_,?_⟩
  · nlinarith [sq_nonneg (r+1)]
  · nlinarith [sq_nonneg (r-1)]

theorem bloch_unit_projector_dynamics (M p q r : ℝ → ℝ) (k t : ℝ)
    (hp : HasDerivAt p (-2*k*q t) t)
    (hq : HasDerivAt q (2*k*p t-2*M t*r t) t)
    (hr : HasDerivAt r (2*M t*q t) t) :
    HasDerivAt (fun s => (1+r s)/2) (M t*q t) t ∧
    HasDerivAt (fun s => p s/2) (-k*q t) t ∧
    HasDerivAt (fun s => q s/2) (k*p t-M t*r t) t := by
  constructor
  · convert ((hr.const_add 1).div_const 2) using 1; ring
  constructor
  · convert (hp.div_const 2) using 1; ring
  · convert (hq.div_const 2) using 1; ring

theorem forced_periodic_unit_counterexample :
    ∃ m v : ℝ → ℝ, ∃ T : ℝ, 0 < T ∧ m 0=0 ∧ v 0=1 ∧
      (∀ t, HasDerivAt m (v t) t) ∧ Function.Periodic m T ∧
      (¬ ∃ C K L : ℝ, ∀ t, v t^2=C-K*m t^2-L*m t^4) ∧
      (∀ k : ℝ, ∃ p q r : ℝ → ℝ, Function.Periodic p T ∧ Function.Periodic q T ∧
        Function.Periodic r T ∧ (∀ t, p t^2+q t^2+r t^2=1) ∧
        (∀ t, HasDerivAt p (-2*k*q t) t) ∧
        (∀ t, HasDerivAt q (2*k*p t-2*m t*r t) t) ∧
        (∀ t, HasDerivAt r (2*m t*q t) t)) := by
  obtain ⟨m,v,T,hT,h0,h1,hm,hp,hn,I,_⟩ := forced_periodic_global_counterexample
  exact ⟨m,v,T,hT,h0,h1,hm,hp,hn,fun k => bloch_unit_periodic_dynamics I k⟩

-- R141: smoothness bootstrap and quantitative ultraviolet control.
theorem forced_finite_smoothness (m v : ℝ → ℝ)
    (hm : ∀ t, HasDerivAt m (v t) t)
    (hv : ∀ t, HasDerivAt v (1-2*m t^3) t) (n : ℕ) :
    ContDiff ℝ n m ∧ ContDiff ℝ n v := by
  have dm : Differentiable ℝ m := fun t => (hm t).differentiableAt
  have dv : Differentiable ℝ v := fun t => (hv t).differentiableAt
  have em : deriv m = v := funext fun t => (hm t).deriv
  have ev : deriv v = (fun t => 1-2*m t^3) := funext fun t => (hv t).deriv
  induction n with
  | zero => exact ⟨contDiff_zero.mpr dm.continuous, contDiff_zero.mpr dv.continuous⟩
  | succ n ih =>
    have H : ContDiff ℝ n (fun t => 1-2*m t^3) :=
      contDiff_const.sub (contDiff_const.mul (ih.1.pow 3))
    constructor
    · push_cast
      apply contDiff_succ_iff_deriv.mpr
      refine ⟨dm, by simp, ?_⟩
      rw [em]
      exact ih.2
    · push_cast
      apply contDiff_succ_iff_deriv.mpr
      refine ⟨dv, by simp, ?_⟩
      rw [ev]
      exact H

theorem forced_uv_denominator (k : ℝ) (hk : 1 ≤ k) :
    k^3 ≤ Real.sqrt (k^6+k^2/4+1/16) := by
  have h : 0 ≤ k^6+k^2/4+1/16 := (forced_cubic_positive k).le
  have hs := Real.sq_sqrt h
  have hd := Real.sqrt_nonneg (k^6+k^2/4+1/16)
  have hk3 : 0 ≤ k^3 := pow_nonneg (by linarith) _
  by_contra! hn
  have H := mul_pos (sub_pos.mpr hn) (show 0 < k^3+Real.sqrt (k^6+k^2/4+1/16) from add_pos_of_pos_of_nonneg (pow_pos (by linarith : 0 < k) 3) hd)
  nlinarith [sq_nonneg k]

theorem forced_uv_transverse (m v k : ℝ) (hk : 1 ≤ k) :
    |(m*k^2-1/4)/Real.sqrt (k^6+k^2/4+1/16)| ≤ (|m|+1/4)/k ∧
    |(-v*k/2)/Real.sqrt (k^6+k^2/4+1/16)| ≤ |v|/(2*k^2) := by
  let d := Real.sqrt (k^6+k^2/4+1/16)
  have hd : 0 < d := Real.sqrt_pos.2 (forced_cubic_positive k)
  have hdk : k^3 ≤ d := forced_uv_denominator k hk
  have kp : 0 < k := by linarith
  have k2 : 1 ≤ k^2 := by nlinarith
  constructor
  · change |(m*k^2-1/4)/d| ≤ _
    rw [abs_div, abs_of_pos hd]
    apply (div_le_div_iff₀ hd kp).2
    have H := abs_sub (m*k^2) (1/4 : ℝ)
    rw [abs_mul, abs_of_nonneg (sq_nonneg k), abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)] at H
    have A := mul_le_mul_of_nonneg_right H kp.le
    have B := mul_le_mul_of_nonneg_left hdk (show 0 ≤ |m|+1/4 from by positivity)
    have C := mul_nonneg (show 0 ≤ k^2-1 from by linarith) kp.le
    nlinarith
  · change |(-v*k/2)/d| ≤ _
    rw [abs_div, abs_of_pos hd, abs_div, abs_mul, abs_neg, abs_of_pos kp, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    apply (div_le_div_iff₀ hd (show 0 < 2*k^2 from by positivity)).2
    have H := mul_le_mul_of_nonneg_left hdk (abs_nonneg v)
    nlinarith

-- R143: reciprocal spectral chart and normalized invariant transfer.
theorem forced_reciprocal_norm (m v z : ℝ) (he : v^2+m^4-2*m=1) :
    (m*z-z^3/4)^2+(-v*z^2/2)^2+(1-m^2*z^2/2)^2 =
      1+z^4/4+z^6/16 := by
  linear_combination (z^4/4)*he

theorem forced_reciprocal_positive (z : ℝ) : 0 < 1+z^4/4+z^6/16 := by
  positivity

theorem forced_reciprocal_radius (z : ℝ) : 1 ≤ Real.sqrt (1+z^4/4+z^6/16) := by
  have h := Real.sq_sqrt (forced_reciprocal_positive z).le
  have hn := Real.sqrt_nonneg (1+z^4/4+z^6/16)
  by_contra! H
  nlinarith [mul_nonneg hn (sub_nonneg.mpr H.le), sq_nonneg (z^2), sq_nonneg (z^3)]

theorem forced_reciprocal_zero (m v : ℝ) :
    (m*0-0^3/4)/Real.sqrt (1+(0:ℝ)^4/4+0^6/16)=0 ∧
    (-v*0^2/2)/Real.sqrt (1+(0:ℝ)^4/4+0^6/16)=0 ∧
    (1-m^2*0^2/2)/Real.sqrt (1+(0:ℝ)^4/4+0^6/16)=1 := by
  norm_num

theorem forced_reciprocal_unit (m v z : ℝ) (he : v^2+m^4-2*m=1) :
    ((m*z-z^3/4)/Real.sqrt (1+z^4/4+z^6/16))^2+
    ((-v*z^2/2)/Real.sqrt (1+z^4/4+z^6/16))^2+
    ((1-m^2*z^2/2)/Real.sqrt (1+z^4/4+z^6/16))^2=1 := by
  let d := Real.sqrt (1+z^4/4+z^6/16)
  change ((m*z-z^3/4)/d)^2+((-v*z^2/2)/d)^2+((1-m^2*z^2/2)/d)^2=1
  calc
    _ = ((m*z-z^3/4)^2+(-v*z^2/2)^2+(1-m^2*z^2/2)^2)/d^2 := by ring
    _ = 1 := by
      rw [forced_reciprocal_norm m v z he]
      change (1+z^4/4+z^6/16)/(Real.sqrt (1+z^4/4+z^6/16))^2=1
      rw [Real.sq_sqrt (forced_reciprocal_positive z).le]
      exact div_self (ne_of_gt (forced_reciprocal_positive z))

theorem forced_reciprocal_dynamics (m v : ℝ → ℝ) (z t : ℝ)
    (hm : HasDerivAt m (v t) t) (hv : HasDerivAt v (1-2*m t^3) t) :
    HasDerivAt (fun s => m s*z-z^3/4) (v t*z) t ∧
    HasDerivAt (fun s => -v s*z^2/2) (-(1-2*m t^3)*z^2/2) t ∧
    HasDerivAt (fun s => 1-m s^2*z^2/2) (-m t*v t*z^2) t := by
  refine ⟨(hm.mul_const z).sub_const _, (hv.neg.mul_const (z^2)).div_const 2, ?_⟩
  convert (hasDerivAt_const t (1:ℝ)).sub (((hm.pow 2).mul_const (z^2)).div_const 2) using 1; ring

theorem forced_reciprocal_smooth (m v : ℝ → ℝ) (z : ℝ) (n : ℕ)
    (hm : ∀ t, HasDerivAt m (v t) t) (hv : ∀ t, HasDerivAt v (1-2*m t^3) t) :
    ContDiff ℝ n (fun t => m t*z-z^3/4) ∧
    ContDiff ℝ n (fun t => -v t*z^2/2) ∧
    ContDiff ℝ n (fun t => 1-m t^2*z^2/2) := by
  obtain ⟨a,b⟩ := forced_finite_smoothness m v hm hv n
  exact ⟨(a.mul contDiff_const).sub contDiff_const,
    (b.neg.mul contDiff_const).div_const 2,
    contDiff_const.sub (((a.pow 2).mul contDiff_const).div_const 2)⟩

theorem forced_reciprocal_periodic (m v : ℝ → ℝ) (T z : ℝ)
    (hm : Function.Periodic m T) (hv : Function.Periodic v T) :
    Function.Periodic (fun t => m t*z-z^3/4) T ∧
    Function.Periodic (fun t => -v t*z^2/2) T ∧
    Function.Periodic (fun t => 1-m t^2*z^2/2) T := by
  refine ⟨?_,?_,?_⟩
  · intro t
    change m (t+T)*z-z^3/4=m t*z-z^3/4
    rw [hm t]
  · intro t
    change -v (t+T)*z^2/2= -v t*z^2/2
    rw [hv t]
  · intro t
    change 1-m (t+T)^2*z^2/2=1-m t^2*z^2/2
    rw [hm t]

theorem forced_reciprocal_scaling (m v k : ℝ) (hk : 0 < k) :
    m*k^2-1/4=k^3*(m*k⁻¹-(k⁻¹)^3/4) ∧
    -v*k/2=k^3*(-v*(k⁻¹)^2/2) ∧
    k^3-m^2*k/2=k^3*(1-m^2*(k⁻¹)^2/2) := by
  have h := ne_of_gt hk
  constructor
  · field_simp
  constructor
  · field_simp
  · field_simp

theorem forced_reciprocal_radius_scaling (k : ℝ) (hk : 0 < k) :
    Real.sqrt (k^6+k^2/4+1/16)=k^3*Real.sqrt (1+(k⁻¹)^4/4+(k⁻¹)^6/16) := by
  have h : k^6+k^2/4+1/16=(k^3)^2*(1+(k⁻¹)^4/4+(k⁻¹)^6/16) := by
    field_simp
  rw [h, Real.sqrt_mul (sq_nonneg (k^3)), Real.sqrt_sq (pow_nonneg hk.le 3)]

theorem forced_reciprocal_projector_match (m v k : ℝ) (hk : 0 < k) :
    (m*k^2-1/4)/Real.sqrt (k^6+k^2/4+1/16)=
      (m*k⁻¹-(k⁻¹)^3/4)/Real.sqrt (1+(k⁻¹)^4/4+(k⁻¹)^6/16) ∧
    (-v*k/2)/Real.sqrt (k^6+k^2/4+1/16)=
      (-v*(k⁻¹)^2/2)/Real.sqrt (1+(k⁻¹)^4/4+(k⁻¹)^6/16) ∧
    (k^3-m^2*k/2)/Real.sqrt (k^6+k^2/4+1/16)=
      (1-m^2*(k⁻¹)^2/2)/Real.sqrt (1+(k⁻¹)^4/4+(k⁻¹)^6/16) := by
  obtain ⟨a,b,c⟩ := forced_reciprocal_scaling m v k hk
  rw [forced_reciprocal_radius_scaling k hk,a,b,c]
  have h := pow_ne_zero 3 (ne_of_gt hk)
  exact ⟨mul_div_mul_left _ _ h,mul_div_mul_left _ _ h,mul_div_mul_left _ _ h⟩

theorem forced_smooth_periodic_counterexample :
    ∃ m v : ℝ → ℝ, ∃ T : ℝ, 0<T ∧ m 0=0 ∧ v 0=1 ∧
      (∀ t, HasDerivAt m (v t) t) ∧ (∀ t, HasDerivAt v (1-2*m t^3) t) ∧
      (∀ t, v t^2+m t^4-2*m t=1) ∧ Function.Periodic m T ∧ Function.Periodic v T ∧
      (∀ n : ℕ, ContDiff ℝ n m ∧ ContDiff ℝ n v) ∧
      (¬ ∃ C K L : ℝ, ∀ t, v t^2=C-K*m t^2-L*m t^4) ∧
      ∃ I : RigidityBlochInvariant m T, ∀ t, PrimitiveBlochTriple (I.P t) (I.Q t) (I.R t) := by
  obtain ⟨m,v,h0,h1,hm,hv,he⟩ := forced_global_crossing
  obtain ⟨a,ha,hva⟩ := forced_backward_rest m v hm hv h0 h1
  obtain ⟨b,hb,hvb⟩ := forced_forward_rest m v hm hv he h0 h1
  obtain ⟨T,hT,pm,pv⟩ := forced_rest_period m v a b hm hv he (ha.trans hb) hva hvb
  exact ⟨m,v,T,hT,h0,h1,hm,hv,he,pm,pv,forced_finite_smoothness m v hm hv,
    forced_excludes_friedmann m v hm hv he h0 h1,forcedCubicFrame m v T hm hv he pm pv,
    fun t => forced_cubic_global_primitive m v T hm hv he pm pv h0 t⟩


-- R145: joint reciprocal regularity and exact normalized dynamics.
abbrev RigiditySmoothOrder := ((⊤ : ENat) : WithTop ENat)

theorem forced_infinite_smoothness (m v : ℝ → ℝ)
    (hm : ∀ t, HasDerivAt m (v t) t) (hv : ∀ t, HasDerivAt v (1-2*m t^3) t) :
    ContDiff ℝ RigiditySmoothOrder m ∧ ContDiff ℝ RigiditySmoothOrder v := by
  constructor
  · exact contDiff_iff_forall_nat_le.mpr (fun n _ => (forced_finite_smoothness m v hm hv n).1)
  · exact contDiff_iff_forall_nat_le.mpr (fun n _ => (forced_finite_smoothness m v hm hv n).2)

theorem forced_joint_reciprocal_smooth (m v : ℝ → ℝ)
    (hm : ∀ t, HasDerivAt m (v t) t) (hv : ∀ t, HasDerivAt v (1-2*m t^3) t) :
    ContDiff ℝ RigiditySmoothOrder (fun p : ℝ × ℝ => m p.2*p.1-p.1^3/4) ∧
    ContDiff ℝ RigiditySmoothOrder (fun p : ℝ × ℝ => -v p.2*p.1^2/2) ∧
    ContDiff ℝ RigiditySmoothOrder (fun p : ℝ × ℝ => 1-m p.2^2*p.1^2/2) := by
  obtain ⟨a,b⟩ := forced_infinite_smoothness m v hm hv
  have A := a.comp (contDiff_snd : ContDiff ℝ RigiditySmoothOrder (Prod.snd : ℝ × ℝ → ℝ))
  have B := b.comp (contDiff_snd : ContDiff ℝ RigiditySmoothOrder (Prod.snd : ℝ × ℝ → ℝ))
  exact ⟨(A.mul contDiff_fst).sub ((contDiff_fst.pow 3).div_const 4),
    (B.neg.mul (contDiff_fst.pow 2)).div_const 2,
    contDiff_const.sub (((A.pow 2).mul (contDiff_fst.pow 2)).div_const 2)⟩

theorem forced_joint_radius_smooth :
    ContDiff ℝ RigiditySmoothOrder (fun p : ℝ × ℝ => Real.sqrt (1+p.1^4/4+p.1^6/16)) := by
  have H : ContDiff ℝ RigiditySmoothOrder (fun p : ℝ × ℝ => 1+p.1^4/4+p.1^6/16) :=
    (contDiff_const.add ((contDiff_fst.pow 4).div_const 4)).add ((contDiff_fst.pow 6).div_const 16)
  exact H.sqrt (fun p => ne_of_gt (forced_reciprocal_positive p.1))

theorem forced_joint_normalized_smooth (m v : ℝ → ℝ)
    (hm : ∀ t, HasDerivAt m (v t) t) (hv : ∀ t, HasDerivAt v (1-2*m t^3) t) :
    ContDiff ℝ RigiditySmoothOrder (fun p : ℝ × ℝ => (m p.2*p.1-p.1^3/4)/Real.sqrt (1+p.1^4/4+p.1^6/16)) ∧
    ContDiff ℝ RigiditySmoothOrder (fun p : ℝ × ℝ => (-v p.2*p.1^2/2)/Real.sqrt (1+p.1^4/4+p.1^6/16)) ∧
    ContDiff ℝ RigiditySmoothOrder (fun p : ℝ × ℝ => (1-m p.2^2*p.1^2/2)/Real.sqrt (1+p.1^4/4+p.1^6/16)) := by
  obtain ⟨a,b,c⟩ := forced_joint_reciprocal_smooth m v hm hv
  have h (p : ℝ × ℝ) : Real.sqrt (1+p.1^4/4+p.1^6/16) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 (forced_reciprocal_positive p.1))
  exact ⟨a.div forced_joint_radius_smooth h,b.div forced_joint_radius_smooth h,c.div forced_joint_radius_smooth h⟩

theorem forced_reciprocal_tail (m : ℝ → ℝ) (hm : Continuous m) :
    ∃ g : ℝ × ℝ → ℝ, Continuous g ∧ ∀ p, 1-m p.2^2*p.1^2/2=1+p.1*g p := by
  refine ⟨fun p => -m p.2^2*p.1/2, (((hm.comp continuous_snd).pow 2).neg.mul continuous_fst).div_const 2, ?_⟩
  intro p
  ring

theorem forced_reciprocal_exact (m v : ℝ → ℝ) (z t : ℝ)
    (hm : HasDerivAt m (v t) t) (hv : HasDerivAt v (1-2*m t^3) t) :
    HasDerivAt (fun s => (m s*z-z^3/4)/Real.sqrt (1+z^4/4+z^6/16)) (v t*z/Real.sqrt (1+z^4/4+z^6/16)) t ∧
    HasDerivAt (fun s => (-v s*z^2/2)/Real.sqrt (1+z^4/4+z^6/16)) (-(1-2*m t^3)*z^2/2/Real.sqrt (1+z^4/4+z^6/16)) t ∧
    HasDerivAt (fun s => (1-m s^2*z^2/2)/Real.sqrt (1+z^4/4+z^6/16)) (-m t*v t*z^2/Real.sqrt (1+z^4/4+z^6/16)) t := by
  obtain ⟨a,b,c⟩ := forced_reciprocal_dynamics m v z t hm hv
  exact ⟨a.div_const _,b.div_const _,c.div_const _⟩

theorem forced_reciprocal_desingularized (m v z : ℝ) :
    z*(v*z) = -2*(-v*z^2/2) ∧
    z*(-(1-2*m^3)*z^2/2)=2*(m*z-z^3/4)-2*z*m*(1-m^2*z^2/2) ∧
    -m*v*z^2=2*m*(-v*z^2/2) := by
  exact ⟨by ring,by ring,by ring⟩

theorem forced_reciprocal_normalized_desingularized (m v z : ℝ) :
    let d := Real.sqrt (1+z^4/4+z^6/16)
    z*(v*z/d) = -2*((-v*z^2/2)/d) ∧
    z*(-(1-2*m^3)*z^2/2/d)=2*((m*z-z^3/4)/d)-2*z*m*((1-m^2*z^2/2)/d) ∧
    -m*v*z^2/d=2*m*((-v*z^2/2)/d) := by
  dsimp only
  exact ⟨by ring,by ring,by ring⟩

theorem forced_reciprocal_uniform_longitudinal (m v : ℝ → ℝ)
    (he : ∀ t, v t^2+m t^4-2*m t=1) (z t : ℝ) (hz : |z| ≤ 1/2) :
    1/2 ≤ 1-m t^2*z^2/2 := by
  have H := (forced_bounds m v he t).1
  have A : m t^2 ≤ 4 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (m t)]
  have B : z^2 ≤ 1/4 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg z]
  have C := mul_le_mul A B (sq_nonneg z) (by norm_num : (0:ℝ) ≤ 4)
  linarith

theorem forced_reciprocal_radius_defect (z : ℝ) :
    0 ≤ Real.sqrt (1+z^4/4+z^6/16)-1 ∧
    (Real.sqrt (1+z^4/4+z^6/16)-1)*(Real.sqrt (1+z^4/4+z^6/16)+1)=z^4/4+z^6/16 := by
  refine ⟨sub_nonneg.mpr (forced_reciprocal_radius z),?_⟩
  nlinarith [Real.sq_sqrt (forced_reciprocal_positive z).le]

theorem forced_reciprocal_radius_defect_bound (z : ℝ) :
    Real.sqrt (1+z^4/4+z^6/16)-1 ≤ z^4/4+z^6/16 := by
  obtain ⟨h,e⟩ := forced_reciprocal_radius_defect z
  have H := mul_nonneg h (Real.sqrt_nonneg (1+z^4/4+z^6/16))
  nlinarith

-- R147: explicit normalized polynomial interface, without recompiling FHT.
structure RigidityNormalizedInvariant (M : ℝ → ℝ) (T : ℝ) where
  inv : RigidityBlochInvariant M T
  d : ℕ
  degree_le : ∀ t, (inv.P t).natDegree ≤ d ∧ (inv.Q t).natDegree ≤ d ∧
    (inv.R t).natDegree ≤ d
  leading : ∀ t, (inv.R t).coeff d = 1
  coeff_smooth : ∀ i, ContDiff ℝ RigiditySmoothOrder (fun t => (inv.P t).coeff i) ∧
    ContDiff ℝ RigiditySmoothOrder (fun t => (inv.Q t).coeff i) ∧
    ContDiff ℝ RigiditySmoothOrder (fun t => (inv.R t).coeff i)

section ForcedNormalization
attribute [local simp] Polynomial.coeff_sub Polynomial.coeff_C_mul Polynomial.coeff_X_pow Polynomial.coeff_X Polynomial.coeff_C

noncomputable def forcedNormalizedInvariant (m v : ℝ → ℝ) (T : ℝ)
    (hm : ∀ t, HasDerivAt m (v t) t)
    (hv : ∀ t, HasDerivAt v (1-2*m t^3) t)
    (he : ∀ t, v t^2+m t^4-2*m t=1)
    (pm : Function.Periodic m T) (pv : Function.Periodic v T) :
    RigidityNormalizedInvariant m T := by
  obtain ⟨hs,ht⟩ := forced_infinite_smoothness m v hm hv
  refine ⟨forcedCubicFrame m v T hm hv he pm pv, 3, ?_, ?_, ?_⟩
  · intro t
    change (Polynomial.C (m t)*Polynomial.X^2-Polynomial.C (1/4)).natDegree ≤ 3 ∧
      (Polynomial.C (-v t/2)*Polynomial.X).natDegree ≤ 3 ∧
      (Polynomial.X^3-Polynomial.C (m t^2/2)*Polynomial.X).natDegree ≤ 3
    refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.2 (fun i hi => ?_),
      Polynomial.natDegree_le_iff_coeff_eq_zero.2 (fun i hi => ?_),
      Polynomial.natDegree_le_iff_coeff_eq_zero.2 (fun i hi => ?_)⟩
    all_goals
      have h0 : i ≠ 0 := by omega
      have h1 : i ≠ 1 := by omega
      have h2 : i ≠ 2 := by omega
      have h3 : i ≠ 3 := by omega
      have h0r := Ne.symm h0
      have h1r := Ne.symm h1
      have h2r := Ne.symm h2
      have h3r := Ne.symm h3
      simp [*]
  · intro t
    change (Polynomial.X^3-Polynomial.C (m t^2/2)*Polynomial.X).coeff 3 = 1
    norm_num
  · intro i
    change ContDiff ℝ RigiditySmoothOrder (fun t => (Polynomial.C (m t)*Polynomial.X^2-Polynomial.C (1/4)).coeff i) ∧
      ContDiff ℝ RigiditySmoothOrder (fun t => (Polynomial.C (-v t/2)*Polynomial.X).coeff i) ∧
      ContDiff ℝ RigiditySmoothOrder (fun t => (Polynomial.X^3-Polynomial.C (m t^2/2)*Polynomial.X).coeff i)
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    exact ⟨(hs.mul contDiff_const).sub contDiff_const,
      (ht.neg.div_const 2).mul contDiff_const,
      contDiff_const.sub (((hs.pow 2).div_const 2).mul contDiff_const)⟩

end ForcedNormalization

theorem forced_normalized_nonfriedmann :
    ∃ (m v : ℝ → ℝ) (T : ℝ), 0 < T ∧ ContDiff ℝ RigiditySmoothOrder m ∧
      Function.Periodic m T ∧ (∀ t, HasDerivAt m (v t) t) ∧
      m 0 = 0 ∧ v 0 = 1 ∧
      (¬ ∃ C K L : ℝ, ∀ t, v t^2=C-K*m t^2-L*m t^4) ∧
      Nonempty (RigidityNormalizedInvariant m T) := by
  obtain ⟨m,v,T,hT,h0,h1,hm,hv,he,pm,pv,_,hn,_,_⟩ := forced_smooth_periodic_counterexample
  exact ⟨m,v,T,hT,(forced_infinite_smoothness m v hm hv).1,pm,hm,h0,h1,hn,
    ⟨forcedNormalizedInvariant m v T hm hv he pm pv⟩⟩

-- The analytic transfer is an explicit hypothesis, not an axiom or a proved FHT result.
theorem forced_admissible_nonfriedmann_of_transfer
    (Admissible : (ℝ → ℝ) → ℝ → Prop)
    (forward : ∀ (m : ℝ → ℝ) (T : ℝ), 0 < T → ContDiff ℝ RigiditySmoothOrder m →
      Function.Periodic m T → Nonempty (RigidityNormalizedInvariant m T) → Admissible m T) :
    ∃ (m v : ℝ → ℝ) (T : ℝ), 0 < T ∧ ContDiff ℝ RigiditySmoothOrder m ∧
      Function.Periodic m T ∧ (∀ t, HasDerivAt m (v t) t) ∧
      m 0 = 0 ∧ v 0 = 1 ∧
      (¬ ∃ C K L : ℝ, ∀ t, v t^2=C-K*m t^2-L*m t^4) ∧
      Nonempty (RigidityNormalizedInvariant m T) ∧ Admissible m T := by
  obtain ⟨m,v,T,hT,hs,hp,hm,h0,h1,hn,hI⟩ := forced_normalized_nonfriedmann
  exact ⟨m,v,T,hT,hs,hp,hm,h0,h1,hn,hI,forward m T hT hs hp hI⟩


-- R149: formal adiabatic coefficient equations and uniqueness at every order.
-- These are coefficient identities, not a substitute for the analytic remainder theorem.
structure RigidityAdiabaticJet (m : ℝ → ℝ) where
  x : ℕ → ℝ → ℝ
  y : ℕ → ℝ → ℝ
  z : ℕ → ℝ → ℝ
  xzero : x 0 = 0
  yzero : y 0 = 0
  zzero : z 0 = 1
  xstep : ∀ n t, x (n+1) t = m t*z n t + deriv (y n) t/2
  ystep : ∀ n t, y (n+1) t = -deriv (x n) t/2
  zstep : ∀ n t, z (n+1) t = -(∑ i ∈ Finset.range n,
    (x (i+1) t*x (n-i) t + y (i+1) t*y (n-i) t + z (i+1) t*z (n-i) t))/2

theorem adiabatic_jet_unique (m : ℝ → ℝ) (A B : RigidityAdiabaticJet m) (n : ℕ) :
    A.x n = B.x n ∧ A.y n = B.y n ∧ A.z n = B.z n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact ⟨A.xzero.trans B.xzero.symm,A.yzero.trans B.yzero.symm,A.zzero.trans B.zzero.symm⟩
    | succ n =>
      obtain ⟨hx,hy,hz⟩ := ih n (Nat.lt_succ_self n)
      constructor
      · funext t
        rw [A.xstep,B.xstep,hy,hz]
      constructor
      · funext t
        rw [A.ystep,B.ystep,hx]
      · funext t
        rw [A.zstep,B.zstep]
        congr 2
        apply Finset.sum_congr rfl
        intro i hi
        have h := Finset.mem_range.mp hi
        obtain ⟨a,b,c⟩ := ih (i+1) (by omega)
        obtain ⟨d,e,f⟩ := ih (n-i) (by omega)
        rw [a,b,c,d,e,f]

theorem adiabatic_jet_first (m : ℝ → ℝ) (A : RigidityAdiabaticJet m) :
    A.x 1 = m ∧ A.y 1 = 0 ∧ A.z 1 = 0 := by
  constructor
  · funext t
    rw [show (1:ℕ)=0+1 by rfl,A.xstep,A.zzero,A.yzero]
    simp
  constructor
  · funext t
    rw [show (1:ℕ)=0+1 by rfl,A.ystep,A.xzero]
    simp
  · funext t
    rw [show (1:ℕ)=0+1 by rfl,A.zstep]
    simp

theorem adiabatic_jet_second (m : ℝ → ℝ) (A : RigidityAdiabaticJet m) (t : ℝ) :
    A.x 2 t = 0 ∧ A.y 2 t = -deriv m t/2 ∧ A.z 2 t = -m t^2/2 := by
  obtain ⟨hx,hy,hz⟩ := adiabatic_jet_first m A
  constructor
  · rw [show (2:ℕ)=1+1 by rfl,A.xstep,hy,hz]
    simp
  constructor
  · rw [show (2:ℕ)=1+1 by rfl,A.ystep,hx]
  · rw [show (2:ℕ)=1+1 by rfl,A.zstep]
    simp [hx,hy,hz,pow_two]

theorem adiabatic_jet_third_transverse (m v : ℝ → ℝ) (A : RigidityAdiabaticJet m)
    (hm : ∀ t, HasDerivAt m (v t) t) (hv : ∀ t, HasDerivAt v (1-2*m t^3) t) (t : ℝ) :
    A.x 3 t = -1/4 ∧ A.y 3 t = 0 := by
  have hx : A.x 2 = 0 := funext fun s => (adiabatic_jet_second m A s).1
  have hy : A.y 2 = fun s => -v s/2 := by
    funext s
    rw [(adiabatic_jet_second m A s).2.1,(hm s).deriv]
  constructor
  · have hd : deriv (A.y 2) t = -(1-2*m t^3)/2 := by
      rw [hy]
      exact (((hv t).neg).div_const 2).deriv
    calc
      A.x 3 t = m t * A.z 2 t + deriv (A.y 2) t / 2 := A.xstep 2 t
      _ = -1/4 := by
        rw [hd,(adiabatic_jet_second m A t).2.2]
        ring
  · rw [show (3:ℕ)=2+1 by rfl,A.ystep,hx]
    simp


-- R150: constructive polynomial approximation of the exact reciprocal normalization.
noncomputable def rigidityNewton (D : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => rigidityNewton D n * (1+(1-D*(rigidityNewton D n)^2)/2)

theorem rigidity_newton_defect (D p : ℝ) :
    1-D*(p*(1+(1-D*p^2)/2))^2 = (1-D*p^2)^2*(3+(1-D*p^2))/4 := by
  ring

theorem rigidity_newton_step_bound (D p : ℝ) (h : |1-D*p^2| ≤ 1) :
    |1-D*(p*(1+(1-D*p^2)/2))^2| ≤ |1-D*p^2|^2 := by
  rw [rigidity_newton_defect,abs_div,abs_mul,abs_pow]
  have he := abs_le.mp h
  have hq : |3+(1-D*p^2)| ≤ 4 := abs_le.mpr ⟨by linarith [he.1],by linarith [he.2]⟩
  rw [show |(4:ℝ)|=4 by norm_num]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<4)).2
  exact mul_le_mul_of_nonneg_left hq (sq_nonneg _)

theorem rigidity_newton_all_orders (D : ℝ) (h : |1-D| ≤ 1) (n : ℕ) :
    |1-D*(rigidityNewton D n)^2| ≤ |1-D|^(2^n) := by
  induction n with
  | zero => simp [rigidityNewton]
  | succ n ih =>
    simp only [rigidityNewton]
    have hb : |1-D|^(2^n) ≤ 1 := pow_le_one₀ (abs_nonneg _) h
    calc
      _ ≤ |1-D*(rigidityNewton D n)^2|^2 := rigidity_newton_step_bound D _ (ih.trans hb)
      _ ≤ (|1-D|^(2^n))^2 := pow_le_pow_left₀ (abs_nonneg _) ih 2
      _ = _ := by rw [← pow_mul,pow_succ]

theorem rigidity_newton_positive (D : ℝ) (h : |1-D| ≤ 1) (n : ℕ) :
    0 < rigidityNewton D n := by
  induction n with
  | zero => norm_num [rigidityNewton]
  | succ n ih =>
    simp only [rigidityNewton]
    have hb : |1-D|^(2^n) ≤ 1 := pow_le_one₀ (abs_nonneg _) h
    have he := (abs_le.mp ((rigidity_newton_all_orders D h n).trans hb)).1
    exact mul_pos ih (by linarith)

theorem rigidity_newton_inverse_error (D : ℝ) (hD : 1 ≤ D) (h : |1-D| ≤ 1) (n : ℕ) :
    |rigidityNewton D n-(Real.sqrt D)⁻¹| ≤ |1-D|^(2^n) := by
  have hd : 0 < Real.sqrt D := Real.sqrt_pos.2 (by linarith)
  have hs : (Real.sqrt D)^2 = D := Real.sq_sqrt (by linarith)
  have h1 : 1 ≤ Real.sqrt D := by nlinarith [Real.sqrt_nonneg D]
  have hp := rigidity_newton_positive D h n
  have he := rigidity_newton_all_orders D h n
  have eq : (rigidityNewton D n-(Real.sqrt D)⁻¹)*(D*rigidityNewton D n+Real.sqrt D) =
      -(1-D*(rigidityNewton D n)^2) := by
    field_simp [ne_of_gt hd]
    nlinarith [hs]
  have hf : 1 ≤ D*rigidityNewton D n+Real.sqrt D := by
    linarith [mul_nonneg (show 0 ≤ D by linarith) hp.le]
  have hh := congrArg abs eq
  rw [abs_mul,abs_of_nonneg (show 0 ≤ D*rigidityNewton D n+Real.sqrt D by linarith),abs_neg] at hh
  calc
    _ ≤ |rigidityNewton D n-(Real.sqrt D)⁻¹| * (D*rigidityNewton D n+Real.sqrt D) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hf (abs_nonneg (rigidityNewton D n-(Real.sqrt D)⁻¹))
    _ = _ := hh
    _ ≤ _ := he

theorem forced_newton_reciprocal_error (z : ℝ) (hz : |z| ≤ 1) (n : ℕ) :
    |rigidityNewton (1+z^4/4+z^6/16) n-(Real.sqrt (1+z^4/4+z^6/16))⁻¹| ≤
      |z|^(4*2^n) := by
  have h4 : |z|^4 ≤ 1 := pow_le_one₀ (abs_nonneg _) hz
  have h2 : |z|^2 ≤ 1 := pow_le_one₀ (abs_nonneg _) hz
  have h6 : |z|^6 ≤ |z|^4 := by
    rw [show (6:ℕ)=4+2 by decide,pow_add]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h2 (pow_nonneg (abs_nonneg z) 4)
  have e4 : |z|^4=z^4 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul,sq_abs]
  have e6 : |z|^6=z^6 := by rw [show (6:ℕ)=2*3 by decide,pow_mul,pow_mul,sq_abs]
  have hD : 1 ≤ 1+z^4/4+z^6/16 := by nlinarith [show 0 ≤ z^4 by positivity, show 0 ≤ z^6 by positivity]
  have hb : |1-(1+z^4/4+z^6/16)| ≤ |z|^4 := by
    rw [abs_of_nonpos (by linarith [hD]),e4]
    rw [e4,e6] at h6
    nlinarith [show 0 ≤ z^4 by positivity]
  calc
    _ ≤ |1-(1+z^4/4+z^6/16)|^(2^n) := rigidity_newton_inverse_error _ hD (hb.trans h4) n
    _ ≤ (|z|^4)^(2^n) := pow_le_pow_left₀ (abs_nonneg _) hb _
    _ = _ := (pow_mul _ _ _).symm

theorem forced_newton_component_error (z u : ℝ) (hz : |z| ≤ 1) (n : ℕ) :
    |u*rigidityNewton (1+z^4/4+z^6/16) n-u/Real.sqrt (1+z^4/4+z^6/16)| ≤
      |u| * |z|^(4*2^n) := by
  calc
    _ = |u * (rigidityNewton (1+z^4/4+z^6/16) n -
        (Real.sqrt (1+z^4/4+z^6/16))⁻¹)| := by
      congr 1
      rw [mul_sub, div_eq_mul_inv u (Real.sqrt (1+z^4/4+z^6/16))]
    _ = |u| * |rigidityNewton (1+z^4/4+z^6/16) n -
        (Real.sqrt (1+z^4/4+z^6/16))⁻¹| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (forced_newton_reciprocal_error z hz n) (abs_nonneg u)

end GLTRigidity

#print axioms GLTRigidity.kdv_energy_forward
#print axioms GLTRigidity.kdv_energy_reverse
#print axioms GLTRigidity.kdv_energy_iff

#print axioms GLTRigidity.spectral_cubic_two_point_rigidity
#print axioms GLTRigidity.spectral_cubic_identifiability
#print axioms GLTRigidity.spectral_cosmological_identifiability
#print axioms GLTRigidity.spectral_scale_invariance
#print axioms GLTRigidity.spectral_normalized_uniqueness
#print axioms GLTRigidity.spectral_reconstruction_from_samples
#print axioms GLTRigidity.spectral_cubic_crossing_jet
#print axioms GLTRigidity.spectral_energy_reconstruction

#print axioms GLTRigidity.potential_normalization_unique
#print axioms GLTRigidity.full_parameter_rigidity
#print axioms GLTRigidity.boundary_constant_vanishes
#print axioms GLTRigidity.boundary_product_reconstruction
#print axioms GLTRigidity.general_cubic_three_point_rigidity
#print axioms GLTRigidity.potential_acceleration_reconstruction
#print axioms GLTRigidity.friedmann_acceleration_forward
#print axioms GLTRigidity.potential_acceleration_iff

#print axioms GLTRigidity.curvature_coupling_forces_potential
#print axioms GLTRigidity.inverse_square_root_energy
#print axioms GLTRigidity.inverse_square_root_acceleration
#print axioms GLTRigidity.boundary_normalization_from_jet
#print axioms GLTRigidity.energy_identity_alone_not_acceleration
#print axioms GLTRigidity.stationary_kdv_zero_boundary_not_quadratic_for_arbitrary_geometry

#print axioms GLTRigidity.spectral_square_root_linear_equation
#print axioms GLTRigidity.spectral_root_acceleration_without_curvature
#print axioms GLTRigidity.wronskian_derivative_cancels
#print axioms GLTRigidity.wronskian_zero_at_common_boundary
#print axioms GLTRigidity.wronskian_zero_ratio_jet
#print axioms GLTRigidity.proportional_root_forces_potential
#print axioms GLTRigidity.spectral_root_simple_boundary
#print axioms GLTRigidity.spectral_nondegenerate_root_boundary
#print axioms GLTRigidity.wronskian_hasDerivAt_zero
#print axioms GLTRigidity.ratio_hasDerivAt_zero

#print axioms GLTRigidity.rigidity_interval_const
#print axioms GLTRigidity.rigidity_global_const
#print axioms GLTRigidity.wronskian_global_const
#print axioms GLTRigidity.wronskian_global_zero
#print axioms GLTRigidity.ratio_interval_const
#print axioms GLTRigidity.ratio_cross_rigidity
#print axioms GLTRigidity.boundary_scale_unique

#print axioms GLTRigidity.phase_norm_nonzero
#print axioms GLTRigidity.phase_projection_identity
#print axioms GLTRigidity.phase_projection_velocity
#print axioms GLTRigidity.phase_quotient_jet
#print axioms GLTRigidity.phase_quotient_hasDerivAt_zero
#print axioms GLTRigidity.phase_global_proportionality
#print axioms GLTRigidity.spectral_phase_nondegenerate
#print axioms GLTRigidity.global_quadratic_rigidity

#print axioms GLTRigidity.spectralB_energy
#print axioms GLTRigidity.spectralB_deriv
#print axioms GLTRigidity.invariant_jet
#print axioms GLTRigidity.invariant_hasDerivAt_zero
#print axioms GLTRigidity.invariant_global_zero
#print axioms GLTRigidity.invariant_square_identity
#print axioms GLTRigidity.invariant_alignment
#print axioms GLTRigidity.invariant_second_alignment
#print axioms GLTRigidity.invariant_projection
#print axioms GLTRigidity.invariant_trace_alignment
#print axioms GLTRigidity.invariant_trace_ratio_deriv
#print axioms GLTRigidity.square_root_free_global_rigidity
#print axioms GLTRigidity.square_root_free_boundary_coefficient

#print axioms GLTRigidity.invariant_normalized_trace
#print axioms GLTRigidity.normalized_trace_energy
#print axioms GLTRigidity.normalized_potential_acceleration
#print axioms GLTRigidity.normalized_product_recovery

#print axioms GLTRigidity.friedmann_first_integral_deriv
#print axioms GLTRigidity.friedmann_first_integral_global
#print axioms GLTRigidity.normalized_geometry_reconstruction
#print axioms GLTRigidity.friedmann_spectral_second_jet
#print axioms GLTRigidity.friedmann_spectral_first_deriv
#print axioms GLTRigidity.friedmann_spectral_second_deriv
#print axioms GLTRigidity.friedmann_spectral_global_converse
#print axioms GLTRigidity.boundary_velocity_nonzero
#print axioms GLTRigidity.friedmann_positive_radiation
#print axioms GLTRigidity.friedmann_phase_nondegenerate
#print axioms GLTRigidity.geometric_scalar_curvature_reconstruction
#print axioms GLTRigidity.geometric_scale_family
#print axioms GLTRigidity.geometric_scale_potential
#print axioms GLTRigidity.geometric_scale_product

#print axioms GLTRigidity.normalized_geometry_acceleration
#print axioms GLTRigidity.normalized_geometry_positive_C
#print axioms GLTRigidity.normalized_geometry_curvature

#print axioms GLTRigidity.spectral_trace_nonzero
#print axioms GLTRigidity.spectral_rank_one_determinant
#print axioms GLTRigidity.spectral_boundary_velocity
#print axioms GLTRigidity.spectral_boundary_acceleration
#print axioms GLTRigidity.spectral_rank_one_evolution
#print axioms GLTRigidity.spectral_third_jet
#print axioms GLTRigidity.spectral_stationary_kdv_deriv
#print axioms GLTRigidity.spectral_energy_defect_jet
#print axioms GLTRigidity.spectral_energy_defect_deriv
#print axioms GLTRigidity.spectral_energy_from_boundary
#print axioms GLTRigidity.normalized_geometry_from_spectral_ode

#print axioms GLTRigidity.invariant_dual_square
#print axioms GLTRigidity.invariant_dual_alignment
#print axioms GLTRigidity.invariant_projection_unconditional
#print axioms GLTRigidity.invariant_trace_unconditional
#print axioms GLTRigidity.inverse_trace_ratio_deriv
#print axioms GLTRigidity.inverse_trace_global
#print axioms GLTRigidity.boundary_implies_global_nondegeneracy
#print axioms GLTRigidity.geometry_from_local_boundary_data
#print axioms GLTRigidity.normalized_jet_matrix
#print axioms GLTRigidity.normalized_jet_global
#print axioms GLTRigidity.spectral_scale_velocity
#print axioms GLTRigidity.spectral_scale_acceleration
#print axioms GLTRigidity.normalized_square_identifiability
#print axioms GLTRigidity.normalized_cross_identifiability
#print axioms GLTRigidity.spectral_boundary_B
#print axioms GLTRigidity.spectral_boundary_trace
#print axioms GLTRigidity.normalized_potential_sign
#print axioms GLTRigidity.normalized_potential_zero_iff
#print axioms GLTRigidity.spectral_turning_factor
#print axioms GLTRigidity.spectral_turning_discriminant
#print axioms GLTRigidity.spectral_turning_acceleration
#print axioms GLTRigidity.geometric_turning_nonzero
#print axioms GLTRigidity.geometric_turning_discriminant
#print axioms GLTRigidity.zero_geometry_coupling_counterexample
#print axioms GLTRigidity.zero_geometry_cannot_reconstruct
#print axioms GLTRigidity.zero_spectral_product_degeneracy
#print axioms GLTRigidity.zero_potential_loses_radiation
#print axioms GLTRigidity.distinct_normalizations_same_product
#print axioms GLTRigidity.stationary_constant_without_boundary
#print axioms GLTRigidity.stationary_ode_without_energy_boundary

#print axioms GLTRigidity.local_boundary_full_jet
#print axioms GLTRigidity.local_boundary_zero_equivalence

#print axioms GLTRigidity.intrinsic_log_derivative
#print axioms GLTRigidity.intrinsic_riccati_jet
#print axioms GLTRigidity.intrinsic_riccati_hasDerivAt
#print axioms GLTRigidity.amplitude_residual_identity
#print axioms GLTRigidity.amplitude_coupling_off_zero
#print axioms GLTRigidity.amplitude_square_deriv
#print axioms GLTRigidity.amplitude_square_second_deriv
#print axioms GLTRigidity.amplitude_normalization_unique
#print axioms GLTRigidity.intrinsic_boundary_scale_sign
#print axioms GLTRigidity.intrinsic_boundary_scale_nonzero
#print axioms GLTRigidity.intrinsic_boundary_velocity_nonzero
#print axioms GLTRigidity.independent_geometry_not_forced
#print axioms GLTRigidity.independent_geometry_same_spectral_jet

#print axioms GLTRigidity.chart_cover
#print axioms GLTRigidity.chart_x_reconstruct
#print axioms GLTRigidity.chart_z_reconstruct
#print axioms GLTRigidity.chart_x_factor
#print axioms GLTRigidity.chart_z_factor
#print axioms GLTRigidity.chart_cross_factor
#print axioms GLTRigidity.chart_transition
#print axioms GLTRigidity.chart_factor_sign_unique
#print axioms GLTRigidity.chart_pair_sign_unique
#print axioms GLTRigidity.chart_boundary_regular
#print axioms GLTRigidity.chart_boundary_factor
#print axioms GLTRigidity.chart_boundary_amplitude
#print axioms GLTRigidity.chart_boundary_derivative
#print axioms GLTRigidity.chart_x_differential_lift
#print axioms GLTRigidity.chart_z_differential_lift
#print axioms GLTRigidity.chart_global_jet_lift
#print axioms GLTRigidity.spectral_chart_cover
#print axioms GLTRigidity.spectral_chart_determinant
#print axioms GLTRigidity.spectral_factor_nondegenerate

#print axioms GLTRigidity.rank_one_trace_sign_x
#print axioms GLTRigidity.rank_one_trace_sign_z
#print axioms GLTRigidity.rank_one_positive_factor
#print axioms GLTRigidity.rank_one_signed_factor
#print axioms GLTRigidity.rank_one_factor_unique
#print axioms GLTRigidity.rank_one_factor_boundary
#print axioms GLTRigidity.rank_one_factor_derivative
#print axioms GLTRigidity.rank_one_global_differential_lift
#print axioms GLTRigidity.intrinsic_ivp_reconstruction
#print axioms GLTRigidity.intrinsic_ivp_unique

#print axioms GLTRigidity.normalized_projector_trace
#print axioms GLTRigidity.normalized_projector_diagonal
#print axioms GLTRigidity.normalized_projector_offdiagonal
#print axioms GLTRigidity.normalized_projector_complement
#print axioms GLTRigidity.normalized_projector_nonnegative
#print axioms GLTRigidity.spectral_projector_factor
#print axioms GLTRigidity.spectral_projector_unit_factor
#print axioms GLTRigidity.phase_angular_numerator
#print axioms GLTRigidity.phase_angular_spectral
#print axioms GLTRigidity.phase_angular_trace
#print axioms GLTRigidity.intrinsic_ivp_exists_unique_pair

#print axioms GLTRigidity.intrinsic_global_ivp
#print axioms GLTRigidity.intrinsic_global_exists_unique

#print axioms GLTRigidity.general_excludes_obstruction
#print axioms GLTRigidity.general_excludes_windows
#print axioms GLTRigidity.bloch_norm_derivative
#print axioms GLTRigidity.bloch_norm_conserved
#print axioms GLTRigidity.bloch_polynomial_conserved
#print axioms GLTRigidity.bloch_mass_unique
#print axioms GLTRigidity.bloch_mass_reconstruct

#print axioms GLTRigidity.bloch_transverse_positive
#print axioms GLTRigidity.bloch_inverse_two_channels
#print axioms GLTRigidity.bloch_inverse_r_channel
#print axioms GLTRigidity.bloch_inverse_compatibility
#print axioms GLTRigidity.bloch_inverse_sufficient
#print axioms GLTRigidity.bloch_same_frame_mass_unique
#print axioms GLTRigidity.bloch_same_frame_global_unique
#print axioms GLTRigidity.bloch_constant_spectrum_sign
#print axioms GLTRigidity.bloch_constant_frame
#print axioms GLTRigidity.bloch_spectral_sign_ambiguity
#print axioms GLTRigidity.degree_two_bloch_algebra
#print axioms GLTRigidity.degree_two_norm_expansion
#print axioms GLTRigidity.degree_two_energy_derivative
#print axioms GLTRigidity.degree_two_energy_global
#print axioms GLTRigidity.degree_two_boundary_energy
#print axioms GLTRigidity.degree_two_spectral_polynomial
#print axioms GLTRigidity.degree_two_spectral_positive
#print axioms GLTRigidity.degree_two_spectral_identifiability
#print axioms GLTRigidity.degree_two_reverse_ode
#print axioms GLTRigidity.degree_two_geometry_energy
#print axioms GLTRigidity.degree_two_geometry_acceleration
#print axioms GLTRigidity.degree_two_geometry_coupling
#print axioms GLTRigidity.degree_two_geometry_product
#print axioms GLTRigidity.degree_two_geometry_positive
#print axioms GLTRigidity.degree_two_geometry_reconstruction

#print axioms GLTRigidity.fourth_p_elimination
#print axioms GLTRigidity.fourth_q_elimination
#print axioms GLTRigidity.fourth_r_jet
#print axioms GLTRigidity.fourth_flow_elimination
#print axioms GLTRigidity.fourth_flow_converse
#print axioms GLTRigidity.fourth_p_deriv
#print axioms GLTRigidity.fourth_q_deriv
#print axioms GLTRigidity.fourth_r_deriv
#print axioms GLTRigidity.fourth_bloch_coefficients
#print axioms GLTRigidity.fourth_norm_expansion
#print axioms GLTRigidity.fourth_crossing_norm
#print axioms GLTRigidity.fourth_crossing_positive
#print axioms GLTRigidity.fourth_geometry_flow
#print axioms GLTRigidity.fourth_reducible_p
#print axioms GLTRigidity.fourth_reducible_q
#print axioms GLTRigidity.fourth_reducible_r
#print axioms GLTRigidity.fourth_reducible_flow
#print axioms GLTRigidity.fourth_reducible_norm
#print axioms GLTRigidity.fourth_not_second_order_jet
#print axioms GLTRigidity.fourth_parameter_identifiability

#print axioms GLTRigidity.fourth_square_factor_coefficients
#print axioms GLTRigidity.fourth_reduction_crossing_necessary
#print axioms GLTRigidity.fourth_crossing_obstructs_reduction
#print axioms GLTRigidity.fourth_reduction_factor_nonzero
#print axioms GLTRigidity.fourth_reduction_norm_positive_iff
#print axioms GLTRigidity.fourth_crossing_parameters

#print axioms GLTRigidity.fourth_B_nonnegative
#print axioms GLTRigidity.fourth_B_zero_iff
#print axioms GLTRigidity.fourth_B_deriv
#print axioms GLTRigidity.fourth_A_deriv
#print axioms GLTRigidity.fourth_A_global
#print axioms GLTRigidity.fourth_B_global
#print axioms GLTRigidity.fourth_spectrum_global
#print axioms GLTRigidity.fourth_crossing_A
#print axioms GLTRigidity.fourth_crossing_B
#print axioms GLTRigidity.fourth_reduction_defect
#print axioms GLTRigidity.fourth_reduction_iff
#print axioms GLTRigidity.fourth_defect_deriv
#print axioms GLTRigidity.fourth_defect_second
#print axioms GLTRigidity.fourth_energy_defect_deriv
#print axioms GLTRigidity.hierarchy_p_constant
#print axioms GLTRigidity.hierarchy_q_from_p
#print axioms GLTRigidity.hierarchy_p_from_q
#print axioms GLTRigidity.hierarchy_mass_from_r
#print axioms GLTRigidity.hierarchy_mass_from_qzero
#print axioms GLTRigidity.hierarchy_bottom_norm
#print axioms GLTRigidity.hierarchy_bottom_global
#print axioms GLTRigidity.hierarchy_top_mass
#print axioms GLTRigidity.hierarchy_top_q_zero
#print axioms GLTRigidity.hierarchy_r_constant
#print axioms GLTRigidity.fourth_square_factor_full
#print axioms GLTRigidity.fourth_square_factor_root
#print axioms GLTRigidity.fourth_square_factor_derivative
#print axioms GLTRigidity.fourth_positive_excludes_real_factor
#print axioms GLTRigidity.fourth_crossing_sign_symmetry
#print axioms GLTRigidity.fourth_crossing_curvature_ambiguity

#print axioms GLTRigidity.bloch_joint_derivative
#print axioms GLTRigidity.bloch_joint_global
#print axioms GLTRigidity.bloch_joint_polynomial
#print axioms GLTRigidity.bloch_difference_derivative
#print axioms GLTRigidity.bloch_initial_value_unique
#print axioms GLTRigidity.bloch_polynomial_initial_unique
#print axioms GLTRigidity.bloch_gram_identity
#print axioms GLTRigidity.bloch_gram_nonnegative
#print axioms GLTRigidity.bloch_gram_zero
#print axioms GLTRigidity.bloch_gram_global
#print axioms GLTRigidity.bloch_cross_flow
#print axioms GLTRigidity.bloch_mass_sign_flow
#print axioms GLTRigidity.bloch_mass_sign_norm
#print axioms GLTRigidity.bloch_reflection_flow
#print axioms GLTRigidity.bloch_scale_flow
#print axioms GLTRigidity.bloch_scale_norm
#print axioms GLTRigidity.bloch_scale_norm_positive
#print axioms GLTRigidity.hierarchy_zero_pair_propagates

#print axioms GLTRigidity.projective_residual_identity
#print axioms GLTRigidity.projective_gram_proportional
#print axioms GLTRigidity.projective_gram_converse
#print axioms GLTRigidity.projective_ratio_unique
#print axioms GLTRigidity.projective_global_gram
#print axioms GLTRigidity.gauge_spectral_polynomial
#print axioms GLTRigidity.gauge_positive_quadratic
#print axioms GLTRigidity.gauge_no_real_zero
#print axioms GLTRigidity.bloch_triple_derivative
#print axioms GLTRigidity.bloch_triple_global
#print axioms GLTRigidity.bloch_triple_gram
#print axioms GLTRigidity.holonomy_two_fixed_cross
#print axioms GLTRigidity.cross_orthogonal_left
#print axioms GLTRigidity.cross_orthogonal_right
#print axioms GLTRigidity.cross_double_left
#print axioms GLTRigidity.cross_double_middle
#print axioms GLTRigidity.cross_double_right

#print axioms GLTRigidity.projective_transport
#print axioms GLTRigidity.gauge_polynomial_transport
#print axioms GLTRigidity.gauge_factor_unique
#print axioms GLTRigidity.gauge_factor_necessary
#print axioms GLTRigidity.gauge_spectrum_factor_necessary
#print axioms GLTRigidity.projective_scalar_exists_unique

#print axioms GLTRigidity.weighted_bloch_transport
#print axioms GLTRigidity.polynomial_weighted_transport
#print axioms GLTRigidity.primitive_common_factor_unit
#print axioms GLTRigidity.primitive_projective_factor
#print axioms GLTRigidity.primitive_factor_unique
#print axioms GLTRigidity.primitive_projective_exists_unique
#print axioms GLTRigidity.primitive_pair_unit
#print axioms GLTRigidity.primitive_global_gauge
#print axioms GLTRigidity.gauge_equal_spectrum_sign
#print axioms GLTRigidity.bloch_spectrum_nonzero
#print axioms GLTRigidity.primitive_equal_spectrum_sign

#print axioms GLTRigidity.primitive_slice_from_common_generator
#print axioms GLTRigidity.primitive_slice_gcd_certificate
#print axioms GLTRigidity.primitive_slice_exists
#print axioms GLTRigidity.primitive_slice_positive_factor
#print axioms GLTRigidity.primitive_slice_positive
#print axioms GLTRigidity.bloch_primitive_slice_exists
#print axioms GLTRigidity.primitive_slice_spectrum_factor
#print axioms GLTRigidity.primitive_slice_two_factorizations
#print axioms GLTRigidity.holonomy_nonidentity_axes
#print axioms GLTRigidity.polynomial_projectivity_from_evaluations
#print axioms GLTRigidity.primitive_global_from_axes

#print axioms GLTRigidity.primitive_factor_degree_zero
#print axioms GLTRigidity.primitive_projective_degree_rigidity
#print axioms GLTRigidity.primitive_slice_spectrum_degree
#print axioms GLTRigidity.primitive_triple_positive
#print axioms GLTRigidity.primitive_slice_degree_minimal
#print axioms GLTRigidity.primitive_slice_no_nonconstant_common_factor

#print axioms GLTRigidity.bloch_spectrum_polynomial_conserved
#print axioms GLTRigidity.primitive_constant_factor_transfer
#print axioms GLTRigidity.bloch_square_exclusion_global_primitive
#print axioms GLTRigidity.bloch_common_factor_spectrum_bound
#print axioms GLTRigidity.bloch_common_factor_degree_bound
#print axioms GLTRigidity.bloch_square_exclusion_no_common_degree

#print axioms GLTRigidity.bloch_frame_mass_products
#print axioms GLTRigidity.bloch_frame_mass_unique_at
#print axioms GLTRigidity.bloch_nonzero_frequency_not_axis_interval
#print axioms GLTRigidity.bloch_full_frame_continuous_mass_unique
#print axioms GLTRigidity.bloch_translate_spectrum
#print axioms GLTRigidity.bloch_translate_primitive
#print axioms GLTRigidity.bloch_translate_distinct_mass
#print axioms GLTRigidity.bloch_translate_square_exclusion

#print axioms GLTRigidity.bloch_mass_neg_spectrum
#print axioms GLTRigidity.primitive_mass_neg
#print axioms GLTRigidity.bloch_mass_neg_primitive
#print axioms GLTRigidity.bloch_signed_translate_spectrum
#print axioms GLTRigidity.bloch_translate_frame_inverse
#print axioms GLTRigidity.bloch_signed_translate_frame_inverse
#print axioms GLTRigidity.bloch_global_division_components
#print axioms GLTRigidity.bloch_global_division_spectrum
#print axioms GLTRigidity.bloch_global_division_primitive_at_base

#print axioms GLTRigidity.polyPair_factor
#print axioms GLTRigidity.polyTriple_factor
#print axioms GLTRigidity.polyTriple_conserved
#print axioms GLTRigidity.polyPair_conserved
#print axioms GLTRigidity.polyPair_divisor_transport
#print axioms GLTRigidity.polyTriple_divisor_transport
#print axioms GLTRigidity.polyPair_unit_primitive
#print axioms GLTRigidity.polyTriple_unit_primitive
#print axioms GLTRigidity.bloch_pair_certificate_global
#print axioms GLTRigidity.bloch_triple_certificate_global
#print axioms GLTRigidity.polyPair_adjugate
#print axioms GLTRigidity.polyPair_unit_frame_divisibility
#print axioms GLTRigidity.bloch_unit_frame_global_divisibility
#print axioms GLTRigidity.bloch_unit_frame_primitive_reduction

#print axioms GLTRigidity.divisor_cancel_bezout
#print axioms GLTRigidity.polyPair_frame_scaled_divisibility
#print axioms GLTRigidity.polyPair_bezout_frame_divisibility
#print axioms GLTRigidity.bloch_bezout_frame_global_divisibility
#print axioms GLTRigidity.bloch_bezout_frame_divisibility_iff
#print axioms GLTRigidity.bezout_of_divisor
#print axioms GLTRigidity.bloch_bezout_spectrum_transport
#print axioms GLTRigidity.bloch_bezout_spectrum_primitive_reduction

#print axioms GLTRigidity.bloch_complex_energy_bound
#print axioms GLTRigidity.bloch_energy_zero_transport
#print axioms GLTRigidity.bloch_realified_energy_derivative
#print axioms GLTRigidity.bloch_realified_zero_unique

#print axioms GLTRigidity.bloch_jet_zero_base
#print axioms GLTRigidity.bloch_jet_zero_step
#print axioms GLTRigidity.bloch_jet_zero_prefix
#print axioms GLTRigidity.bloch_jet_zero_prefix_iff
#print axioms GLTRigidity.bloch_divisor_transport_iff
#print axioms GLTRigidity.bloch_divisor_transport_primitive
#print axioms GLTRigidity.bloch_divisor_transport_primitive_iff
#print axioms GLTRigidity.bloch_divisor_transport_reduction
#print axioms GLTRigidity.bloch_divisor_transport_descends
#print axioms GLTRigidity.bloch_divisor_transport_global_reduction

#print axioms GLTRigidity.bloch_sample_derivative
#print axioms GLTRigidity.bloch_sample_add
#print axioms GLTRigidity.bloch_sample_sub
#print axioms GLTRigidity.bloch_sample_scale
#print axioms GLTRigidity.bloch_sample_P
#print axioms GLTRigidity.bloch_sample_Q
#print axioms GLTRigidity.bloch_sample_R
#print axioms GLTRigidity.bloch_sample_jet_system

#print axioms GLTRigidity.bloch_square_top_coeff
#print axioms GLTRigidity.bloch_sum_square_top_coeff
#print axioms GLTRigidity.bloch_sum_square_degree_bound
#print axioms GLTRigidity.bloch_uniform_degree_bound
#print axioms GLTRigidity.bloch_uniform_shifted_degree_bound
#print axioms GLTRigidity.bloch_sample_reconstruct_add
#print axioms GLTRigidity.bloch_sample_reconstruct_scale
#print axioms GLTRigidity.bloch_sample_reconstruct_coeff
#print axioms GLTRigidity.bloch_sample_coeff_realization
#print axioms GLTRigidity.bloch_sample_coeff_derivative

#print axioms GLTRigidity.bloch_lagrange_reconstruction
#print axioms GLTRigidity.bloch_interpolation_exists
#print axioms GLTRigidity.bloch_interpolation_uniform
#print axioms GLTRigidity.bloch_linear_sample_realization
#print axioms GLTRigidity.bloch_linear_P_derivative
#print axioms GLTRigidity.bloch_linear_Q_derivative
#print axioms GLTRigidity.bloch_linear_R_derivative
#print axioms GLTRigidity.bloch_linear_dynamics

#print axioms GLTRigidity.bloch_linear_jet_system
#print axioms GLTRigidity.bloch_shift_X
#print axioms GLTRigidity.bloch_shift_C
#print axioms GLTRigidity.bloch_shift_coeff_X
#print axioms GLTRigidity.bloch_jet_re_X
#print axioms GLTRigidity.bloch_jet_im_X
#print axioms GLTRigidity.bloch_complex_jet_system
#print axioms GLTRigidity.bloch_complex_jet_transport

#print axioms GLTRigidity.bloch_shift_pow_dvd_iff
#print axioms GLTRigidity.bloch_shift_pow_transport
#print axioms GLTRigidity.bloch_shift_pow_transport_iff
#print axioms GLTRigidity.bloch_shift_factor_forward
#print axioms GLTRigidity.bloch_divisor_transport_of_separation
#print axioms GLTRigidity.bloch_global_primitive_of_separation
#print axioms GLTRigidity.bloch_common_divisors_iff_of_separation
#print axioms GLTRigidity.bloch_primitive_iff_of_separation

#print axioms GLTRigidity.bloch_complex_shift_X_sub
#print axioms GLTRigidity.bloch_complex_shift_map
#print axioms GLTRigidity.bloch_complex_shift_coeff_zero
#print axioms GLTRigidity.bloch_complex_shift_linear_dvd
#print axioms GLTRigidity.bloch_complex_shift_separation
#print axioms GLTRigidity.bloch_shift_divisor_separation
#print axioms GLTRigidity.bloch_global_divisor_transport
#print axioms GLTRigidity.bloch_global_primitive_normalization
#print axioms GLTRigidity.bloch_global_common_divisors_iff
#print axioms GLTRigidity.bloch_global_primitive_iff

#print axioms GLTRigidity.mixed_bloch_dot_derivative
#print axioms GLTRigidity.mixed_bloch_dot_conserved
#print axioms GLTRigidity.mixed_bloch_weighted_transport
#print axioms GLTRigidity.mixed_bloch_projective_inverse
#print axioms GLTRigidity.global_primitive_normalization_unique
#print axioms GLTRigidity.degree_two_crossing_primitive
#print axioms GLTRigidity.degree_two_frame_global_primitive

#print axioms GLTRigidity.mixed_bloch_equal_spectrum_inverse
#print axioms GLTRigidity.degree_two_two_frequency_inverse
#print axioms GLTRigidity.degree_two_frequency_reconstruction
#print axioms GLTRigidity.degree_two_crossing_speed_identified
#print axioms GLTRigidity.degree_two_turning_amplitude_identified

#print axioms GLTRigidity.degree_two_uniform_square_bound
#print axioms GLTRigidity.degree_two_difference_energy
#print axioms GLTRigidity.degree_two_difference_bound
#print axioms GLTRigidity.degree_two_global_ivp_unique
#print axioms GLTRigidity.degree_two_spectral_global_inverse

#print axioms GLTRigidity.degree_two_phase_inverse
#print axioms GLTRigidity.fourth_crossing_jet_reconstruction
#print axioms GLTRigidity.fourth_crossing_positive_example
#print axioms GLTRigidity.fourth_crossing_positive_isospectral_jets
#print axioms GLTRigidity.fourth_crossing_spectral_jet_constraint
#print axioms GLTRigidity.fourth_crossing_speed_bound

#print axioms GLTRigidity.fourth_crossing_fibre_iff
#print axioms GLTRigidity.fourth_crossing_fibre_parameterization
#print axioms GLTRigidity.fourth_crossing_fibre_fixed_speed
#print axioms GLTRigidity.fourth_quadratic_reduction_coefficients
#print axioms GLTRigidity.fourth_quadratic_reduction_discriminant
#print axioms GLTRigidity.fourth_positive_reduction_obstruction

#print axioms GLTRigidity.fourth_crossing_fibre_coordinates
#print axioms GLTRigidity.fourth_crossing_fibre_exact
#print axioms GLTRigidity.fourth_crossing_reduction_jet
#print axioms GLTRigidity.fourth_quadratic_reduction_converse
#print axioms GLTRigidity.fourth_reduction_positive_parameter_bound
#print axioms GLTRigidity.fourth_example_no_positive_quadratic_factor
#print axioms GLTRigidity.fourth_positive_example_no_quadratic_reduction
#print axioms GLTRigidity.fourth_example_positive_spectral_obstruction

#print axioms GLTRigidity.fourth_level_norm
#print axioms GLTRigidity.fourth_level_mass_bound
#print axioms GLTRigidity.fourth_level_velocity_bound
#print axioms GLTRigidity.fourth_level_jet_coordinates
#print axioms GLTRigidity.fourth_level_auxiliary_bounds
#print axioms GLTRigidity.fourth_example_realized_jet
#print axioms GLTRigidity.fourth_example_dynamic_spectrum
#print axioms GLTRigidity.fourth_spectral_fibre_two_samples
#print axioms GLTRigidity.fourth_spectral_fibre_global
#print axioms GLTRigidity.bloch_general_reduction_obstruction
#print axioms GLTRigidity.bloch_general_reduction_degree_obstruction

#print axioms GLTRigidity.fourth_crossing_fibre_closed
#print axioms GLTRigidity.fourth_jet_abs_bound
#print axioms GLTRigidity.fourth_square_to_abs_bound
#print axioms GLTRigidity.fourth_level_full_jet_bounded
#print axioms GLTRigidity.fourth_example_primitive

#print axioms GLTRigidity.fourth_flow_difference
#print axioms GLTRigidity.fourth_difference_energy
#print axioms GLTRigidity.fourth_trajectory_uniform_bound
#print axioms GLTRigidity.fourth_pair_energy_bound
#print axioms GLTRigidity.fourth_weighted_pair_bound

#print axioms GLTRigidity.fourth_abs_sum_bound
#print axioms GLTRigidity.fourth_abs_product_bound
#print axioms GLTRigidity.fourth_first_coefficient_bound
#print axioms GLTRigidity.fourth_second_coefficient_bound
#print axioms GLTRigidity.fourth_third_coefficient_bound
#print axioms GLTRigidity.fourth_flow_abs_bound
#print axioms GLTRigidity.fourth_difference_energy_bound
#print axioms GLTRigidity.fourth_global_ivp_unique
#print axioms GLTRigidity.fourth_trajectory_derivative_bound
#print axioms GLTRigidity.fourth_example_positive_trajectory
#print axioms GLTRigidity.bloch_primitive_global_no_factor

#print axioms GLTRigidity.fourth_level_derivative_bound
#print axioms GLTRigidity.fourth_frame_finite_inverse
#print axioms GLTRigidity.fourth_spectrum_four_samples
#print axioms GLTRigidity.fourth_flow_sign
#print axioms GLTRigidity.fourth_invariants_sign
#print axioms GLTRigidity.fourth_global_mass_unique

#print axioms GLTRigidity.fourth_frame_finite_surjective
#print axioms GLTRigidity.fourth_frame_finite_bijective
#print axioms GLTRigidity.fourth_example_distinct_crossing_fibre
#print axioms GLTRigidity.fourth_example_crossing_not_sign_related
#print axioms GLTRigidity.fourth_flow_reversal
#print axioms GLTRigidity.fourth_invariants_reversal

#print axioms GLTRigidity.fourth_level_compact
#print axioms GLTRigidity.fourth_example_crossing_speed_interval
#print axioms GLTRigidity.fourth_example_crossing_speed_not_sign
#print axioms GLTRigidity.fourth_example_crossing_speed_not_reversal
#print axioms GLTRigidity.bloch_finite_samples_inverse
#print axioms GLTRigidity.bloch_finite_global_mass_inverse

#print axioms GLTRigidity.fourth_interval_levels
#print axioms GLTRigidity.fourth_interval_uniform_bounds
#print axioms GLTRigidity.fourth_interval_uniform_derivatives
#print axioms GLTRigidity.fourth_example_fibre_positive
#print axioms GLTRigidity.bloch_uniform_sampling_class

#print axioms GLTRigidity.fourth_interval_backward_bounds
#print axioms GLTRigidity.fourth_interval_backward_derivatives
#print axioms GLTRigidity.fourth_global_fibre_spectrum
#print axioms GLTRigidity.fourth_global_fibre_positive
#print axioms GLTRigidity.fourth_distinct_crossing_profiles
#print axioms GLTRigidity.bloch_pointwise_jet_inverse

#print axioms GLTRigidity.fourth_global_wellposed_of_existence
#print axioms GLTRigidity.fourth_global_family_of_existence

#print axioms GLTRigidity.compact_uniform_ode_step
#print axioms GLTRigidity.ode_join_closed
#print axioms GLTRigidity.global_ode_on_compact_level
#print axioms GLTRigidity.fourth_jet_components
#print axioms GLTRigidity.fourth_jet_level_transport
#print axioms GLTRigidity.fourth_global_existence
#print axioms GLTRigidity.fourth_global_wellposed
#print axioms GLTRigidity.fourth_global_family
#print axioms GLTRigidity.fourth_global_isospectral_injection

#print axioms GLTRigidity.fourth_example_crossing_positive_acceleration
#print axioms GLTRigidity.fourth_crossing_excludes_quadratic
#print axioms GLTRigidity.fourth_global_nonquadratic_family
#print axioms GLTRigidity.fourth_crossing_excludes_friedmann_energy

#print axioms GLTRigidity.fourth_solution_translate
#print axioms GLTRigidity.fourth_translation_jet_iff
#print axioms GLTRigidity.fourth_period_iff_jet_return
#print axioms GLTRigidity.fourth_periodic_full_jet
#print axioms GLTRigidity.fourth_periodic_frame

#print axioms GLTRigidity.fourth_solution_reflect
#print axioms GLTRigidity.fourth_reflection_at_rest
#print axioms GLTRigidity.fourth_two_rest_period
#print axioms GLTRigidity.fourth_two_rest_positive_period
#print axioms GLTRigidity.fourth_periodic_nonfriedmann_certificate

#print axioms GLTRigidity.forced_level_compact
#print axioms GLTRigidity.forced_energy_derivative
#print axioms GLTRigidity.forced_components
#print axioms GLTRigidity.forced_level_transport
#print axioms GLTRigidity.forced_global_crossing
#print axioms GLTRigidity.forced_cubic_bloch
#print axioms GLTRigidity.forced_cubic_norm
#print axioms GLTRigidity.forced_cubic_positive
#print axioms GLTRigidity.forced_fourth_embedding

#print axioms GLTRigidity.forced_excludes_friedmann
#print axioms GLTRigidity.forced_rest_period
#print axioms GLTRigidity.forced_cubic_global_primitive
#print axioms GLTRigidity.forced_cubic_periodic_certificate

#print axioms GLTRigidity.forced_slope
#print axioms GLTRigidity.forced_bounds
#print axioms GLTRigidity.forced_forward_rest
#print axioms GLTRigidity.forced_backward_rest
#print axioms GLTRigidity.forced_periodic_global_counterexample

#print axioms GLTRigidity.bloch_unit_periodic_dynamics
#print axioms GLTRigidity.bloch_unit_projector_entries
#print axioms GLTRigidity.bloch_unit_projector_dynamics
#print axioms GLTRigidity.forced_periodic_unit_counterexample

#print axioms GLTRigidity.forced_finite_smoothness
#print axioms GLTRigidity.forced_uv_denominator
#print axioms GLTRigidity.forced_uv_transverse

#print axioms GLTRigidity.forced_reciprocal_norm
#print axioms GLTRigidity.forced_reciprocal_positive
#print axioms GLTRigidity.forced_reciprocal_radius
#print axioms GLTRigidity.forced_reciprocal_zero
#print axioms GLTRigidity.forced_reciprocal_unit
#print axioms GLTRigidity.forced_reciprocal_dynamics
#print axioms GLTRigidity.forced_reciprocal_smooth
#print axioms GLTRigidity.forced_reciprocal_periodic
#print axioms GLTRigidity.forced_reciprocal_scaling
#print axioms GLTRigidity.forced_reciprocal_radius_scaling
#print axioms GLTRigidity.forced_reciprocal_projector_match
#print axioms GLTRigidity.forced_smooth_periodic_counterexample

#print axioms GLTRigidity.forced_infinite_smoothness
#print axioms GLTRigidity.forced_joint_reciprocal_smooth
#print axioms GLTRigidity.forced_joint_radius_smooth
#print axioms GLTRigidity.forced_joint_normalized_smooth
#print axioms GLTRigidity.forced_reciprocal_tail
#print axioms GLTRigidity.forced_reciprocal_exact
#print axioms GLTRigidity.forced_reciprocal_desingularized
#print axioms GLTRigidity.forced_reciprocal_normalized_desingularized
#print axioms GLTRigidity.forced_reciprocal_uniform_longitudinal
#print axioms GLTRigidity.forced_reciprocal_radius_defect
#print axioms GLTRigidity.forced_reciprocal_radius_defect_bound

#print axioms GLTRigidity.forced_normalized_nonfriedmann
#print axioms GLTRigidity.forced_admissible_nonfriedmann_of_transfer

#print axioms GLTRigidity.adiabatic_jet_unique
#print axioms GLTRigidity.adiabatic_jet_first
#print axioms GLTRigidity.adiabatic_jet_second
#print axioms GLTRigidity.adiabatic_jet_third_transverse

#print axioms GLTRigidity.rigidity_newton_defect
#print axioms GLTRigidity.rigidity_newton_step_bound
#print axioms GLTRigidity.rigidity_newton_all_orders
#print axioms GLTRigidity.rigidity_newton_positive
#print axioms GLTRigidity.rigidity_newton_inverse_error
#print axioms GLTRigidity.forced_newton_reciprocal_error
#print axioms GLTRigidity.forced_newton_component_error
