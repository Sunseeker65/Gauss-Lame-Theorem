import Lemniscaticimport Lemniscatic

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

theorem wronskian_zero_ratio_jet (a r v u : ℝ) (hr : r ≠ 0)
    (h : a*u-v*r = 0) : (v*r-a*u)/r^2 = 0 := by
  have hn : v*r-a*u = 0 := by linarith
  rw [hn, zero_div]

theorem proportional_root_forces_potential (a r q s c : ℝ) (hc : c ≠ 0)
    (ha : a = c*r) (hq : q = s*r^2) : q = (s/c^2)*a^2 := by
  rw [ha, hq]
  field_simp [hc] <;> ring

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
  convert h using 1 <;> ring

/-- Actual quotient differentiation on the nonzero-root region. -/
theorem ratio_hasDerivAt_zero (a r : ℝ → ℝ) (t v u : ℝ)
    (ha : HasDerivAt a v t) (hr : HasDerivAt r u t)
    (hn : r t ≠ 0) (hw : a t*u-v*r t = 0) :
    HasDerivAt (fun x => a x/r x) 0 t := by
  have h := ha.div hr hn
  rw [wronskian_zero_ratio_jet (a t) (r t) v u hn hw] at h
  exact h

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
