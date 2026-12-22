import Lemniscatic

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
  have h : (C/s)*(lam*s) = C*lam := by field_simp [hs] <;> ring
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
