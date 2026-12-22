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

end GLTRigidity

#print axioms GLTRigidity.kdv_energy_forward
#print axioms GLTRigidity.kdv_energy_reverse
#print axioms GLTRigidity.kdv_energy_iff
