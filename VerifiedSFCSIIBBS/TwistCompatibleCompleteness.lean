import Mathlib.Tactic.Ring

namespace VerifiedSFCSIIBBS.TwistCompatibleCompleteness

/-- Free transitive commutative group-action torsor exponent model with quadratic twist around E_0. -/
def torsorAct {R : Type*} [CommRing R] (scalar curve : R) : R := scalar + curve
def torsorTwist {R : Type*} [CommRing R] (sign curve : R) : R := sign * curve

/-- Theorem 1: Quadratic twist involution and affine shift interaction on E_0-anchored curves. -/
theorem quadratic_twist_action_sign_law {R : Type*} [CommRing R]
    (w v y curve : R) (hv : v ^ 2 = 1) :
    torsorAct w (torsorTwist v (torsorAct y 0)) = w + v * y ∧
    torsorTwist v (torsorTwist v curve) = curve := by
  unfold torsorAct torsorTwist
  refine ⟨by ring, ?_⟩
  calc
    v * (v * curve) = v ^ 2 * curve := by ring
    _ = 1 * curve := by rw [hv]
    _ = curve := by ring

/-- Theorem 2: Twist-free 16-ary multi-target CSI-FiSh KGC credential completeness. -/
theorem sf_kgc_multitarget_credential_completeness {R : Type*} [CommRing R]
    {t_kgc : Nat} (k s_selected : Fin t_kgc → R) (j : Fin t_kgc) :
    let t_resp := k j - s_selected j
    torsorAct t_resp (torsorAct (s_selected j) 0) = torsorAct (k j) 0 := by
  dsimp [torsorAct]
  ring

/-- Theorem 3: Repaired SF-IBID completeness for E_0-anchored identity curve across v in {-1,+1}. -/
theorem sf_ibid_binary_twist_completeness {R : Type*} [CommRing R]
    (k x v : R) :
    let X := torsorAct x 0
    let K := torsorAct k 0
    let z := k - v * x
    torsorAct z (torsorTwist v X) = K := by
  dsimp [torsorAct, torsorTwist]
  ring

/-- Theorem 4: Repaired SF-CSIIBBS active witness branch delta perfect completeness. -/
theorem sf_csiibbs_active_branch_completeness {R : Type*} [CommRing R]
    (y w x_d c_star_d v : R) :
    let X_d := torsorAct x_d 0
    let Y_d := torsorAct y 0
    let Z_d := torsorAct w (torsorTwist v Y_d)
    let r_star_d := y - c_star_d * x_d
    let c_tilde_d := c_star_d * v
    let r_tilde_d := w + r_star_d * v
    torsorAct r_tilde_d (torsorTwist c_tilde_d X_d) = Z_d := by
  dsimp [torsorAct, torsorTwist]
  ring

/-- Theorem 5: Repaired SF-CSIIBBS simulated branch (1 - delta) perfect completeness. -/
theorem sf_csiibbs_simulated_branch_completeness {R : Type*} [CommRing R]
    (r_star_od w x_od c_star_od v : R) :
    let X_od := torsorAct x_od 0
    let Y_od := torsorAct r_star_od (torsorTwist c_star_od X_od)
    let Z_od := torsorAct w (torsorTwist v Y_od)
    let c_tilde_od := c_star_od * v
    let r_tilde_od := w + r_star_od * v
    torsorAct r_tilde_od (torsorTwist c_tilde_od X_od) = Z_od := by
  dsimp [torsorAct, torsorTwist]
  ring

/-- Theorem 6: Binary multiplicative group ({-1,+1}^n, *) challenge unblinding identity. -/
theorem sf_csiibbs_binary_challenge_product_unblinding {R : Type*} [CommRing R]
    (c v0 v1 c_star_od : R)
    (hv0 : v0 ^ 2 = 1) (hv1 : v1 ^ 2 = 1) (hod : c_star_od ^ 2 = 1) :
    let c_star := c * v0 * v1
    let c_star_d := c_star * c_star_od
    let c_tilde_d := c_star_d * v0
    let c_tilde_od := c_star_od * v1
    c_tilde_d * c_tilde_od = c := by
  dsimp
  calc
    c * v0 * v1 * c_star_od * v0 * (c_star_od * v1)
        = c * (v0 ^ 2) * (v1 ^ 2) * (c_star_od ^ 2) := by ring
    _ = c * 1 * 1 * 1 := by rw [hv0, hv1, hod]
    _ = c := by ring

/-- Theorem 7: Vectorized n-coordinate end-to-end SF-CSIIBBS completeness across both branches. -/
theorem sf_csiibbs_full_end_to_end_verification_identity {R : Type*} [CommRing R] {n : Nat}
    (x0 x1 : R) (y0 r1_sim w0 w1 c c1_sim v0 v1 : Fin n → R)
    (hv0 : ∀ i, (v0 i) ^ 2 = 1) (hv1 : ∀ i, (v1 i) ^ 2 = 1) (hc1 : ∀ i, (c1_sim i) ^ 2 = 1) :
    ∀ i : Fin n,
      let c_star := c i * v0 i * v1 i
      let c0_star := c_star * c1_sim i
      let r0_star := y0 i - c0_star * x0
      let ct0 := c0_star * v0 i
      let ct1 := c1_sim i * v1 i
      let rt0 := w0 i + r0_star * v0 i
      let rt1 := w1 i + r1_sim i * v1 i
      torsorAct rt0 (torsorTwist ct0 (torsorAct x0 0)) =
        torsorAct (w0 i) (torsorTwist (v0 i) (torsorAct (y0 i) 0)) ∧
      torsorAct rt1 (torsorTwist ct1 (torsorAct x1 0)) =
        torsorAct (w1 i) (torsorTwist (v1 i) (torsorAct (r1_sim i) (torsorTwist (c1_sim i) (torsorAct x1 0)))) ∧
      ct0 * ct1 = c i := by
  intro i
  refine ⟨?_, ?_, ?_⟩
  · exact sf_csiibbs_active_branch_completeness (y0 i) (w0 i) x0 (c i * v0 i * v1 i * c1_sim i) (v0 i)
  · exact sf_csiibbs_simulated_branch_completeness (r1_sim i) (w1 i) x1 (c1_sim i) (v1 i)
  · exact sf_csiibbs_binary_challenge_product_unblinding (c i) (v0 i) (v1 i) (c1_sim i) (hv0 i) (hv1 i) (hc1 i)

end VerifiedSFCSIIBBS.TwistCompatibleCompleteness
