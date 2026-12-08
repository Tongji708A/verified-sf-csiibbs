import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace VerifiedSFCSIIBBS.CSIIBBSFalsification

/-- Exact 258-bit CSIDH-512 ideal class group order published in CSI-FiSh (ASIACRYPT 2019). -/
def csidh512ClassNumber : Nat :=
  3 * 37 * 1407181 * 51593604295295867744293584889 * 31599414504681995853008278745587832204909

/-- ATK-1a: Modulo any multiple of 3, no two elements coprime to 3 can have both invertible
    difference and invertible sum, capping any super-exceptional set at cardinality <= 1. -/
theorem super_exceptional_mod_three_at_most_one (c1 c2 : Int)
    (h1 : c1 % 3 ≠ 0) (h2 : c2 % 3 ≠ 0) :
    (c1 - c2) % 3 = 0 ∨ (c1 + c2) % 3 = 0 := by
  have hc1 : c1 % 3 = 1 ∨ c1 % 3 = 2 := by omega
  have hc2 : c2 % 3 = 1 ∨ c2 % 3 = 2 := by omega
  rcases hc1 with h1' | h1' <;> rcases hc2 with h2' | h2'
  · left; omega
  · right; omega
  · right; omega
  · left; omega

/-- ATK-1b: CSIDH-512's class number N is odd yet divisible by both 3 and 37, so the full group
    admits super-exceptional sets of size <= 1 and the N/3 subgroup at most (37 - 1)/2 = 18 < 74. -/
theorem csidh512_class_number_divisible_by_3_and_37 :
    csidh512ClassNumber % 3 = 0 ∧
    csidh512ClassNumber % 37 = 0 ∧
    csidh512ClassNumber % 2 = 1 ∧
    (37 - 1) / 2 < 74 := by
  decide

/-- ATK-2a: In CSI-IBBS Fig. 1 (IBID), quadratic twisting X = x + u*s*c at challenge v = -1
    negates BOTH x and u*s*c, leaving a nonzero verification defect -2*u*s*c. -/
theorem orig_ibid_negative_challenge_completeness_defect {R : Type*} [CommRing R]
    (x k u s c : R) :
    let X := x + u * s * c
    let K := k + u * s * c
    let z := k - (-1 : R) * x
    let K_prime := z + (-1 : R) * X
    K_prime - K = -(2 * u * s * c) := by
  dsimp
  ring

/-- ATK-2b: In CSI-IBBS Sec. 4.3 (IBBS), whenever challenge c_tilde = 0 and user twist blinder
    v = -1, reconstructed curve Z_tilde = (w - y) + u*s*c misses Z = w - (y + u*s*c) by 2*u*s*c. -/
theorem orig_ibbs_zero_challenge_negative_blinder_defect {R : Type*} [CommRing R]
    (y w u s c : R) :
    let Y_delta := y + u * s * c
    let Z_delta := w + (-1 : R) * Y_delta
    let r_tilde := w + (-1 : R) * y
    let Z_tilde := r_tilde + u * s * c
    Z_tilde - Z_delta = 2 * u * s * c := by
  dsimp
  ring

/-- Structural GAIP Completeness Impossibility: any unblinded scalar r_tilde matching Z_tilde to
    twist-blinded Z_delta at (c_tilde = 0, v = -1) algebraically exposes 2*u*c*s in closed form. -/
theorem twist_blinded_gaip_completeness_impossibility {R : Type*} [CommRing R]
    (y w r_tilde u s c : R)
    (h_complete : r_tilde + u * s * c = w + (-1 : R) * (y + u * s * c)) :
    2 * u * c * s = w - y - r_tilde := by
  calc
    2 * u * c * s = (r_tilde + u * s * c) - r_tilde + u * s * c := by ring
    _ = (w + (-1 : R) * (y + u * s * c)) - r_tilde + u * s * c := by rw [h_complete]
    _ = w - y - r_tilde := by ring

/-- ATK-3: Zero-key Universal Identity Forgery against verbatim IBBS.Verify.
    Setting X_0 = alpha + s_0*c_i (= [g^alpha]*E_{0,i}) and X_1 = r_1, for every hash bit
    u_0 in {-1,+1} and every ternary challenge c_hat in {-1,0,+1}, the forged response
    passes both branch curve checks and challenge product without knowing s_0! -/
theorem orig_ibbs_zerokey_universal_rogue_forgery {R : Type*} [CommRing R]
    (s0 ci alpha r1 y0 y1 u0 c_hat : R) (hu0 : u0 ^ 2 = 1) :
    let E0i := s0 * ci
    let X0i := alpha + E0i
    let X1i := r1
    let Z0i := y0 + u0 * E0i
    let Z1i := y1
    -- Case A (c_hat = 0): c_t0 = 0, r_t0 = y0, c_t1 = 1, r_t1 = y1 - r1
    ((y0 + u0 * E0i = Z0i) ∧ ((y1 - r1) + (1 : R) * X1i = Z1i) ∧ ((0 : R) * 1 = 0)) ∧
    -- Case B (c_hat in {-1,+1}): c_t0 = u0, r_t0 = y0 - u0*alpha, c_t1 = c_hat*u0
    (((y0 - u0 * alpha) + u0 * X0i = Z0i) ∧
     ((y1 - (c_hat * u0) * r1) + (c_hat * u0) * X1i = Z1i) ∧
     (u0 * (c_hat * u0) = c_hat)) := by
  dsimp
  refine ⟨⟨by ring, by ring, by ring⟩, ⟨by ring, by ring, ?_⟩⟩
  calc
    u0 * (c_hat * u0) = c_hat * u0 ^ 2 := by ring
    _ = c_hat * 1 := by rw [hu0]
    _ = c_hat := by ring

/-- ATK-4 & ATK-5: Multiplying ternary c in {-1,0,+1} by binary units v0, v1 in {-1,+1}
    preserves every zero coordinate invariantly (breaking blindness), while unit simulated
    branch c_od^2 = 1 is never zero (exposing secret witness branch delta). -/
theorem orig_ibbs_ternary_zero_support_blindness_and_branch_leak
    (c v0 v1 c_od : Int) (hv0 : v0 ^ 2 = 1) (hv1 : v1 ^ 2 = 1) (hod : c_od ^ 2 = 1) :
    (c * v0 * v1 = 0 ↔ c = 0) ∧ c_od ≠ 0 := by
  have hv0_nz : v0 ≠ 0 := by
    intro h; rw [h] at hv0; norm_num at hv0
  have hv1_nz : v1 ≠ 0 := by
    intro h; rw [h] at hv1; norm_num at hv1
  have hod_nz : c_od ≠ 0 := by
    intro h; rw [h] at hod; norm_num at hod
  refine ⟨⟨?_, ?_⟩, hod_nz⟩
  · intro hmul
    rcases mul_eq_zero.mp hmul with hcv0 | hv1z
    · rcases mul_eq_zero.mp hcv0 with hcz | hv0z
      · exact hcz
      · exact False.elim (hv0_nz hv0z)
    · exact False.elim (hv1_nz hv1z)
  · intro hcz
    rw [hcz]
    ring

end VerifiedSFCSIIBBS.CSIIBBSFalsification
