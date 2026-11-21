-- The derivative of a remainder P · Y for a solution Y of Y' = A Y:
--   (P · Y)' = z^(-i0) (Δ₀ P) · Y,   Δ₀ P = z^i0 P' + ᵗA0 P   (a vector of polynomials).
import Mathlib
import ClaudeLean.EFUnique

noncomputable section

namespace EFun
open Polynomial

/-- `Δ₀ P = z^i0 (dP/dz) + ᵗA0 P`, the operator `z^i0 (d/dz + ᵗA)` on vectors of polynomials. -/
def stepD {R : Type*} [CommRing R] {q : ℕ} (A0 : Matrix (Fin q) (Fin q) (Polynomial R)) (i0 : ℕ)
    (P : Fin q → Polynomial R) : Fin q → Polynomial R :=
  fun i => X ^ i0 * derivative (P i) + ∑ l, A0 l i * P l

theorem eval_stepD {q : ℕ} (A0 : Matrix (Fin q) (Fin q) (Polynomial ℂ)) (i0 : ℕ)
    (P : Fin q → Polynomial ℂ) (z : ℂ) (i : Fin q) :
    (stepD A0 i0 P i).eval z
      = z ^ i0 * (derivative (P i)).eval z + ∑ l, (A0 l i).eval z * (P l).eval z := by
  unfold stepD
  rw [eval_add, eval_mul, eval_pow, eval_X, eval_finsetSum]
  exact congrArg (fun t => z ^ i0 * (derivative (P i)).eval z + t)
    (Finset.sum_congr rfl (fun l _ => eval_mul))

/-- **The derivative of the remainder.** -/
theorem hasDerivAt_remainder {q : ℕ} (A0 : Matrix (Fin q) (Fin q) (Polynomial ℂ)) (i0 : ℕ)
    (P : Fin q → Polynomial ℂ) (Y : ℂ → Fin q → ℂ) (hY : SolvesOn A0 i0 Y) {z : ℂ}
    (hz : z ∈ Disc) :
    HasDerivAt (remainder P Y) ((z ^ i0)⁻¹ * remainder (stepD A0 i0 P) Y z) z := by
  have hz0 : z ^ i0 ≠ 0 := pow_ne_zero i0 (ne_zero_of_mem_Disc hz)
  have hd : ∀ i ∈ (Finset.univ : Finset (Fin q)), HasDerivAt (fun w => (P i).eval w * Y w i)
      ((derivative (P i)).eval z * Y z i
        + (P i).eval z * (sysMatrix A0 i0 z).mulVec (Y z) i) z :=
    fun i _ => ((P i).hasDerivAt z).mul (hY z hz i)
  have hs : HasDerivAt (fun w => ∑ i, (P i).eval w * Y w i)
      (∑ i, ((derivative (P i)).eval z * Y z i
        + (P i).eval z * (sysMatrix A0 i0 z).mulVec (Y z) i)) z :=
    HasDerivAt.fun_sum hd
  have ea : ∑ i, (derivative (P i)).eval z * Y z i
      = (z ^ i0)⁻¹ * ∑ i, (z ^ i0 * (derivative (P i)).eval z) * Y z i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hz0, one_mul]
  have hL : ∑ i, (P i).eval z * (sysMatrix A0 i0 z).mulVec (Y z) i
      = ∑ i, ∑ l, (z ^ i0)⁻¹ * ((A0 i l).eval z * (P i).eval z * Y z l) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [mulVec_apply_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [sysMatrix_apply]
    ring
  have hR : (z ^ i0)⁻¹ * ∑ l, (∑ i, (A0 i l).eval z * (P i).eval z) * Y z l
      = ∑ l, ∑ i, (z ^ i0)⁻¹ * ((A0 i l).eval z * (P i).eval z * Y z l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [Finset.sum_mul, Finset.mul_sum]
  have eb : ∑ i, (P i).eval z * (sysMatrix A0 i0 z).mulVec (Y z) i
      = (z ^ i0)⁻¹ * ∑ l, (∑ i, (A0 i l).eval z * (P i).eval z) * Y z l := by
    rw [hL, hR]
    exact Finset.sum_comm
  have e : ∑ i, ((derivative (P i)).eval z * Y z i
        + (P i).eval z * (sysMatrix A0 i0 z).mulVec (Y z) i)
      = (z ^ i0)⁻¹ * remainder (stepD A0 i0 P) Y z := by
    rw [Finset.sum_add_distrib, ea, eb, ← mul_add, ← Finset.sum_add_distrib]
    unfold remainder
    refine congrArg (fun t => (z ^ i0)⁻¹ * t) (Finset.sum_congr rfl (fun i _ => ?_))
    rw [eval_stepD, add_mul]
  exact hs.congr_deriv e

theorem remainder_one {q : ℕ} (P : Fin q → Polynomial ℂ) (Y : ℂ → Fin q → ℂ) :
    remainder P Y 1 = ∑ i, (P i).eval 1 * Y 1 i :=
  rfl

end EFun

end
