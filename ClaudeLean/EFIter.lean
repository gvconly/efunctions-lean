-- Higher derivatives of a remainder P · Y for a solution Y of Y' = A Y  (A = z^(-i0) A0):
--   (P · Y)^(k) (z) = z^(-k i0) (iter_k P · Y)(z)   on the disc,
-- where iter is the recursion of the input (A2).  In particular at z = 1:
--   (P · Y)^(k) (1) = ∑_i (iter_k P)_i(1) · Y_i(1).
import Mathlib
import ClaudeLean.EFSys

set_option linter.deprecated false

noncomputable section

namespace EFun
open Polynomial

theorem iterStep_eq {q : ℕ} (A0 : Matrix (Fin q) (Fin q) (Polynomial ℂ)) (i0 s : ℕ)
    (Q : Fin q → Polynomial ℂ) (i : Fin q) :
    iterStep A0 i0 s Q i = stepD A0 i0 Q i - C (s : ℂ) * X ^ (i0 - 1) * Q i := by
  unfold iterStep stepD
  ring

theorem remainder_iterStep {q : ℕ} (A0 : Matrix (Fin q) (Fin q) (Polynomial ℂ)) (i0 s : ℕ)
    (Q : Fin q → Polynomial ℂ) (Y : ℂ → Fin q → ℂ) (z : ℂ) :
    remainder (iterStep A0 i0 s Q) Y z
      = remainder (stepD A0 i0 Q) Y z - (s : ℂ) * z ^ (i0 - 1) * remainder Q Y z := by
  have h : ∀ i, (iterStep A0 i0 s Q i).eval z * Y z i
      = (stepD A0 i0 Q i).eval z * Y z i - (s : ℂ) * z ^ (i0 - 1) * ((Q i).eval z * Y z i) := by
    intro i
    rw [iterStep_eq, eval_sub, eval_mul, eval_mul, eval_C, eval_pow, eval_X]
    ring
  have h1 : ∑ i, (iterStep A0 i0 s Q i).eval z * Y z i
      = ∑ i, ((stepD A0 i0 Q i).eval z * Y z i
          - (s : ℂ) * z ^ (i0 - 1) * ((Q i).eval z * Y z i)) :=
    Finset.sum_congr rfl (fun i _ => h i)
  have h2 : ∑ i, (s : ℂ) * z ^ (i0 - 1) * ((Q i).eval z * Y z i)
      = (s : ℂ) * z ^ (i0 - 1) * ∑ i, (Q i).eval z * Y z i :=
    (Finset.mul_sum _ _ _).symm
  show ∑ i, (iterStep A0 i0 s Q i).eval z * Y z i
    = ∑ i, (stepD A0 i0 Q i).eval z * Y z i
      - (s : ℂ) * z ^ (i0 - 1) * ∑ i, (Q i).eval z * Y z i
  rw [h1, Finset.sum_sub_distrib, h2]

/-- The algebra behind the recursion. -/
theorem remK_alg (z F G : ℂ) (hz : z ≠ 0) (n i0 : ℕ) (h : n = 0 ∨ 1 ≤ i0) :
    -((n : ℂ) * z ^ (n - 1)) / (z ^ n) ^ 2 * F + (z ^ n)⁻¹ * ((z ^ i0)⁻¹ * G)
      = (z ^ n * z ^ i0)⁻¹ * (G - (n : ℂ) * z ^ (i0 - 1) * F) := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    simp
  · have hi0 : 1 ≤ i0 := by
      rcases h with h | h
      · omega
      · exact h
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨i', rfl⟩ : ∃ i', i0 = i' + 1 := ⟨i0 - 1, by omega⟩
    have e1 : n' + 1 - 1 = n' := by omega
    have e2 : i' + 1 - 1 = i' := by omega
    have p1 : z ^ (n' + 1) = z ^ n' * z := pow_succ z n'
    have p2 : z ^ (i' + 1) = z ^ i' * z := pow_succ z i'
    have hzn : z ^ n' ≠ 0 := pow_ne_zero _ hz
    have hzi : z ^ i' ≠ 0 := pow_ne_zero _ hz
    rw [e1, e2, p1, p2]
    push_cast
    field_simp
    ring

/-- `z^(-k i0) (iter_k P · Y)(z)`. -/
def remK {q : ℕ} (A0 : Matrix (Fin q) (Fin q) (Polynomial ℂ)) (i0 : ℕ)
    (P : Fin q → Polynomial ℂ) (Y : ℂ → Fin q → ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  (z ^ (k * i0))⁻¹ * remainder (iter A0 i0 P k) Y z

theorem remK_zero {q : ℕ} (A0 : Matrix (Fin q) (Fin q) (Polynomial ℂ)) (i0 : ℕ)
    (P : Fin q → Polynomial ℂ) (Y : ℂ → Fin q → ℂ) (z : ℂ) :
    remK A0 i0 P Y 0 z = remainder P Y z := by
  show (z ^ (0 * i0))⁻¹ * remainder P Y z = remainder P Y z
  rw [Nat.zero_mul, pow_zero, inv_one, one_mul]

theorem remK_one {q : ℕ} (A0 : Matrix (Fin q) (Fin q) (Polynomial ℂ)) (i0 : ℕ)
    (P : Fin q → Polynomial ℂ) (Y : ℂ → Fin q → ℂ) (k : ℕ) :
    remK A0 i0 P Y k 1 = ∑ i, (iter A0 i0 P k i).eval 1 * Y 1 i := by
  show ((1 : ℂ) ^ (k * i0))⁻¹ * ∑ i, (iter A0 i0 P k i).eval 1 * Y 1 i
    = ∑ i, (iter A0 i0 P k i).eval 1 * Y 1 i
  rw [one_pow, inv_one, one_mul]

theorem hasDerivAt_remK {q : ℕ} (A0 : Matrix (Fin q) (Fin q) (Polynomial ℂ)) (i0 : ℕ)
    (P : Fin q → Polynomial ℂ) (Y : ℂ → Fin q → ℂ) (hY : SolvesOn A0 i0 Y) (k : ℕ) {z : ℂ}
    (hz : z ∈ Disc) :
    HasDerivAt (remK A0 i0 P Y k) (remK A0 i0 P Y (k + 1) z) z := by
  have hz0 : z ≠ 0 := ne_zero_of_mem_Disc hz
  have hf := hasDerivAt_remainder A0 i0 (iter A0 i0 P k) Y hY hz
  have hu : HasDerivAt (fun y : ℂ => (y ^ (k * i0))⁻¹)
      (-(((k * i0 : ℕ) : ℂ) * z ^ (k * i0 - 1)) / (z ^ (k * i0)) ^ 2) z :=
    (hasDerivAt_pow (k * i0) z).inv (pow_ne_zero _ hz0)
  have hprod := hu.mul hf
  have hcase : k * i0 = 0 ∨ 1 ≤ i0 :=
    (Nat.eq_zero_or_pos i0).imp (fun h => by rw [h, Nat.mul_zero]) (fun h => h)
  have hstep : remainder (iter A0 i0 P (k + 1)) Y z
      = remainder (stepD A0 i0 (iter A0 i0 P k)) Y z
        - ((k * i0 : ℕ) : ℂ) * z ^ (i0 - 1) * remainder (iter A0 i0 P k) Y z :=
    remainder_iterStep A0 i0 (k * i0) (iter A0 i0 P k) Y z
  have hpow : z ^ ((k + 1) * i0) = z ^ (k * i0) * z ^ i0 := by
    rw [add_mul, one_mul, pow_add]
  have e : -(((k * i0 : ℕ) : ℂ) * z ^ (k * i0 - 1)) / (z ^ (k * i0)) ^ 2
        * remainder (iter A0 i0 P k) Y z
        + (z ^ (k * i0))⁻¹ * ((z ^ i0)⁻¹ * remainder (stepD A0 i0 (iter A0 i0 P k)) Y z)
      = (z ^ ((k + 1) * i0))⁻¹ * remainder (iter A0 i0 P (k + 1)) Y z := by
    rw [hstep, hpow]
    exact remK_alg z _ _ hz0 (k * i0) i0 hcase
  show HasDerivAt (fun y : ℂ => (y ^ (k * i0))⁻¹ * remainder (iter A0 i0 P k) Y y)
    ((z ^ ((k + 1) * i0))⁻¹ * remainder (iter A0 i0 P (k + 1)) Y z) z
  exact hprod.congr_deriv e

/-- **Higher derivatives of the remainder** on the disc. -/
theorem iteratedDeriv_remainder {q : ℕ} (A0 : Matrix (Fin q) (Fin q) (Polynomial ℂ)) (i0 : ℕ)
    (P : Fin q → Polynomial ℂ) (Y : ℂ → Fin q → ℂ) (hY : SolvesOn A0 i0 Y) (k : ℕ) :
    ∀ z ∈ Disc, iteratedDeriv k (remainder P Y) z = remK A0 i0 P Y k z := by
  induction k with
  | zero =>
    intro z _
    rw [iteratedDeriv_zero, remK_zero]
  | succ k ih =>
    intro z hz
    have hev : iteratedDeriv k (remainder P Y) =ᶠ[nhds z] remK A0 i0 P Y k :=
      Filter.eventuallyEq_of_mem (isOpen_Disc.mem_nhds hz) (fun x hx => ih x hx)
    rw [iteratedDeriv_succ, hev.deriv_eq]
    exact (hasDerivAt_remK A0 i0 P Y hY k hz).deriv

/-- The derivatives at `z = 1`. -/
theorem iteratedDeriv_remainder_one {q : ℕ} (A0 : Matrix (Fin q) (Fin q) (Polynomial ℂ))
    (i0 : ℕ) (P : Fin q → Polynomial ℂ) (Y : ℂ → Fin q → ℂ) (hY : SolvesOn A0 i0 Y) (k : ℕ) :
    iteratedDeriv k (remainder P Y) 1 = ∑ i, (iter A0 i0 P k i).eval 1 * Y 1 i :=
  (iteratedDeriv_remainder A0 i0 P Y hY k 1 one_mem_Disc).trans (remK_one A0 i0 P Y k)

end EFun

end
