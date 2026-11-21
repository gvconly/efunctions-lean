-- Siegel's lemma over ℤ (from Mathlib), in the form used here: a bound for the entries of the
-- matrix gives a bound for the coordinates of the solution.
import Mathlib

set_option linter.deprecated false

noncomputable section

namespace EFun

theorem siegel_int {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℤ)
    (hn : Fintype.card α < Fintype.card β) (hm : 0 < Fintype.card α) (c : ℝ) (hc : 1 ≤ c)
    (hA : ∀ i j, |((A i j : ℤ) : ℝ)| ≤ c) :
    ∃ t : β → ℤ, t ≠ 0 ∧ A.mulVec t = 0 ∧ ∀ j, |((t j : ℤ) : ℝ)| ≤
      ((Fintype.card β : ℝ) * c)
        ^ ((Fintype.card α : ℝ) / ((Fintype.card β : ℝ) - (Fintype.card α : ℝ))) := by
  obtain ⟨t, ht, hAt, hnorm⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A hn hm
  refine ⟨t, ht, hAt, fun j => ?_⟩
  have h1 : |((t j : ℤ) : ℝ)| ≤ ‖t‖ := by
    have h := norm_le_pi_norm t j
    rw [Int.norm_eq_abs] at h
    exact h
  have hlt : (Fintype.card α : ℝ) ≤ (Fintype.card β : ℝ) := by exact_mod_cast hn.le
  have hexp : 0 ≤ (Fintype.card α : ℝ) / ((Fintype.card β : ℝ) - (Fintype.card α : ℝ)) :=
    div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hlt)
  refine h1.trans (hnorm.trans ?_)
  refine Real.rpow_le_rpow
    (mul_nonneg (Nat.cast_nonneg _) (le_trans zero_le_one (le_max_left _ _))) ?_ hexp
  refine mul_le_mul_of_nonneg_left (max_le hc ?_) (Nat.cast_nonneg _)
  refine (Matrix.norm_le_iff (by linarith)).mpr (fun i j => ?_)
  rw [Int.norm_eq_abs]
  exact hA i j

end EFun

end
