-- Preparations for the linear forms.
--   intPoly_polS : (M-1)! · p_i ∈ ℤ[X] for p_i = ∑_{ν<M} π_{i,ν} X^ν/ν!;
--   norm_eval_polS_le : |p_i(z)| ≤ B · ∑ R^n/n!  for |z| ≤ R, |π| ≤ B;
--   inj_of_rank : a T × r matrix of rank ≥ r has trivial kernel.
import Mathlib
import ClaudeLean.EFIterQ
import ClaudeLean.EFSiegelB

set_option linter.deprecated false

noncomputable section

namespace EFun
open Polynomial

theorem intPoly_polS {r M : ℕ} (π : Fin r × Fin M → ℤ) (i : Fin r) :
    C (((M - 1).factorial : ℕ) : ℚ) * polS π i ∈ intPoly := by
  unfold polS
  rw [Finset.mul_sum]
  refine sum_mem (fun ν _ => ?_)
  have hνM : (ν : ℕ) ≤ M - 1 := by
    have := ν.2
    omega
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hνM
  have hν0 : (((ν : ℕ).factorial : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (ν : ℕ).factorial_ne_zero
  have hq : (((M - 1).factorial : ℕ) : ℚ)
        * (((π (i, ν) : ℤ) : ℚ) / (((ν : ℕ).factorial : ℕ) : ℚ))
      = ((π (i, ν) * (c : ℤ) : ℤ) : ℚ) := by
    rw [hc]
    push_cast
    field_simp
  have e2 : C (((M - 1).factorial : ℕ) : ℚ)
        * (C (((π (i, ν) : ℤ) : ℚ) / (((ν : ℕ).factorial : ℕ) : ℚ)) * X ^ (ν : ℕ))
      = C ((π (i, ν) * (c : ℤ) : ℤ) : ℚ) * X ^ (ν : ℕ) := by
    rw [← mul_assoc, ← C_mul, hq]
  have hmem : C ((π (i, ν) * (c : ℤ) : ℤ) : ℚ) * X ^ (ν : ℕ) ∈ intPoly :=
    mul_mem (intPoly_C_int _) (pow_mem intPoly_X _)
  show C (((M - 1).factorial : ℕ) : ℚ)
      * (C (((π (i, ν) : ℤ) : ℚ) / (((ν : ℕ).factorial : ℕ) : ℚ)) * X ^ (ν : ℕ)) ∈ intPoly
  rw [e2]
  exact hmem

theorem eval₂_polS {r M : ℕ} (π : Fin r × Fin M → ℤ) (i : Fin r) (z : ℂ) :
    Polynomial.eval₂ (algebraMap ℚ ℂ) z (polS π i)
      = ∑ ν : Fin M, algebraMap ℚ ℂ (((π (i, ν) : ℤ) : ℚ) / (((ν : ℕ).factorial : ℕ) : ℚ))
          * z ^ (ν : ℕ) := by
  unfold polS
  rw [Polynomial.eval₂_finsetSum]
  exact Finset.sum_congr rfl (fun ν _ => by
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow])

theorem norm_eval_polS_le {r M : ℕ} (π : Fin r × Fin M → ℤ) (B : ℕ)
    (hB : ∀ x, |((π x : ℤ) : ℝ)| ≤ (B : ℝ)) (i : Fin r) (z : ℂ) (R : ℝ) (hz : ‖z‖ ≤ R) :
    ‖Polynomial.eval₂ (algebraMap ℚ ℂ) z (polS π i)‖ ≤ (B : ℝ) * expSum R := by
  have hR : 0 ≤ R := (norm_nonneg z).trans hz
  have hterm : ∀ ν : Fin M,
      ‖algebraMap ℚ ℂ (((π (i, ν) : ℤ) : ℚ) / (((ν : ℕ).factorial : ℕ) : ℚ)) * z ^ (ν : ℕ)‖
        ≤ (B : ℝ) * (R ^ (ν : ℕ) / ((ν : ℕ).factorial : ℝ)) := by
    intro ν
    have hf : (0 : ℝ) < ((ν : ℕ).factorial : ℝ) := by exact_mod_cast (ν : ℕ).factorial_pos
    have hc : algebraMap ℚ ℂ (((π (i, ν) : ℤ) : ℚ) / (((ν : ℕ).factorial : ℕ) : ℚ))
        = (((((π (i, ν) : ℤ) : ℚ) / (((ν : ℕ).factorial : ℕ) : ℚ) : ℚ)) : ℂ) :=
      eq_ratCast (algebraMap ℚ ℂ) _
    have h1 : ‖algebraMap ℚ ℂ (((π (i, ν) : ℤ) : ℚ) / (((ν : ℕ).factorial : ℕ) : ℚ))‖
        = |((π (i, ν) : ℤ) : ℝ)| / ((ν : ℕ).factorial : ℝ) := by
      rw [hc, norm_ratCast_complex, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, abs_div,
        abs_of_pos hf]
    have h2 : |((π (i, ν) : ℤ) : ℝ)| / ((ν : ℕ).factorial : ℝ)
        ≤ (B : ℝ) / ((ν : ℕ).factorial : ℝ) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hB (i, ν)) (inv_nonneg.mpr hf.le)
    have h3 : ‖z‖ ^ (ν : ℕ) ≤ R ^ (ν : ℕ) := pow_le_pow_left₀ (norm_nonneg z) hz _
    have h4 := mul_le_mul h2 h3 (pow_nonneg (norm_nonneg z) _)
      (div_nonneg (Nat.cast_nonneg B) hf.le)
    rw [norm_mul, norm_pow, h1]
    exact h4.trans (le_of_eq (by ring))
  have hsum : ∑ ν : Fin M, (B : ℝ) * (R ^ (ν : ℕ) / ((ν : ℕ).factorial : ℝ))
      = (B : ℝ) * ∑ n ∈ Finset.range M, R ^ n / (n.factorial : ℝ) :=
    (Fin.sum_univ_eq_sum_range (fun n => (B : ℝ) * (R ^ n / (n.factorial : ℝ))) M).trans
      (Finset.mul_sum _ _ _).symm
  have htail : ∑ n ∈ Finset.range M, R ^ n / (n.factorial : ℝ) ≤ expSum R :=
    Summable.sum_le_tsum (f := fun n : ℕ => R ^ n / (n.factorial : ℝ)) (Finset.range M)
      (fun n _ => div_nonneg (pow_nonneg hR n) (Nat.cast_nonneg _))
      (Real.summable_pow_div_factorial R)
  rw [eval₂_polS]
  refine (norm_sum_le _ _).trans ?_
  refine ((Finset.sum_le_sum (fun ν _ => hterm ν)).trans (le_of_eq hsum)).trans ?_
  exact mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg B)

/-- A matrix with `r` columns and rank at least `r` has trivial kernel. -/
theorem inj_of_rank {T r : ℕ} (v : Fin T → Fin r → ℂ) (h : r ≤ (Matrix.of v).rank)
    (u : Fin r → ℂ) (hu : ∀ k, ∑ i, v k i * u i = 0) : u = 0 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.of v).mulVecLin
  have h2 : Module.finrank ℂ (Fin r → ℂ) = r := Module.finrank_fin_fun ℂ
  have h3 : r ≤ Module.finrank ℂ (LinearMap.range (Matrix.of v).mulVecLin) := h
  rw [h2] at h1
  have h4 : Module.finrank ℂ (LinearMap.ker (Matrix.of v).mulVecLin) = 0 := by omega
  have h5 : LinearMap.ker (Matrix.of v).mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h4
  have h6 : u ∈ LinearMap.ker (Matrix.of v).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext k
    exact hu k
  rw [h5] at h6
  exact (Submodule.mem_bot ℂ).mp h6

end EFun

end
