-- A function ℕ → ℕ with values ≥ 1 and polynomially bounded cannot grow by a fixed factor > 1 at
-- every step: for every ε > 0 there is D ≥ 2 with (1 − ε) f(D) ≤ f(D − 1).   (No monotonicity is used.)
import Mathlib

noncomputable section

namespace EFun

theorem exists_slow_growth (N : ℕ) (f : ℕ → ℕ) (h1 : ∀ j, 1 ≤ f j)
    (h2 : ∀ j, f j ≤ (j + 1) ^ N) (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℕ, 2 ≤ D ∧ (1 - ε) * (f D : ℝ) ≤ (f (D - 1) : ℝ) := by
  by_cases hε1 : 1 ≤ ε
  · refine ⟨2, le_refl 2, ?_⟩
    have h0 : (0 : ℝ) ≤ (f 2 : ℝ) := Nat.cast_nonneg _
    have h0' : (0 : ℝ) ≤ (f (2 - 1) : ℝ) := Nat.cast_nonneg _
    have h3 : 0 ≤ (ε - 1) * (f 2 : ℝ) := mul_nonneg (sub_nonneg.mpr hε1) h0
    linarith
  · have hδ1 : 1 - ε < 1 := by linarith
    have hδ0 : 0 < 1 - ε := by
      have : ε < 1 := not_le.mp hε1
      linarith
    by_contra hcon
    have hcon' : ∀ D : ℕ, 2 ≤ D → (f (D - 1) : ℝ) < (1 - ε) * (f D : ℝ) := by
      intro D hD
      by_contra hle
      exact hcon ⟨D, hD, not_lt.mp hle⟩
    -- (1 − ε)^m f(m+1) ≥ 1
    have g : ∀ m : ℕ, (1 : ℝ) ≤ (1 - ε) ^ m * (f (m + 1) : ℝ) := by
      intro m
      induction m with
      | zero =>
        have h3 : (1 : ℝ) ≤ (f 1 : ℝ) := by exact_mod_cast h1 1
        show (1 : ℝ) ≤ (1 - ε) ^ 0 * (f 1 : ℝ)
        rw [pow_zero, one_mul]
        exact h3
      | succ m ih =>
        have hc := hcon' (m + 2) (by omega)
        have e : m + 2 - 1 = m + 1 := by omega
        rw [e] at hc
        have hpos : (0 : ℝ) < (1 - ε) ^ m := pow_pos hδ0 m
        have h3 : (1 - ε) ^ m * (f (m + 1) : ℝ) ≤ (1 - ε) ^ m * ((1 - ε) * (f (m + 2) : ℝ)) :=
          mul_le_mul_of_nonneg_left (le_of_lt hc) (le_of_lt hpos)
        have e2 : (1 - ε) ^ (m + 1) * (f (m + 2) : ℝ)
            = (1 - ε) ^ m * ((1 - ε) * (f (m + 2) : ℝ)) := by
          rw [pow_succ]
          ring
        show (1 : ℝ) ≤ (1 - ε) ^ (m + 1) * (f (m + 2) : ℝ)
        rw [e2]
        exact le_trans ih h3
    -- but n^N (1 − ε)^n → 0
    have hr : (1 : ℝ) < 1 / (1 - ε) := by
      exact (lt_div_iff₀ hδ0).mpr (by linarith)
    have hsq : (0 : ℝ) < (1 - ε) ^ 2 := pow_pos hδ0 2
    have ht := tendsto_pow_const_div_const_pow_of_one_lt N hr
    have hev : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ N / (1 / (1 - ε)) ^ n < (1 - ε) ^ 2 := by
      exact ht.eventually_lt_const hsq
    obtain ⟨n0, hn0⟩ := Filter.eventually_atTop.mp hev
    have h5 : ((n0 + 1 + 1 : ℕ) : ℝ) ^ N / (1 / (1 - ε)) ^ (n0 + 1 + 1) < (1 - ε) ^ 2 :=
      hn0 (n0 + 1 + 1) (by omega)
    have h6 : (f (n0 + 1) : ℝ) ≤ ((n0 + 1 + 1 : ℕ) : ℝ) ^ N := by
      exact_mod_cast h2 (n0 + 1)
    have h7 := g n0
    have e1 : ((n0 + 1 + 1 : ℕ) : ℝ) ^ N / (1 / (1 - ε)) ^ (n0 + 1 + 1)
        = (1 - ε) ^ 2 * ((1 - ε) ^ n0 * ((n0 + 1 + 1 : ℕ) : ℝ) ^ N) := by
      rw [one_div, inv_pow, div_inv_eq_mul, pow_succ, pow_succ]
      ring
    rw [e1] at h5
    have hpos : (0 : ℝ) < (1 - ε) ^ n0 := pow_pos hδ0 n0
    have h8 : (1 - ε) ^ n0 * (f (n0 + 1) : ℝ)
        ≤ (1 - ε) ^ n0 * ((n0 + 1 + 1 : ℕ) : ℝ) ^ N :=
      mul_le_mul_of_nonneg_left h6 (le_of_lt hpos)
    have h9 : (1 - ε) ^ 2 * 1
        ≤ (1 - ε) ^ 2 * ((1 - ε) ^ n0 * ((n0 + 1 + 1 : ℕ) : ℝ) ^ N) :=
      mul_le_mul_of_nonneg_left (le_trans h7 h8) (le_of_lt hsq)
    rw [mul_one] at h9
    exact absurd h5 (not_lt.mpr h9)

end EFun

end
