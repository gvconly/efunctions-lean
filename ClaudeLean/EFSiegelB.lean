-- The functions ψ_j of the Siegel construction: convergence, the value as ∑ p_i(z) E_{i,j}(z), and
-- the bound   |ψ_j(z)| ≤ r M B C · (2 C R)^K / K! · T(2 C R)   for |z| ≤ R,
-- when ψ_j = O(z^K) and |π| ≤ B   (T(x) = ∑ x^n / n!).
import Mathlib
import ClaudeLean.EFSiegelE
import ClaudeLean.EFSeries

set_option linter.deprecated false

noncomputable section

namespace EFun

/-- `T(x) = ∑ x^n / n!`. -/
def expSum (x : ℝ) : ℝ := ∑' n : ℕ, x ^ n / (n.factorial : ℝ)

theorem absConv_of_grow {g : PowerSeries ℚ} (h : EGrow g) : AbsConv g := by
  intro z
  obtain ⟨C, hC⟩ := h
  have hs : Summable fun N : ℕ => (C : ℝ) * (((C : ℝ) * ‖z‖) ^ N / (N.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial ((C : ℝ) * ‖z‖)).mul_left _
  exact Summable.of_nonneg_of_le (fun N => norm_nonneg _) (norm_term_le g C hC z) hs

theorem absConv_psiS {r u M : ℕ} (E : Fin r → Fin u → PowerSeries ℚ) (hE : ∀ i j, EG (E i j))
    (π : Fin r × Fin M → ℤ) (j : Fin u) : AbsConv (psiS E π j) := by
  show AbsConv (∑ i, (polS π i : PowerSeries ℚ) * E i j)
  exact AbsConv.sum _ _ (fun i _ => (absConv_poly _).mul (absConv_of_grow (hE i j).grow))

/-- `ψ_j(z) = ∑_i p_i(z) E_{i,j}(z)`. -/
theorem efun_psiS {r u M : ℕ} (E : Fin r → Fin u → PowerSeries ℚ) (hE : ∀ i j, EG (E i j))
    (π : Fin r × Fin M → ℤ) (j : Fin u) (z : ℂ) :
    efun (psiS E π j) z
      = ∑ i, Polynomial.eval₂ (algebraMap ℚ ℂ) z (polS π i) * efun (E i j) z := by
  have h : efun (∑ i, (polS π i : PowerSeries ℚ) * E i j) z
      = ∑ i, efun ((polS π i : PowerSeries ℚ) * E i j) z :=
    efun_sum Finset.univ (fun i => (polS π i : PowerSeries ℚ) * E i j)
      (fun i _ => (absConv_poly _).mul (absConv_of_grow (hE i j).grow)) z
  refine h.trans ?_
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [efun_mul (absConv_poly _) (absConv_of_grow (hE i j).grow), efun_poly]

/-! ### The coefficients of `ψ_j` -/

theorem ecoeff_psiS_le {r u M : ℕ} (E : Fin r → Fin u → PowerSeries ℚ) (C : ℕ) (hC1 : 1 ≤ C)
    (hgrow : ∀ i j N, |ecoeff (E i j) N| ≤ (C : ℚ) ^ (N + 1))
    (π : Fin r × Fin M → ℤ) (B : ℕ) (hB : ∀ x, |((π x : ℤ) : ℚ)| ≤ (B : ℚ)) (j : Fin u)
    (N : ℕ) :
    |ecoeff (psiS E π j) N| ≤ ((r * M * B * C : ℕ) : ℚ) * ((2 * C : ℕ) : ℚ) ^ N := by
  have hC1q : (1 : ℚ) ≤ (C : ℚ) := by exact_mod_cast hC1
  have hb0 : (0 : ℚ) ≤ 2 ^ N * (B : ℚ) * (C : ℚ) ^ (N + 1) := by positivity
  have hterm : ∀ (i : Fin r) (ν : Fin M),
      |(if (ν : ℕ) ≤ N then (N.choose (ν : ℕ) : ℚ) * ((π (i, ν) : ℤ) : ℚ)
        * ecoeff (E i j) (N - (ν : ℕ)) else 0)| ≤ 2 ^ N * (B : ℚ) * (C : ℚ) ^ (N + 1) := by
    intro i ν
    by_cases h : (ν : ℕ) ≤ N
    · rw [if_pos h, abs_mul, abs_mul, Nat.abs_cast]
      have hch : ((N.choose (ν : ℕ) : ℕ) : ℚ) ≤ 2 ^ N := by
        exact_mod_cast Nat.choose_le_two_pow N (ν : ℕ)
      have hg : |ecoeff (E i j) (N - (ν : ℕ))| ≤ (C : ℚ) ^ (N + 1) :=
        (hgrow i j _).trans (pow_le_pow_right₀ hC1q (by omega))
      exact mul_le_mul (mul_le_mul hch (hB _) (abs_nonneg _) (by positivity)) hg
        (abs_nonneg _) (by positivity)
    · rw [if_neg h, abs_zero]
      exact hb0
  rw [ecoeff_psiS]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h2 : ∀ i : Fin r,
      |∑ ν : Fin M, (if (ν : ℕ) ≤ N then (N.choose (ν : ℕ) : ℚ) * ((π (i, ν) : ℤ) : ℚ)
        * ecoeff (E i j) (N - (ν : ℕ)) else 0)|
        ≤ (M : ℚ) * (2 ^ N * (B : ℚ) * (C : ℚ) ^ (N + 1)) := by
    intro i
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (fun ν _ => hterm i ν)).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (Finset.sum_le_sum (fun i _ => h2 i)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-! ### The tail of a series vanishing to order `K` -/

theorem efun_tail_le (g : PowerSeries ℚ) (hg : AbsConv g) (K : ℕ)
    (hK : ∀ N : ℕ, N < K → PowerSeries.coeff N g = 0) (A D : ℝ) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hgr : ∀ N : ℕ, |((ecoeff g N : ℚ) : ℝ)| ≤ A * D ^ N) (z : ℂ) (R : ℝ) (hz : ‖z‖ ≤ R) :
    ‖efun g z‖ ≤ A * ((D * R) ^ K / (K.factorial : ℝ)) * expSum (D * R) := by
  have hR : 0 ≤ R := (norm_nonneg z).trans hz
  have hx : 0 ≤ D * R := mul_nonneg hD hR
  have hterm : ∀ n : ℕ, ‖cc g n * z ^ n‖ ≤ A * ((D * R) ^ n / (n.factorial : ℝ)) := by
    intro n
    have hn : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
    have h3 : ((PowerSeries.coeff n g : ℚ) : ℝ)
        = ((ecoeff g n : ℚ) : ℝ) / (n.factorial : ℝ) := by
      rw [eq_div_iff hn.ne']
      unfold ecoeff
      push_cast
      ring
    have h4 : ‖cc g n‖ ≤ A * D ^ n / (n.factorial : ℝ) := by
      unfold cc
      rw [norm_ratCast_complex, h3, abs_div, abs_of_pos hn, div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hgr n) (inv_nonneg.mpr hn.le)
    rw [norm_mul, norm_pow]
    have h5 : ‖z‖ ^ n ≤ R ^ n := pow_le_pow_left₀ (norm_nonneg z) hz n
    have h6 : ‖cc g n‖ * ‖z‖ ^ n ≤ (A * D ^ n / (n.factorial : ℝ)) * R ^ n :=
      mul_le_mul h4 h5 (pow_nonneg (norm_nonneg z) n)
        (div_nonneg (mul_nonneg hA (pow_nonneg hD n)) hn.le)
    have e : (A * D ^ n / (n.factorial : ℝ)) * R ^ n
        = A * ((D * R) ^ n / (n.factorial : ℝ)) := by
      rw [mul_pow]
      ring
    exact h6.trans (le_of_eq e)
  have hsum : Summable fun n : ℕ => ‖cc g n * z ^ n‖ := hg z
  have hsumf : Summable fun n : ℕ => cc g n * z ^ n := hsum.of_norm
  have h0 : ∑ i ∈ Finset.range K, cc g i * z ^ i = 0 :=
    Finset.sum_eq_zero (fun i hi => by
      have hi' : i < K := Finset.mem_range.mp hi
      have hc : cc g i = 0 := by
        unfold cc
        rw [hK i hi', Rat.cast_zero]
      rw [hc, zero_mul])
  have hsplit : ∑ i ∈ Finset.range K, cc g i * z ^ i
      + ∑' i : ℕ, cc g (i + K) * z ^ (i + K) = ∑' i : ℕ, cc g i * z ^ i :=
    Summable.sum_add_tsum_nat_add K hsumf
  rw [h0, zero_add] at hsplit
  have hefun : efun g z = ∑' i : ℕ, cc g (i + K) * z ^ (i + K) := hsplit.symm
  have hfact : ∀ N : ℕ, (K.factorial : ℝ) * (N.factorial : ℝ) ≤ ((N + K).factorial : ℝ) := by
    intro N
    have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left K N)
    rw [Nat.add_sub_cancel] at h1
    have h2 : 0 < (N + K).choose K := Nat.choose_pos (Nat.le_add_left K N)
    have h3 : K.factorial * N.factorial ≤ (N + K).factorial := by
      rw [← h1]
      exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ h2)
    exact_mod_cast h3
  have hterm2 : ∀ N : ℕ, ‖cc g (N + K) * z ^ (N + K)‖
      ≤ A * ((D * R) ^ K / (K.factorial : ℝ)) * ((D * R) ^ N / (N.factorial : ℝ)) := by
    intro N
    refine (hterm (N + K)).trans ?_
    have hK0 : (0 : ℝ) < (K.factorial : ℝ) := by exact_mod_cast K.factorial_pos
    have hN0 : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast N.factorial_pos
    have hNK0 : (0 : ℝ) < ((N + K).factorial : ℝ) := by exact_mod_cast (N + K).factorial_pos
    have hc0 : 0 ≤ (D * R) ^ K / (K.factorial : ℝ) * ((D * R) ^ N / (N.factorial : ℝ)) :=
      mul_nonneg (div_nonneg (pow_nonneg hx K) hK0.le) (div_nonneg (pow_nonneg hx N) hN0.le)
    have e : (D * R) ^ K / (K.factorial : ℝ) * ((D * R) ^ N / (N.factorial : ℝ))
        * ((K.factorial : ℝ) * (N.factorial : ℝ)) = (D * R) ^ (N + K) := by
      have e' : (D * R) ^ K / (K.factorial : ℝ) * ((D * R) ^ N / (N.factorial : ℝ))
          * ((K.factorial : ℝ) * (N.factorial : ℝ))
          = (D * R) ^ N * (D * R) ^ K * ((K.factorial : ℝ) / (K.factorial : ℝ))
            * ((N.factorial : ℝ) / (N.factorial : ℝ)) := by ring
      rw [e', div_self hK0.ne', div_self hN0.ne', mul_one, mul_one, pow_add]
    have h7 : (D * R) ^ (N + K)
        ≤ (D * R) ^ K / (K.factorial : ℝ) * ((D * R) ^ N / (N.factorial : ℝ))
          * ((N + K).factorial : ℝ) := by
      rw [← e]
      exact mul_le_mul_of_nonneg_left (hfact N) hc0
    have h8 : (D * R) ^ (N + K) / ((N + K).factorial : ℝ)
        ≤ (D * R) ^ K / (K.factorial : ℝ) * ((D * R) ^ N / (N.factorial : ℝ)) :=
      (div_le_iff₀ hNK0).mpr h7
    have h9 := mul_le_mul_of_nonneg_left h8 hA
    exact h9.trans (le_of_eq (mul_assoc _ _ _).symm)
  have hs' : Summable fun i : ℕ => ‖cc g (i + K) * z ^ (i + K)‖ :=
    (summable_nat_add_iff (f := fun n : ℕ => ‖cc g n * z ^ n‖) K).mpr hsum
  have hb : Summable fun i : ℕ =>
      A * ((D * R) ^ K / (K.factorial : ℝ)) * ((D * R) ^ i / (i.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial (D * R)).mul_left _
  rw [hefun]
  refine (norm_tsum_le_tsum_norm hs').trans ?_
  refine (Summable.tsum_le_tsum hterm2 hs' hb).trans (le_of_eq ?_)
  exact Summable.tsum_mul_left _ (Real.summable_pow_div_factorial (D * R))

/-! ### The bound for `ψ_j` -/

theorem psiS_bound {r u : ℕ} (E : Fin r → Fin u → PowerSeries ℚ) (hE : ∀ i j, EG (E i j)) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (M : ℕ) (π : Fin r × Fin M → ℤ) (B : ℕ),
      (∀ x, |((π x : ℤ) : ℝ)| ≤ (B : ℝ)) →
      ∀ (j : Fin u) (K : ℕ), (∀ N : ℕ, N < K → PowerSeries.coeff N (psiS E π j) = 0) →
      ∀ (z : ℂ) (R : ℝ), ‖z‖ ≤ R →
        ‖efun (psiS E π j) z‖ ≤ ((r * M * B * C : ℕ) : ℝ)
          * ((((2 * C : ℕ) : ℝ) * R) ^ K / (K.factorial : ℝ))
          * expSum (((2 * C : ℕ) : ℝ) * R) := by
  obtain ⟨C, hC1, hgrow0, _⟩ :=
    eg_uniform (fun x : Fin r × Fin u => E x.1 x.2) (fun x => hE x.1 x.2)
  have hgrow : ∀ i j N, |ecoeff (E i j) N| ≤ (C : ℚ) ^ (N + 1) :=
    fun i j N => hgrow0 (i, j) N
  refine ⟨C, hC1, ?_⟩
  intro M π B hB j K hK z R hz
  have hBq : ∀ x, |((π x : ℤ) : ℚ)| ≤ (B : ℚ) := by
    intro x
    have h1 : ((|π x| : ℤ) : ℝ) ≤ (((B : ℕ) : ℤ) : ℝ) := by
      rw [Int.cast_abs, Int.cast_natCast]
      exact hB x
    have h2 : |π x| ≤ ((B : ℕ) : ℤ) := Int.cast_le.mp h1
    have h3 : ((|π x| : ℤ) : ℚ) ≤ (((B : ℕ) : ℤ) : ℚ) := Int.cast_le.mpr h2
    rw [Int.cast_abs, Int.cast_natCast] at h3
    exact h3
  have hgr : ∀ N : ℕ, |((ecoeff (psiS E π j) N : ℚ) : ℝ)|
      ≤ ((r * M * B * C : ℕ) : ℝ) * (((2 * C : ℕ) : ℝ)) ^ N := by
    intro N
    have h1 : ((|ecoeff (psiS E π j) N| : ℚ) : ℝ)
        ≤ ((((r * M * B * C : ℕ) : ℚ) * ((2 * C : ℕ) : ℚ) ^ N : ℚ) : ℝ) :=
      Rat.cast_le.mpr (ecoeff_psiS_le E C hC1 hgrow π B hBq j N)
    rw [Rat.cast_abs, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_natCast] at h1
    exact h1
  exact efun_tail_le (psiS E π j) (absConv_psiS E hE π j) K hK _ _ (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hgr z R hz

end EFun

end
