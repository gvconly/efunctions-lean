-- Siegel's lemma for a matrix of series of the class EG.
--   E_{i,j} (i < r, j < u) in EG;  unknown integers π_{i,ν} (i < r, ν < M);
--   p_i = ∑_ν π_{i,ν} z^ν / ν!,   ψ_j = ∑_i p_i E_{i,j}.
-- If  u K Q + u M ≤ r M Q  then there is π ≠ 0 with |π_{i,ν}| ≤ C0^(M Q) and ψ_j = O(z^K) for all j.
import Mathlib
import ClaudeLean.EFEG
import ClaudeLean.EFSiegelInt

set_option linter.deprecated false

noncomputable section

namespace EFun

/-! ### Uniform constants for a finite family -/

theorem prod_le_prod_nat {ι : Type*} (s : Finset ι) (f g : ι → ℕ) :
    (∀ i ∈ s, f i ≤ g i) → ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp
  · intro a s ha ih h
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Nat.mul_le_mul (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem eg_uniform {ι : Type*} [Fintype ι] (g : ι → PowerSeries ℚ) (h : ∀ a, EG (g a)) :
    ∃ C : ℕ, 1 ≤ C ∧ (∀ a N, |ecoeff (g a) N| ≤ (C : ℚ) ^ (N + 1)) ∧
      ∀ N : ℕ, ∃ Δ : ℕ, 0 < Δ ∧ Δ ≤ C ^ (N + 1) ∧
        ∀ a, ∀ N' : ℕ, N' ≤ N → ∃ z : ℤ, (Δ : ℚ) * ecoeff (g a) N' = (z : ℚ) := by
  classical
  have hg : ∀ a, ∃ C : ℕ, ∀ N : ℕ, |ecoeff (g a) N| ≤ (C : ℚ) ^ (N + 1) := fun a => (h a).grow
  have hd : ∀ a, ∃ C : ℕ, ∀ N : ℕ, ∃ Δ : ℕ, 0 < Δ ∧ Δ ≤ C ^ (N + 1) ∧
      ∀ N' : ℕ, N' ≤ N → ∃ z : ℤ, (Δ : ℚ) * ecoeff (g a) N' = (z : ℚ) := fun a => (h a).den
  choose Cg hCg using hg
  choose Cd hCd using hd
  choose Δ hΔpos hΔle hΔz using hCd
  refine ⟨∑ a, Cg a + ∏ a, Cd a + 1, by omega, fun a N => ?_,
    fun N => ⟨∏ a, Δ a N, ?_, ?_, fun a N' hN' => ?_⟩⟩
  · have h0 : Cg a ≤ ∑ x, Cg x :=
      Finset.single_le_sum (f := Cg) (fun i _ => Nat.zero_le _) (Finset.mem_univ a)
    have h1 : Cg a ≤ ∑ a, Cg a + ∏ a, Cd a + 1 := by omega
    have h2 : (Cg a : ℚ) ≤ ((∑ a, Cg a + ∏ a, Cd a + 1 : ℕ) : ℚ) := Nat.cast_le.mpr h1
    exact (hCg a N).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) h2 _)
  · exact Finset.prod_pos (fun a _ => hΔpos a N)
  · have h1 : ∏ a, Δ a N ≤ ∏ a, Cd a ^ (N + 1) :=
      prod_le_prod_nat Finset.univ (fun a => Δ a N) (fun a => Cd a ^ (N + 1))
        (fun a _ => hΔle a N)
    have h2 : ∏ a, Cd a ^ (N + 1) = (∏ a, Cd a) ^ (N + 1) := Finset.prod_pow _ _ _
    have h3 : (∏ a, Cd a) ^ (N + 1) ≤ (∑ a, Cg a + ∏ a, Cd a + 1) ^ (N + 1) :=
      Nat.pow_le_pow_left (by omega) _
    exact (h1.trans (le_of_eq h2)).trans h3
  · obtain ⟨z, hz⟩ := hΔz a N N' hN'
    refine ⟨((∏ x ∈ Finset.univ.erase a, Δ x N : ℕ) : ℤ) * z, ?_⟩
    have e1 : ∏ x, Δ x N = Δ a N * ∏ x ∈ Finset.univ.erase a, Δ x N :=
      (Finset.mul_prod_erase Finset.univ (fun x => Δ x N) (Finset.mem_univ a)).symm
    have e2 : ((∏ x, Δ x N : ℕ) : ℚ)
        = (Δ a N : ℚ) * ((∏ x ∈ Finset.univ.erase a, Δ x N : ℕ) : ℚ) := by
      have e3 : ((∏ x, Δ x N : ℕ) : ℚ)
          = ((Δ a N * ∏ x ∈ Finset.univ.erase a, Δ x N : ℕ) : ℚ) :=
        congrArg (fun n : ℕ => (n : ℚ)) e1
      rw [e3, Nat.cast_mul]
    rw [e2, Int.cast_mul, Int.cast_natCast, ← hz]
    ring

/-! ### The coefficients of `p · g` -/

theorem coe_finsum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) :
    ((∑ i ∈ s, f i : Polynomial ℚ) : PowerSeries ℚ) = ∑ i ∈ s, (f i : PowerSeries ℚ) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty, Finset.sum_empty, Polynomial.coe_zero]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coe_add, ih]

theorem ecoeff_sum {ι : Type*} (s : Finset ι) (g : ι → PowerSeries ℚ) (N : ℕ) :
    ecoeff (∑ i ∈ s, g i) N = ∑ i ∈ s, ecoeff (g i) N := by
  unfold ecoeff
  rw [map_sum, Finset.mul_sum]

theorem coe_term_mul (c : ℚ) (ν : ℕ) (g : PowerSeries ℚ) :
    ((Polynomial.C c * Polynomial.X ^ ν : Polynomial ℚ) : PowerSeries ℚ) * g
      = c • (PowerSeries.X ^ ν * g) := by
  rw [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X, mul_assoc,
    ← PowerSeries.smul_eq_C_mul]

theorem ecoeff_term (a : ℚ) (ν N : ℕ) (g : PowerSeries ℚ) :
    ecoeff (((Polynomial.C (a / (ν.factorial : ℚ)) * Polynomial.X ^ ν : Polynomial ℚ) :
        PowerSeries ℚ) * g) N
      = if ν ≤ N then (N.choose ν : ℚ) * a * ecoeff g (N - ν) else 0 := by
  rw [coe_term_mul, ecoeff_smul]
  unfold ecoeff
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases h : ν ≤ N
  · rw [if_pos h, if_pos h]
    have hf : (N.factorial : ℚ)
        = (N.choose ν : ℚ) * (ν.factorial : ℚ) * ((N - ν).factorial : ℚ) := by
      have h0 := Nat.choose_mul_factorial_mul_factorial h
      exact_mod_cast h0.symm
    have hν : (ν.factorial : ℚ) ≠ 0 := by exact_mod_cast ν.factorial_ne_zero
    have e : ∀ c : ℚ, a / (ν.factorial : ℚ)
        * ((N.choose ν : ℚ) * (ν.factorial : ℚ) * ((N - ν).factorial : ℚ) * c)
        = (N.choose ν : ℚ) * a * (((N - ν).factorial : ℚ) * c) := by
      intro c
      have e' : a / (ν.factorial : ℚ)
          * ((N.choose ν : ℚ) * (ν.factorial : ℚ) * ((N - ν).factorial : ℚ) * c)
          = (N.choose ν : ℚ) * a * (((N - ν).factorial : ℚ) * c)
            * ((ν.factorial : ℚ) / (ν.factorial : ℚ)) := by ring
      rw [e', div_self hν, mul_one]
    rw [hf]
    exact e _
  · rw [if_neg h, if_neg h, mul_zero, mul_zero]

/-! ### The polynomials and the series of the construction -/

/-- `p_i = ∑_{ν < M} π_{i,ν} z^ν / ν!`. -/
def polS {r M : ℕ} (π : Fin r × Fin M → ℤ) (i : Fin r) : Polynomial ℚ :=
  ∑ ν : Fin M, Polynomial.C (((π (i, ν) : ℤ) : ℚ) / (((ν : ℕ).factorial : ℕ) : ℚ))
    * Polynomial.X ^ (ν : ℕ)

/-- `ψ_j = ∑_i p_i E_{i,j}`. -/
def psiS {r u M : ℕ} (E : Fin r → Fin u → PowerSeries ℚ) (π : Fin r × Fin M → ℤ)
    (j : Fin u) : PowerSeries ℚ :=
  ∑ i, (polS π i : PowerSeries ℚ) * E i j

theorem ecoeff_psiS {r u M : ℕ} (E : Fin r → Fin u → PowerSeries ℚ) (π : Fin r × Fin M → ℤ)
    (j : Fin u) (N : ℕ) :
    ecoeff (psiS E π j) N = ∑ i, ∑ ν : Fin M,
      if (ν : ℕ) ≤ N then (N.choose (ν : ℕ) : ℚ) * ((π (i, ν) : ℤ) : ℚ)
        * ecoeff (E i j) (N - (ν : ℕ)) else 0 := by
  unfold psiS
  rw [ecoeff_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  unfold polS
  rw [coe_finsum, Finset.sum_mul, ecoeff_sum]
  exact Finset.sum_congr rfl (fun ν _ => ecoeff_term _ _ _ _)

/-! ### The integer matrix -/

/-- The matrix of the system: the row `(j, N)` is `Δ · N! · [z^N] ψ_j`. -/
def siegelMat {r u : ℕ} (zc : Fin r × Fin u → ℕ → ℤ) (M K : ℕ) :
    Matrix (Fin u × Fin K) (Fin r × Fin M) ℤ :=
  fun a b => if (b.2 : ℕ) ≤ (a.2 : ℕ)
    then (((a.2 : ℕ).choose (b.2 : ℕ) : ℕ) : ℤ) * zc (b.1, a.1) ((a.2 : ℕ) - (b.2 : ℕ)) else 0

theorem mulVec_siegelMat {r u M K : ℕ} (E : Fin r → Fin u → PowerSeries ℚ) (Δ : ℕ)
    (zc : Fin r × Fin u → ℕ → ℤ)
    (hzc : ∀ (x : Fin r × Fin u) (N' : ℕ), N' ≤ K →
      (Δ : ℚ) * ecoeff (E x.1 x.2) N' = ((zc x N' : ℤ) : ℚ))
    (π : Fin r × Fin M → ℤ) (j : Fin u) (N : Fin K) :
    (((siegelMat zc M K).mulVec π (j, N) : ℤ) : ℚ) = (Δ : ℚ) * ecoeff (psiS E π j) (N : ℕ) := by
  have h0 : (siegelMat zc M K).mulVec π (j, N)
      = ∑ b : Fin r × Fin M, siegelMat zc M K (j, N) b * π b := rfl
  rw [h0, Int.cast_sum, Fintype.sum_prod_type, ecoeff_psiS, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun ν _ => ?_)
  show (((if (ν : ℕ) ≤ (N : ℕ)
      then ((((N : ℕ).choose (ν : ℕ) : ℕ) : ℤ)) * zc (i, j) ((N : ℕ) - (ν : ℕ)) else 0)
      * π (i, ν) : ℤ) : ℚ)
    = (Δ : ℚ) * (if (ν : ℕ) ≤ (N : ℕ) then ((N : ℕ).choose (ν : ℕ) : ℚ) * ((π (i, ν) : ℤ) : ℚ)
        * ecoeff (E i j) ((N : ℕ) - (ν : ℕ)) else 0)
  by_cases h : (ν : ℕ) ≤ (N : ℕ)
  · rw [if_pos h, if_pos h]
    have hN : (N : ℕ) - (ν : ℕ) ≤ K := by
      have := N.isLt
      omega
    have hz : (Δ : ℚ) * ecoeff (E i j) ((N : ℕ) - (ν : ℕ))
        = ((zc (i, j) ((N : ℕ) - (ν : ℕ)) : ℤ) : ℚ) := hzc (i, j) _ hN
    rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, ← hz]
    ring
  · rw [if_neg h, if_neg h, zero_mul, Int.cast_zero, mul_zero]

theorem siegelMat_abs_le {r u M K : ℕ} (zc : Fin r × Fin u → ℕ → ℤ) (c : ℕ)
    (hz : ∀ (x : Fin r × Fin u) (N' : ℕ), N' ≤ K → |zc x N'| ≤ (c : ℤ))
    (a : Fin u × Fin K) (b : Fin r × Fin M) :
    |siegelMat zc M K a b| ≤ ((2 ^ K * c : ℕ) : ℤ) := by
  show |(if (b.2 : ℕ) ≤ (a.2 : ℕ)
      then (((a.2 : ℕ).choose (b.2 : ℕ) : ℕ) : ℤ) * zc (b.1, a.1) ((a.2 : ℕ) - (b.2 : ℕ))
      else 0)| ≤ ((2 ^ K * c : ℕ) : ℤ)
  by_cases h : (b.2 : ℕ) ≤ (a.2 : ℕ)
  · rw [if_pos h, abs_mul, Nat.abs_cast, Nat.cast_mul]
    have hlt := a.2.isLt
    have hch : (((a.2 : ℕ).choose (b.2 : ℕ) : ℕ) : ℤ) ≤ ((2 ^ K : ℕ) : ℤ) :=
      Nat.cast_le.mpr ((Nat.choose_le_two_pow _ _).trans
        (Nat.pow_le_pow_right (by norm_num) (le_of_lt hlt)))
    exact mul_le_mul hch (hz _ _ (by omega)) (abs_nonneg _) (Nat.cast_nonneg _)
  · rw [if_neg h, abs_zero]
    exact Nat.cast_nonneg _

/-! ### Arithmetic of the parameters -/

theorem siegel_exponent (r u M K Q : ℕ) (hu : 1 ≤ u) (hlt : u * K < r * M)
    (h : u * K * Q + u * M ≤ r * M * Q) :
    ((u * K : ℕ) : ℝ) / (((r * M : ℕ) : ℝ) - ((u * K : ℕ) : ℝ)) ≤ ((r * Q : ℕ) : ℝ) := by
  have hx : (0 : ℝ) < ((r * M : ℕ) : ℝ) - ((u * K : ℕ) : ℝ) := by
    have h1 : ((u * K : ℕ) : ℝ) < ((r * M : ℕ) : ℝ) := Nat.cast_lt.mpr hlt
    linarith
  rw [div_le_iff₀ hx]
  have hmain : (u : ℝ) * (K : ℝ) * (Q : ℝ) + (u : ℝ) * (M : ℝ) ≤ (r : ℝ) * (M : ℝ) * (Q : ℝ) := by
    exact_mod_cast h
  have hlt' : (u : ℝ) * (K : ℝ) ≤ (r : ℝ) * (M : ℝ) := by exact_mod_cast hlt.le
  have ha1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have hk0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
  have p1 : (r : ℝ) * ((u : ℝ) * (K : ℝ) * (Q : ℝ) + (u : ℝ) * (M : ℝ))
      ≤ (r : ℝ) * ((r : ℝ) * (M : ℝ) * (Q : ℝ)) := mul_le_mul_of_nonneg_left hmain hr0
  have p3 : 1 * (K : ℝ) ≤ (u : ℝ) * (K : ℝ) := mul_le_mul_of_nonneg_right ha1 hk0
  have p4 : (u : ℝ) * (K : ℝ) ≤ (u : ℝ) * ((r : ℝ) * (M : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  push_cast
  linarith

theorem siegel_base (r M K C : ℕ) (hC : 1 ≤ C) (hK : K + 1 ≤ r * M) :
    r * M * (2 ^ K * (C ^ (K + 1) * C ^ (K + 1))) ≤ (4 * C * C) ^ (r * M) := by
  have ha : r * M ≤ 2 ^ (r * M) := by
    have := succ_le_two_pow (r * M)
    omega
  have hb : 2 ^ K ≤ 2 ^ (r * M) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hc : C ^ (K + 1) ≤ C ^ (r * M) := Nat.pow_le_pow_right hC hK
  have e : (4 * C * C) ^ (r * M)
      = 2 ^ (r * M) * (2 ^ (r * M) * (C ^ (r * M) * C ^ (r * M))) := by
    have e4 : 4 * C * C = 2 * (2 * (C * C)) := by ring
    rw [e4, mul_pow, mul_pow, mul_pow]
  rw [e]
  exact Nat.mul_le_mul ha (Nat.mul_le_mul hb (Nat.mul_le_mul hc hc))

/-! ### Siegel's lemma for the matrix `E` -/

theorem siegel_eg {r u : ℕ} (E : Fin r → Fin u → PowerSeries ℚ) (hE : ∀ i j, EG (E i j))
    (hu : 1 ≤ u) :
    ∃ C0 : ℕ, 1 ≤ C0 ∧ ∀ (M K Q : ℕ), 1 ≤ M → 1 ≤ K → 1 ≤ Q →
      u * K * Q + u * M ≤ r * M * Q →
      ∃ π : Fin r × Fin M → ℤ, π ≠ 0 ∧ (∀ x, |((π x : ℤ) : ℝ)| ≤ (C0 : ℝ) ^ (M * Q)) ∧
        ∀ j, ∀ N : ℕ, N < K → PowerSeries.coeff N (psiS E π j) = 0 := by
  obtain ⟨C, hC1, hgrow0, hden0⟩ :=
    eg_uniform (fun x : Fin r × Fin u => E x.1 x.2) (fun x => hE x.1 x.2)
  have hgrow : ∀ (x : Fin r × Fin u) (N : ℕ), |ecoeff (E x.1 x.2) N| ≤ (C : ℚ) ^ (N + 1) :=
    hgrow0
  have hden : ∀ N : ℕ, ∃ Δ : ℕ, 0 < Δ ∧ Δ ≤ C ^ (N + 1) ∧
      ∀ (x : Fin r × Fin u), ∀ N' : ℕ, N' ≤ N →
        ∃ z : ℤ, (Δ : ℚ) * ecoeff (E x.1 x.2) N' = (z : ℚ) := hden0
  have hCpos : 0 < 4 * C * C := Nat.mul_pos (Nat.mul_pos (by norm_num) hC1) hC1
  refine ⟨(4 * C * C) ^ (r * r), Nat.one_le_pow _ _ hCpos, ?_⟩
  intro M K Q hM hK hQ hMKQ
  obtain ⟨Δ, hΔpos, hΔle, hΔz⟩ := hden K
  have hz' : ∀ (x : Fin r × Fin u) (N' : ℕ), ∃ z : ℤ,
      N' ≤ K → (Δ : ℚ) * ecoeff (E x.1 x.2) N' = (z : ℚ) := by
    intro x N'
    by_cases h : N' ≤ K
    · obtain ⟨z, hz⟩ := hΔz x N' h
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose zc hzc using hz'
  -- sizes
  have huM : 0 < u * M := Nat.mul_pos hu hM
  have h1 : u * K * Q < r * M * Q := by omega
  have hlt : u * K < r * M := by
    by_contra hcon
    have h2 : r * M * Q ≤ u * K * Q := Nat.mul_le_mul_right Q (not_lt.mp hcon)
    omega
  have hKlt : K + 1 ≤ r * M := by
    have h3 : 1 * K ≤ u * K := Nat.mul_le_mul_right K hu
    omega
  have hzb : ∀ (x : Fin r × Fin u) (N' : ℕ), N' ≤ K →
      |zc x N'| ≤ ((C ^ (K + 1) * C ^ (K + 1) : ℕ) : ℤ) := by
    intro x N' hN'
    have hq : |((zc x N' : ℤ) : ℚ)| ≤ (((C ^ (K + 1) * C ^ (K + 1) : ℕ)) : ℚ) := by
      rw [← hzc x N' hN', abs_mul,
        abs_of_nonneg (Nat.cast_nonneg Δ : (0 : ℚ) ≤ (Δ : ℚ)), Nat.cast_mul, Nat.cast_pow]
      have hΔq : (Δ : ℚ) ≤ (C : ℚ) ^ (K + 1) := by exact_mod_cast hΔle
      have hC1q : (1 : ℚ) ≤ (C : ℚ) := by exact_mod_cast hC1
      have hg : |ecoeff (E x.1 x.2) N'| ≤ (C : ℚ) ^ (K + 1) :=
        (hgrow x N').trans (pow_le_pow_right₀ hC1q (by omega))
      exact mul_le_mul hΔq hg (abs_nonneg _) (by positivity)
    have hq' : ((|zc x N'| : ℤ) : ℚ) ≤ ((((C ^ (K + 1) * C ^ (K + 1) : ℕ)) : ℤ) : ℚ) := by
      rw [Int.cast_abs, Int.cast_natCast]
      exact hq
    exact Int.cast_le.mp hq'
  have hAb : ∀ (a : Fin u × Fin K) (b : Fin r × Fin M),
      |((siegelMat zc M K a b : ℤ) : ℝ)|
        ≤ (((2 ^ K * (C ^ (K + 1) * C ^ (K + 1)) : ℕ)) : ℝ) := by
    intro a b
    have h := siegelMat_abs_le (M := M) zc (C ^ (K + 1) * C ^ (K + 1)) hzb a b
    have h' : ((|siegelMat zc M K a b| : ℤ) : ℝ)
        ≤ ((((2 ^ K * (C ^ (K + 1) * C ^ (K + 1)) : ℕ)) : ℤ) : ℝ) := Int.cast_le.mpr h
    rw [Int.cast_abs, Int.cast_natCast] at h'
    exact h'
  have hcN : 1 ≤ 2 ^ K * (C ^ (K + 1) * C ^ (K + 1)) :=
    Nat.mul_pos (Nat.one_le_pow _ _ (by norm_num)) (Nat.mul_pos (Nat.one_le_pow _ _ hC1)
      (Nat.one_le_pow _ _ hC1))
  have hcα : Fintype.card (Fin u × Fin K) = u * K := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hcβ : Fintype.card (Fin r × Fin M) = r * M := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  obtain ⟨t, ht, hAt, hbound⟩ := siegel_int (siegelMat zc M K)
    (by rw [hcα, hcβ]; exact hlt) (by rw [hcα]; exact Nat.mul_pos hu hK)
    (((2 ^ K * (C ^ (K + 1) * C ^ (K + 1)) : ℕ)) : ℝ) (by exact_mod_cast hcN) hAb
  refine ⟨t, ht, fun x => ?_, fun j N hN => ?_⟩
  · have hb := hbound x
    rw [hcα, hcβ] at hb
    have hbase : (((r * M : ℕ)) : ℝ) * (((2 ^ K * (C ^ (K + 1) * C ^ (K + 1)) : ℕ)) : ℝ)
        = (((r * M * (2 ^ K * (C ^ (K + 1) * C ^ (K + 1))) : ℕ)) : ℝ) :=
      (Nat.cast_mul _ _).symm
    rw [hbase] at hb
    have hX1 : (1 : ℝ) ≤ (((r * M * (2 ^ K * (C ^ (K + 1) * C ^ (K + 1))) : ℕ)) : ℝ) := by
      have h0 : 1 ≤ r * M * (2 ^ K * (C ^ (K + 1) * C ^ (K + 1))) :=
        Nat.mul_pos (by omega) hcN
      exact_mod_cast h0
    have hexp := siegel_exponent r u M K Q hu hlt hMKQ
    have h2 := Real.rpow_le_rpow_of_exponent_le hX1 hexp
    rw [Real.rpow_natCast] at h2
    have h3 : (r * M * (2 ^ K * (C ^ (K + 1) * C ^ (K + 1)))) ^ (r * Q)
        ≤ ((4 * C * C) ^ (r * r)) ^ (M * Q) := by
      have h4 := Nat.pow_le_pow_left (siegel_base r M K C hC1 hKlt) (r * Q)
      have e5 : ((4 * C * C) ^ (r * M)) ^ (r * Q) = ((4 * C * C) ^ (r * r)) ^ (M * Q) := by
        rw [← pow_mul, ← pow_mul]
        congr 1
        ring
      rw [e5] at h4
      exact h4
    have h3' : ((((r * M * (2 ^ K * (C ^ (K + 1) * C ^ (K + 1))) : ℕ)) : ℝ)) ^ (r * Q)
        ≤ ((((4 * C * C) ^ (r * r) : ℕ)) : ℝ) ^ (M * Q) := by exact_mod_cast h3
    exact (hb.trans h2).trans h3'
  · have h0 : (siegelMat zc M K).mulVec t (j, ⟨N, hN⟩) = 0 := congrFun hAt (j, ⟨N, hN⟩)
    have h5 := mulVec_siegelMat E Δ zc hzc t j ⟨N, hN⟩
    rw [h0, Int.cast_zero] at h5
    have hΔ0 : (Δ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hΔpos.ne'
    have h6 : ecoeff (psiS E t j) N = 0 := by
      rcases mul_eq_zero.mp h5.symm with h | h
      · exact absurd h hΔ0
      · exact h
    have hf0 : (N.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
    have h7 : (N.factorial : ℚ) * PowerSeries.coeff N (psiS E t j) = 0 := h6
    rcases mul_eq_zero.mp h7 with h | h
    · exact absurd h hf0
    · exact h

end EFun

end
