-- The class EG of power series g = ∑ a_N z^N / N! with rational coefficients such that
--   |a_N| ≤ C^(N+1)   and   a_0, …, a_N have a common denominator ≤ C^(N+1).
-- (An E-function in the strict sense is in EG; no differential equation is required here.)
-- EG is closed under sums, rational multiples and multiplication by polynomials.
import Mathlib
import ClaudeLean.EFDefs

set_option linter.deprecated false

noncomputable section

namespace EFun

/-- `|a_N| ≤ C^(N+1)`. -/
def EGrow (g : PowerSeries ℚ) : Prop :=
  ∃ C : ℕ, ∀ N : ℕ, |ecoeff g N| ≤ (C : ℚ) ^ (N + 1)

/-- `a_0, …, a_N` have a common denominator `≤ C^(N+1)`. -/
def EDen (g : PowerSeries ℚ) : Prop :=
  ∃ C : ℕ, ∀ N : ℕ, ∃ Δ : ℕ, 0 < Δ ∧ Δ ≤ C ^ (N + 1) ∧
    ∀ N' : ℕ, N' ≤ N → ∃ z : ℤ, (Δ : ℚ) * ecoeff g N' = (z : ℚ)

structure EG (g : PowerSeries ℚ) : Prop where
  grow : EGrow g
  den : EDen g

theorem IsEFunction.eg {g : PowerSeries ℚ} (h : IsEFunction g) : EG g :=
  ⟨h.growth, h.denominators⟩

/-! ### Elementary inequalities -/

theorem succ_le_two_pow (N : ℕ) : N + 1 ≤ 2 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ]
    omega

theorem le_pow_succ_rat {a : ℚ} (ha : 1 ≤ a) (N : ℕ) : a ≤ a ^ (N + 1) := by
  have h1 : (1 : ℚ) ≤ a ^ N := one_le_pow₀ ha
  have h2 : 1 * a ≤ a ^ N * a := mul_le_mul_of_nonneg_right h1 (by linarith)
  rw [one_mul] at h2
  rw [pow_succ]
  exact h2

/-! ### The coefficients `a_N` -/

theorem ecoeff_add (g1 g2 : PowerSeries ℚ) (N : ℕ) :
    ecoeff (g1 + g2) N = ecoeff g1 N + ecoeff g2 N := by
  unfold ecoeff
  rw [map_add, mul_add]

theorem ecoeff_zero_series (N : ℕ) : ecoeff (0 : PowerSeries ℚ) N = 0 := by
  unfold ecoeff
  rw [map_zero, mul_zero]

theorem ecoeff_smul (q : ℚ) (g : PowerSeries ℚ) (N : ℕ) :
    ecoeff (q • g) N = q * ecoeff g N := by
  unfold ecoeff
  rw [map_smul, smul_eq_mul]
  ring

theorem ecoeff_X_mul_zero (g : PowerSeries ℚ) : ecoeff (PowerSeries.X * g) 0 = 0 := by
  unfold ecoeff
  have h : PowerSeries.coeff 0 (PowerSeries.X * g) = 0 := by
    exact PowerSeries.coeff_zero_X_mul g
  rw [h, mul_zero]

theorem ecoeff_X_mul_succ (g : PowerSeries ℚ) (N : ℕ) :
    ecoeff (PowerSeries.X * g) (N + 1) = ((N : ℚ) + 1) * ecoeff g N := by
  unfold ecoeff
  have h : PowerSeries.coeff (N + 1) (PowerSeries.X * g) = PowerSeries.coeff N g := by
    exact PowerSeries.coeff_succ_X_mul N g
  rw [h, Nat.factorial_succ]
  push_cast
  ring

theorem ecoeff_one (N : ℕ) :
    ecoeff (1 : PowerSeries ℚ) N = if N = 0 then 1 else 0 := by
  unfold ecoeff
  rw [PowerSeries.coeff_one]
  by_cases h : N = 0
  · subst h
    simp
  · rw [if_neg h, mul_zero]

/-! ### Closure properties -/

theorem EG.zero : EG (0 : PowerSeries ℚ) := by
  refine ⟨⟨1, fun N => ?_⟩, ⟨1, fun N => ⟨1, Nat.one_pos, ?_, fun N' _ => ⟨0, ?_⟩⟩⟩⟩
  · rw [ecoeff_zero_series, abs_zero]
    positivity
  · simp
  · rw [ecoeff_zero_series]
    simp

theorem EG.one : EG (1 : PowerSeries ℚ) := by
  refine ⟨⟨1, fun N => ?_⟩, ⟨1, fun N => ⟨1, Nat.one_pos, ?_, fun N' _ => ?_⟩⟩⟩
  · rw [ecoeff_one]
    by_cases h : N = 0
    · rw [if_pos h]
      simp
    · rw [if_neg h]
      simp
  · simp
  · rw [ecoeff_one]
    by_cases h : N' = 0
    · exact ⟨1, by rw [if_pos h]; simp⟩
    · exact ⟨0, by rw [if_neg h]; simp⟩

theorem EG.add {g1 g2 : PowerSeries ℚ} (h1 : EG g1) (h2 : EG g2) : EG (g1 + g2) := by
  obtain ⟨C1, hC1⟩ := h1.grow
  obtain ⟨C2, hC2⟩ := h2.grow
  obtain ⟨D1, hD1⟩ := h1.den
  obtain ⟨D2, hD2⟩ := h2.den
  refine ⟨⟨2 * (C1 + C2), fun N => ?_⟩, ⟨D1 * D2, fun N => ?_⟩⟩
  · rw [ecoeff_add]
    have ha := hC1 N
    have hb := hC2 N
    have hc1 : (0 : ℚ) ≤ (C1 : ℚ) := Nat.cast_nonneg _
    have hc2 : (0 : ℚ) ≤ (C2 : ℚ) := Nat.cast_nonneg _
    have hp1 : (C1 : ℚ) ^ (N + 1) ≤ ((C1 : ℚ) + (C2 : ℚ)) ^ (N + 1) :=
      pow_le_pow_left₀ hc1 (by linarith) _
    have hp2 : (C2 : ℚ) ^ (N + 1) ≤ ((C1 : ℚ) + (C2 : ℚ)) ^ (N + 1) :=
      pow_le_pow_left₀ hc2 (by linarith) _
    have hs0 : (0 : ℚ) ≤ ((C1 : ℚ) + (C2 : ℚ)) ^ (N + 1) := by positivity
    have h2N : (1 : ℚ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
    have h3 : 1 * ((C1 : ℚ) + (C2 : ℚ)) ^ (N + 1) ≤ 2 ^ N * ((C1 : ℚ) + (C2 : ℚ)) ^ (N + 1) :=
      mul_le_mul_of_nonneg_right h2N hs0
    rw [one_mul] at h3
    have e0 : (((2 * (C1 + C2) : ℕ)) : ℚ) = 2 * ((C1 : ℚ) + (C2 : ℚ)) := by
      push_cast
      ring
    have e : (((2 * (C1 + C2) : ℕ)) : ℚ) ^ (N + 1)
        = 2 * (2 ^ N * ((C1 : ℚ) + (C2 : ℚ)) ^ (N + 1)) := by
      rw [e0, mul_pow, pow_succ]
      ring
    rw [e]
    have habs : |ecoeff g1 N + ecoeff g2 N| ≤ |ecoeff g1 N| + |ecoeff g2 N| := by
      exact abs_add_le _ _
    linarith
  · obtain ⟨Δ1, hΔ1, hΔ1le, hz1⟩ := hD1 N
    obtain ⟨Δ2, hΔ2, hΔ2le, hz2⟩ := hD2 N
    refine ⟨Δ1 * Δ2, Nat.mul_pos hΔ1 hΔ2, ?_, fun N' hN' => ?_⟩
    · rw [mul_pow]
      exact Nat.mul_le_mul hΔ1le hΔ2le
    · obtain ⟨z1, hz1'⟩ := hz1 N' hN'
      obtain ⟨z2, hz2'⟩ := hz2 N' hN'
      refine ⟨(Δ2 : ℤ) * z1 + (Δ1 : ℤ) * z2, ?_⟩
      rw [ecoeff_add]
      push_cast
      rw [← hz1', ← hz2']
      ring

theorem EG.smul (q : ℚ) {g : PowerSeries ℚ} (h : EG g) : EG (q • g) := by
  obtain ⟨C, hC⟩ := h.grow
  obtain ⟨D, hD⟩ := h.den
  refine ⟨⟨(⌈|q|⌉₊ + 1) * C, fun N => ?_⟩, ⟨q.den * D, fun N => ?_⟩⟩
  · rw [ecoeff_smul, abs_mul]
    have hq : |q| ≤ ((⌈|q|⌉₊ + 1 : ℕ) : ℚ) := by
      have h1 : |q| ≤ ((⌈|q|⌉₊ : ℕ) : ℚ) := Nat.le_ceil _
      push_cast
      linarith
    have ha1 : (1 : ℚ) ≤ ((⌈|q|⌉₊ + 1 : ℕ) : ℚ) := by
      push_cast
      have h0 : (0 : ℚ) ≤ ((⌈|q|⌉₊ : ℕ) : ℚ) := Nat.cast_nonneg _
      linarith
    have ha2 : ((⌈|q|⌉₊ + 1 : ℕ) : ℚ) ≤ ((⌈|q|⌉₊ + 1 : ℕ) : ℚ) ^ (N + 1) :=
      le_pow_succ_rat ha1 N
    have hc0 : (0 : ℚ) ≤ (C : ℚ) ^ (N + 1) := by positivity
    have e : ((((⌈|q|⌉₊ + 1) * C : ℕ)) : ℚ) ^ (N + 1)
        = ((⌈|q|⌉₊ + 1 : ℕ) : ℚ) ^ (N + 1) * (C : ℚ) ^ (N + 1) := by
      rw [Nat.cast_mul, mul_pow]
    rw [e]
    exact mul_le_mul (hq.trans ha2) (hC N) (abs_nonneg _) (by positivity)
  · obtain ⟨Δ, hΔ, hΔle, hz⟩ := hD N
    refine ⟨q.den * Δ, Nat.mul_pos q.den_pos hΔ, ?_, fun N' hN' => ?_⟩
    · rw [mul_pow]
      exact Nat.mul_le_mul (Nat.le_self_pow (Nat.succ_ne_zero N) _) hΔle
    · obtain ⟨z, hz'⟩ := hz N' hN'
      refine ⟨q.num * z, ?_⟩
      rw [ecoeff_smul]
      have hq : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
      push_cast
      rw [← hz', ← hq]
      ring

theorem EG.X_mul {g : PowerSeries ℚ} (h : EG g) : EG (PowerSeries.X * g) := by
  obtain ⟨C, hC⟩ := h.grow
  obtain ⟨D, hD⟩ := h.den
  refine ⟨⟨2 * (C + 1), fun N => ?_⟩, ⟨D, fun N => ?_⟩⟩
  · cases N with
    | zero =>
      rw [ecoeff_X_mul_zero, abs_zero]
      positivity
    | succ N =>
      rw [ecoeff_X_mul_succ, abs_mul]
      have hN : |(N : ℚ) + 1| ≤ 2 ^ N := by
        have h0 : (0 : ℚ) ≤ (N : ℚ) + 1 := by positivity
        rw [abs_of_nonneg h0]
        have h1 : ((N + 1 : ℕ) : ℚ) ≤ ((2 ^ N : ℕ) : ℚ) := Nat.cast_le.mpr (succ_le_two_pow N)
        push_cast at h1
        exact h1
      have hc0 : (0 : ℚ) ≤ (C : ℚ) := Nat.cast_nonneg _
      have hc1 : (1 : ℚ) ≤ (C : ℚ) + 1 := by linarith
      have hp1 : (C : ℚ) ^ (N + 1) ≤ ((C : ℚ) + 1) ^ (N + 1) :=
        pow_le_pow_left₀ hc0 (by linarith) _
      have hp2 : ((C : ℚ) + 1) ^ (N + 1) ≤ ((C : ℚ) + 1) ^ (N + 1 + 1) :=
        pow_le_pow_right₀ hc1 (Nat.le_succ _)
      have hp3 : (2 : ℚ) ^ N ≤ 2 ^ (N + 1 + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have e : (((2 * (C + 1) : ℕ)) : ℚ) ^ (N + 1 + 1)
          = 2 ^ (N + 1 + 1) * ((C : ℚ) + 1) ^ (N + 1 + 1) := by
        push_cast
        rw [mul_pow]
      rw [e]
      exact mul_le_mul (hN.trans hp3) ((hC N).trans (hp1.trans hp2)) (abs_nonneg _)
        (by positivity)
  · cases N with
    | zero =>
      obtain ⟨Δ, hΔ, hΔle, _⟩ := hD 0
      refine ⟨Δ, hΔ, hΔle, fun N' hN' => ⟨0, ?_⟩⟩
      have h0 : N' = 0 := by omega
      rw [h0, ecoeff_X_mul_zero]
      simp
    | succ N =>
      obtain ⟨Δ, hΔ, hΔle, hz⟩ := hD N
      refine ⟨Δ, hΔ, hΔle.trans (Nat.pow_le_pow_right (Nat.pos_of_ne_zero ?_) (Nat.le_succ _)),
        fun N' hN' => ?_⟩
      · intro hD0
        rw [hD0] at hΔle
        simp at hΔle
        omega
      · cases N' with
        | zero =>
          refine ⟨0, ?_⟩
          rw [ecoeff_X_mul_zero]
          simp
        | succ k =>
          obtain ⟨z, hz'⟩ := hz k (by omega)
          refine ⟨((k : ℤ) + 1) * z, ?_⟩
          rw [ecoeff_X_mul_succ]
          push_cast
          rw [← hz']
          ring

theorem EG.sum {ι : Type*} (s : Finset ι) (g : ι → PowerSeries ℚ) (h : ∀ i ∈ s, EG (g i)) :
    EG (∑ i ∈ s, g i) :=
  Finset.sum_induction g EG (fun _ _ ha hb => ha.add hb) EG.zero h

/-- The statement "multiplication by `p` preserves `EG`". -/
def EGmulP (p : Polynomial ℚ) : Prop :=
  ∀ g : PowerSeries ℚ, EG g → EG ((p : PowerSeries ℚ) * g)

theorem coe_C_mul (a : ℚ) (g : PowerSeries ℚ) :
    ((Polynomial.C a : Polynomial ℚ) : PowerSeries ℚ) * g = a • g := by
  rw [Polynomial.coe_C, ← PowerSeries.smul_eq_C_mul]

theorem egMulP_all (p : Polynomial ℚ) : EGmulP p := by
  refine Polynomial.induction_on (motive := EGmulP) p ?_ ?_ ?_
  · intro a
    show ∀ g : PowerSeries ℚ, EG g → EG (((Polynomial.C a : Polynomial ℚ) : PowerSeries ℚ) * g)
    intro g hg
    rw [coe_C_mul]
    exact hg.smul a
  · intro p q hp hq
    show ∀ g : PowerSeries ℚ, EG g → EG (((p + q : Polynomial ℚ) : PowerSeries ℚ) * g)
    intro g hg
    have e : ((p + q : Polynomial ℚ) : PowerSeries ℚ) * g
        = (p : PowerSeries ℚ) * g + (q : PowerSeries ℚ) * g := by
      rw [Polynomial.coe_add, add_mul]
    rw [e]
    exact (hp g hg).add (hq g hg)
  · intro n a ih
    show ∀ g : PowerSeries ℚ, EG g →
      EG (((Polynomial.C a * Polynomial.X ^ (n + 1) : Polynomial ℚ) : PowerSeries ℚ) * g)
    intro g hg
    have e : ((Polynomial.C a * Polynomial.X ^ (n + 1) : Polynomial ℚ) : PowerSeries ℚ) * g
        = ((Polynomial.C a * Polynomial.X ^ n : Polynomial ℚ) : PowerSeries ℚ)
          * (PowerSeries.X * g) := by
      have e1 : (Polynomial.C a * Polynomial.X ^ (n + 1) : Polynomial ℚ)
          = (Polynomial.C a * Polynomial.X ^ n) * Polynomial.X := by
        rw [pow_succ, mul_assoc]
      rw [e1, Polynomial.coe_mul, Polynomial.coe_X, mul_assoc]
    rw [e]
    exact ih (PowerSeries.X * g) hg.X_mul

theorem EG.poly_mul (p : Polynomial ℚ) {g : PowerSeries ℚ} (h : EG g) :
    EG ((p : PowerSeries ℚ) * g) :=
  egMulP_all p g h

theorem EG.poly (p : Polynomial ℚ) : EG (p : PowerSeries ℚ) := by
  have h := EG.poly_mul p EG.one
  rw [mul_one] at h
  exact h

end EFun

end
