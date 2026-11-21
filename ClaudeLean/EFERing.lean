-- E-functions (strict sense, rational coefficients) form a ring, and the value at 1 is a ring
-- homomorphism on it.
--   ecoeff_mul : a_N(g1 g2) = ∑_{i+j=N} binom(N, j) a_i(g1) a_j(g2);
--   EG.mul     : the class EG (growth and denominators) is closed under products;
--   efSubring  : the subring of the E-functions in ℚ[[z]]  (holonomy: file EFHol);
--   ev1        : g ↦ g(1), a ring homomorphism  efSubring → ℝ.
import Mathlib
import ClaudeLean.EFHol
import ClaudeLean.EFCoord

set_option linter.deprecated false

noncomputable section

namespace EFun

/-! ### The coefficients of a product -/

theorem mem_antidiag {N : ℕ} {p : ℕ × ℕ} (hp : p ∈ Finset.HasAntidiagonal.antidiagonal N) :
    p.1 + p.2 = N :=
  Finset.HasAntidiagonal.mem_antidiagonal.mp hp

theorem ecoeff_mul (g1 g2 : PowerSeries ℚ) (N : ℕ) :
    ecoeff (g1 * g2) N = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N,
      ((N.choose p.2 : ℕ) : ℚ) * (ecoeff g1 p.1 * ecoeff g2 p.2) := by
  unfold ecoeff
  rw [PowerSeries.coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  have h : p.1 + p.2 = N := mem_antidiag hp
  have hfac : ((N.choose p.2 : ℕ) : ℚ) * ((p.1.factorial : ℕ) : ℚ) * ((p.2.factorial : ℕ) : ℚ)
      = ((N.factorial : ℕ) : ℚ) := by
    rw [← h]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial p.1 p.2
  rw [← hfac]
  ring

theorem nat_bound (C N : ℕ) (hC : 1 ≤ C) :
    (N + 1) * 2 ^ N * C ^ (N + 2) ≤ (4 * C * C) ^ (N + 1) := by
  have h1 : N + 1 ≤ 2 ^ N := succ_le_two_pow N
  have h2 : C ^ (N + 2) ≤ C ^ (N + 1) * C ^ (N + 1) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right hC (by omega)
  have h3 : (4 * C * C) ^ (N + 1) = 4 ^ (N + 1) * (C ^ (N + 1) * C ^ (N + 1)) := by
    rw [mul_assoc, mul_pow, mul_pow]
  have h5 : 2 ^ N * 2 ^ N = 4 ^ N := by
    have h4 : (4 : ℕ) = 2 * 2 := by norm_num
    rw [h4, mul_pow]
  have h6 : (4 : ℕ) ^ N ≤ 4 ^ (N + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ N)
  have h7 : (N + 1) * 2 ^ N ≤ 4 ^ (N + 1) :=
    le_trans (Nat.mul_le_mul_right (2 ^ N) h1) (le_trans (le_of_eq h5) h6)
  rw [h3]
  exact Nat.mul_le_mul h7 h2

/-- **The class `EG` is closed under products.** -/
theorem EG.mul {g1 g2 : PowerSeries ℚ} (h1 : EG g1) (h2 : EG g2) : EG (g1 * g2) := by
  obtain ⟨C, hC1, hgrow, hden⟩ := eg_uniform (fun b : Bool => cond b g1 g2)
    (fun b => by
      cases b
      · exact h2
      · exact h1)
  have hg1 : ∀ N : ℕ, |ecoeff g1 N| ≤ (C : ℚ) ^ (N + 1) := hgrow true
  have hg2 : ∀ N : ℕ, |ecoeff g2 N| ≤ (C : ℚ) ^ (N + 1) := hgrow false
  have hCQ : (0 : ℚ) ≤ (C : ℚ) := Nat.cast_nonneg C
  refine ⟨⟨4 * C * C, fun N => ?_⟩, ⟨4 * C * C, fun N => ?_⟩⟩
  · -- growth
    rw [ecoeff_mul]
    have hterm : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal N,
        |((N.choose p.2 : ℕ) : ℚ) * (ecoeff g1 p.1 * ecoeff g2 p.2)|
          ≤ (2 : ℚ) ^ N * (C : ℚ) ^ (N + 2) := by
      intro p hp
      have h : p.1 + p.2 = N := mem_antidiag hp
      have hch : ((N.choose p.2 : ℕ) : ℚ) ≤ (2 : ℚ) ^ N := by
        exact_mod_cast Nat.choose_le_two_pow N p.2
      have habs : |((N.choose p.2 : ℕ) : ℚ)| = ((N.choose p.2 : ℕ) : ℚ) :=
        abs_of_nonneg (Nat.cast_nonneg _)
      have hprod : |ecoeff g1 p.1| * |ecoeff g2 p.2|
          ≤ (C : ℚ) ^ (p.1 + 1) * (C : ℚ) ^ (p.2 + 1) :=
        mul_le_mul (hg1 p.1) (hg2 p.2) (abs_nonneg _) (pow_nonneg hCQ _)
      have e : p.1 + 1 + (p.2 + 1) = N + 2 := by omega
      rw [← pow_add, e] at hprod
      rw [abs_mul, abs_mul, habs]
      exact mul_le_mul hch hprod (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (pow_nonneg (by norm_num) N)
    have hs1 : |∑ p ∈ Finset.HasAntidiagonal.antidiagonal N,
          ((N.choose p.2 : ℕ) : ℚ) * (ecoeff g1 p.1 * ecoeff g2 p.2)|
        ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N,
          |((N.choose p.2 : ℕ) : ℚ) * (ecoeff g1 p.1 * ecoeff g2 p.2)| :=
      Finset.abs_sum_le_sum_abs _ _
    have hs2 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N,
          |((N.choose p.2 : ℕ) : ℚ) * (ecoeff g1 p.1 * ecoeff g2 p.2)|
        ≤ ∑ _p ∈ Finset.HasAntidiagonal.antidiagonal N, (2 : ℚ) ^ N * (C : ℚ) ^ (N + 2) :=
      Finset.sum_le_sum hterm
    have hs3 : ∑ _p ∈ Finset.HasAntidiagonal.antidiagonal N, (2 : ℚ) ^ N * (C : ℚ) ^ (N + 2)
        = ((N : ℚ) + 1) * (2 : ℚ) ^ N * (C : ℚ) ^ (N + 2) := by
      rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
      push_cast
      ring
    have hs4 : ((N : ℚ) + 1) * (2 : ℚ) ^ N * (C : ℚ) ^ (N + 2)
        ≤ ((4 * C * C : ℕ) : ℚ) ^ (N + 1) := by
      exact_mod_cast nat_bound C N hC1
    exact hs1.trans (hs2.trans ((le_of_eq hs3).trans hs4))
  · -- denominators
    obtain ⟨Δ, hΔ0, hΔle, hΔ⟩ := hden N
    refine ⟨Δ * Δ, Nat.mul_pos hΔ0 hΔ0, ?_, fun N' hN' => ?_⟩
    · have ha : Δ * Δ ≤ C ^ (N + 1) * C ^ (N + 1) := Nat.mul_le_mul hΔle hΔle
      have hb : C ^ (N + 1) * C ^ (N + 1) = (C * C) ^ (N + 1) := (mul_pow C C (N + 1)).symm
      have hc : C * C ≤ 4 * C * C := by
        rw [mul_assoc]
        exact Nat.le_mul_of_pos_left _ (by norm_num)
      exact ha.trans ((le_of_eq hb).trans (Nat.pow_le_pow_left hc _))
    · have hmem : ((Δ * Δ : ℕ) : ℚ) * ecoeff (g1 * g2) N' ∈ (Int.castRingHom ℚ).range := by
        rw [ecoeff_mul, Finset.mul_sum]
        refine sum_mem (fun p hp => ?_)
        have h : p.1 + p.2 = N' := mem_antidiag hp
        obtain ⟨z1, hz1⟩ := hΔ true p.1 (by omega)
        obtain ⟨z2, hz2⟩ := hΔ false p.2 (by omega)
        have hz1' : (Δ : ℚ) * ecoeff g1 p.1 = (z1 : ℚ) := hz1
        have hz2' : (Δ : ℚ) * ecoeff g2 p.2 = (z2 : ℚ) := hz2
        have e : ((Δ * Δ : ℕ) : ℚ) * (((N'.choose p.2 : ℕ) : ℚ) * (ecoeff g1 p.1 * ecoeff g2 p.2))
            = (((N'.choose p.2 : ℕ) : ℤ) : ℚ) * ((z1 : ℚ) * (z2 : ℚ)) := by
          rw [← hz1', ← hz2']
          push_cast
          ring
        rw [e]
        exact mul_mem (RingHom.mem_range.mpr ⟨_, eq_intCast (Int.castRingHom ℚ) _⟩)
          (mul_mem (RingHom.mem_range.mpr ⟨z1, eq_intCast (Int.castRingHom ℚ) z1⟩)
            (RingHom.mem_range.mpr ⟨z2, eq_intCast (Int.castRingHom ℚ) z2⟩))
      obtain ⟨z, hz⟩ := RingHom.mem_range.mp hmem
      exact ⟨z, hz.symm.trans (eq_intCast (Int.castRingHom ℚ) z)⟩

/-! ### The ring of E-functions -/

theorem isEFunction_of {g : PowerSeries ℚ} (h : Holonomic g) (e : EG g) : IsEFunction g :=
  ⟨h, e.grow, e.den⟩

theorem IsEFunction.mul {g1 g2 : PowerSeries ℚ} (h1 : IsEFunction g1) (h2 : IsEFunction g2) :
    IsEFunction (g1 * g2) :=
  isEFunction_of (h1.holonomic.mul h2.holonomic) (h1.eg.mul h2.eg)

theorem IsEFunction.add {g1 g2 : PowerSeries ℚ} (h1 : IsEFunction g1) (h2 : IsEFunction g2) :
    IsEFunction (g1 + g2) :=
  isEFunction_of (h1.holonomic.add h2.holonomic) (h1.eg.add h2.eg)

theorem isEFunction_poly (p : Polynomial ℚ) : IsEFunction (p : PowerSeries ℚ) :=
  isEFunction_of (holonomic_poly p) (EG.poly p)

theorem IsEFunction.neg {g : PowerSeries ℚ} (h : IsEFunction g) : IsEFunction (-g) := by
  have e : -g = ((Polynomial.C (-1 : ℚ) : Polynomial ℚ) : PowerSeries ℚ) * g := by
    rw [coe_C_mul, neg_one_smul]
  rw [e]
  exact (isEFunction_poly _).mul h

theorem isEFunction_one : IsEFunction (1 : PowerSeries ℚ) := by
  have h := isEFunction_poly (1 : Polynomial ℚ)
  rw [Polynomial.coe_one] at h
  exact h

theorem isEFunction_zero : IsEFunction (0 : PowerSeries ℚ) := by
  have h := isEFunction_poly (0 : Polynomial ℚ)
  rw [Polynomial.coe_zero] at h
  exact h

/-- The subring of the E-functions. -/
def efSubring : Subring (PowerSeries ℚ) where
  carrier := {g | IsEFunction g}
  mul_mem' := fun h1 h2 => IsEFunction.mul h1 h2
  one_mem' := isEFunction_one
  add_mem' := fun h1 h2 => IsEFunction.add h1 h2
  zero_mem' := isEFunction_zero
  neg_mem' := fun h => IsEFunction.neg h

theorem mem_efSubring {g : PowerSeries ℚ} : g ∈ efSubring ↔ IsEFunction g := Iff.rfl

/-! ### The value at 1 -/

theorem val1_mul {g1 g2 : PowerSeries ℚ} (h1 : AbsConv g1) (h2 : AbsConv g2) :
    val1 (g1 * g2) = val1 g1 * val1 g2 := by
  have h := efun_mul h1 h2 1
  rw [efun_one, efun_one, efun_one, ← Complex.ofReal_mul] at h
  exact Complex.ofReal_injective h

theorem val1_add {g1 g2 : PowerSeries ℚ} (h1 : AbsConv g1) (h2 : AbsConv g2) :
    val1 (g1 + g2) = val1 g1 + val1 g2 := by
  have h := efun_add h1 h2 1
  rw [efun_one, efun_one, efun_one, ← Complex.ofReal_add] at h
  exact Complex.ofReal_injective h

theorem val1_one : val1 (1 : PowerSeries ℚ) = 1 := by
  have h := efun_poly (1 : Polynomial ℚ) 1
  rw [Polynomial.coe_one, efun_one, Polynomial.eval₂_one] at h
  exact_mod_cast h

theorem val1_zero : val1 (0 : PowerSeries ℚ) = 0 := by
  have h := efun_poly (0 : Polynomial ℚ) 1
  rw [Polynomial.coe_zero, efun_one, Polynomial.eval₂_zero] at h
  exact_mod_cast h

/-- **The value at `1`**, as a ring homomorphism on the ring of E-functions. -/
def ev1 : efSubring →+* ℝ where
  toFun := fun g => val1 g.1
  map_one' := val1_one
  map_mul' := fun a b =>
    val1_mul (absConv_of_isEFunction _ a.2) (absConv_of_isEFunction _ b.2)
  map_zero' := val1_zero
  map_add' := fun a b =>
    val1_add (absConv_of_isEFunction _ a.2) (absConv_of_isEFunction _ b.2)

theorem ev1_apply (g : efSubring) : ev1 g = val1 g.1 := rfl

end EFun

end
