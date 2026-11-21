-- (1) The operator z^i0 𝒟 preserves the degree in t (for degrees ≥ 1).
-- (2) Tuples P = (P_0 ; P_1, …, P_n) of polynomials in t over ℚ[z], the operator Δ₀ on them
--     (componentwise), the pairings P ↦ P_κ(z ; ρ φ(z)), and finite combinations of pairings.
import Mathlib
import ClaudeLean.EFPolyPair

noncomputable section

namespace EFun

/-! ### Homogeneity -/

theorem cder_isHomogeneous {R : Type*} [CommRing R] {σ : Type*}
    {G : MvPolynomial σ (Polynomial R)} {j : ℕ} (hG : G.IsHomogeneous j) :
    (cder G).IsHomogeneous j := by
  intro d hd
  have h : G.coeff d ≠ 0 := by
    intro h0
    apply hd
    rw [coeff_cder, h0, Polynomial.derivative_zero]
  exact hG h

/-- `z^i0 𝒟` preserves the homogeneous polynomials of degree `j ≥ 1` in `t`. -/
theorem bigD_isHomogeneous {R : Type*} [CommRing R] {n k : ℕ}
    (S0 : Matrix (Fin k) (Fin k) (Polynomial R)) (i0 : ℕ)
    {G : MvPolynomial (Fin n × Fin k) (Polynomial R)} {j : ℕ} (hj : 1 ≤ j)
    (hG : G.IsHomogeneous j) : (bigD S0 i0 G).IsHomogeneous j := by
  have h1 : (MvPolynomial.C (Polynomial.X ^ i0) * cder G).IsHomogeneous j :=
    (cder_isHomogeneous hG).C_mul _
  have h2 : (∑ i : Fin n, ∑ l : Fin k, ∑ jj : Fin k,
      MvPolynomial.C (S0 l jj) * MvPolynomial.X (i, l) * MvPolynomial.pderiv (i, jj) G).IsHomogeneous
        j := by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ (fun i _ => ?_)
    refine MvPolynomial.IsHomogeneous.sum _ _ _ (fun l _ => ?_)
    refine MvPolynomial.IsHomogeneous.sum _ _ _ (fun jj _ => ?_)
    have h := (MvPolynomial.isHomogeneous_C_mul_X (S0 l jj) (i, l)).mul
      (hG.pderiv (i := (i, jj)))
    rw [Nat.add_sub_of_le hj] at h
    exact h
  unfold bigD
  exact h1.sub h2

/-! ### Tuples -/

/-- Tuples `(P_0 ; P_1, …, P_n)` of polynomials in the `t^(i)_l` with coefficients in `ℚ[z]`. -/
abbrev Tup (n k : ℕ) := Fin (n + 1) → MvPolynomial (Fin n × Fin k) (Polynomial ℚ)

/-- `Δ₀ = z^i0 Δ`: the operator `z^i0 𝒟` on each component. -/
def bigDvec {n k : ℕ} (S0 : Matrix (Fin k) (Fin k) (Polynomial ℚ)) (i0 : ℕ) (P : Tup n k) :
    Tup n k :=
  fun κ => bigD S0 i0 (P κ)

/-- The pairing `P ↦ P_κ(z ; ρ φ(z))`. -/
theorem isPairing_comp {n k : ℕ} (κ : Fin (n + 1)) (ρ : Fin n → Fin k → ℂ)
    (S0 : Matrix (Fin k) (Fin k) (Polynomial ℚ)) (i0 : ℕ) (φ : ℂ → Matrix (Fin k) (Fin k) ℂ)
    (hφ : ∀ z ∈ Disc, ∀ a b, HasDerivAt (fun w => φ w a b)
      (-(φ z * sysMatrix (cmat S0) i0 z) a b) z) :
    IsPairing (bigDvec (n := n) S0 i0) i0 (fun (P : Tup n k) z => polyPair ρ φ (P κ) z) where
  add := fun a b z => (isPairing_polyPair ρ S0 i0 φ hφ).add (a κ) (b κ) z
  smul := fun p a z => (isPairing_polyPair ρ S0 i0 φ hφ).smul p (a κ) z
  deriv := fun a z hz => (isPairing_polyPair ρ S0 i0 φ hφ).deriv (a κ) z hz

/-- A finite combination, with constant coefficients, of pairings is a pairing. -/
theorem IsPairing.finsum {M : Type*} [AddCommGroup M] [Module (Polynomial ℚ) M] {δ : M → M}
    {i0 : ℕ} {s : ℕ} (c : Fin s → ℂ) (R : Fin s → M → ℂ → ℂ)
    (hR : ∀ t, IsPairing δ i0 (R t)) :
    IsPairing δ i0 (fun a z => ∑ t, c t * R t a z) where
  add := fun a b z => by
    show ∑ t, c t * R t (a + b) z = ∑ t, c t * R t a z + ∑ t, c t * R t b z
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun t _ => by rw [(hR t).add, mul_add])
  smul := fun p a z => by
    show ∑ t, c t * R t (p • a) z
      = Polynomial.eval₂ (algebraMap ℚ ℂ) z p * ∑ t, c t * R t a z
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun t _ => by rw [(hR t).smul]; ring)
  deriv := fun a z hz => by
    have hd : ∀ t ∈ (Finset.univ : Finset (Fin s)), HasDerivAt (fun w => c t * R t a w)
        (c t * ((z ^ i0)⁻¹ * R t (δ a) z)) z :=
      fun t _ => ((hR t).deriv a z hz).const_mul (c t)
    have hs : HasDerivAt (fun w => ∑ t, c t * R t a w)
        (∑ t, c t * ((z ^ i0)⁻¹ * R t (δ a) z)) z :=
      HasDerivAt.fun_sum hd
    have e : ∑ t, c t * ((z ^ i0)⁻¹ * R t (δ a) z) = (z ^ i0)⁻¹ * ∑ t, c t * R t (δ a) z := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun t _ => by ring)
    exact hs.congr_deriv e

end EFun

end
