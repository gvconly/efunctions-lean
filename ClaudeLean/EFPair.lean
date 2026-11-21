-- Pairings: functions R : M → (ℂ → ℂ) on a module M over ℚ[z] with an operator δ, which are
-- additive, ℚ[z]-linear (p acts on functions by multiplication by p(z)), and satisfy
--   (R a)' = z^(-i0) R (δ a)   on the disc.
-- Examples: a ↦ a · Y for a solution Y of a system; G ↦ G(z ; ρ φ(z)) for polynomials in t.
-- The fibre lemma and the system induced on a subquotient are proved in this generality.
import Mathlib
import ClaudeLean.EFSys

noncomputable section

namespace EFun

structure IsPairing {M : Type*} [AddCommGroup M] [Module (Polynomial ℚ) M] (δ : M → M) (i0 : ℕ)
    (R : M → ℂ → ℂ) : Prop where
  add : ∀ (a b : M) (z : ℂ), R (a + b) z = R a z + R b z
  smul : ∀ (p : Polynomial ℚ) (a : M) (z : ℂ),
    R (p • a) z = Polynomial.eval₂ (algebraMap ℚ ℂ) z p * R a z
  deriv : ∀ (a : M), ∀ z ∈ Disc, HasDerivAt (R a) ((z ^ i0)⁻¹ * R (δ a) z) z

theorem IsPairing.zero {M : Type*} [AddCommGroup M] [Module (Polynomial ℚ) M] {δ : M → M}
    {i0 : ℕ} {R : M → ℂ → ℂ} (hR : IsPairing δ i0 R) (z : ℂ) : R 0 z = 0 := by
  have h := hR.smul 0 0 z
  rw [zero_smul, Polynomial.eval₂_zero, zero_mul] at h
  exact h

theorem IsPairing.sum {M : Type*} [AddCommGroup M] [Module (Polynomial ℚ) M] {δ : M → M}
    {i0 : ℕ} {R : M → ℂ → ℂ} (hR : IsPairing δ i0 R) :
    ∀ (s : ℕ) (v : Fin s → M) (z : ℂ), R (∑ a, v a) z = ∑ a, R (v a) z := by
  intro s
  induction s with
  | zero =>
    intro v z
    simp [hR.zero]
  | succ s ih =>
    intro v z
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, hR.add, ih]

theorem IsPairing.sum_smul {M : Type*} [AddCommGroup M] [Module (Polynomial ℚ) M] {δ : M → M}
    {i0 : ℕ} {R : M → ℂ → ℂ} (hR : IsPairing δ i0 R) {s : ℕ} (c : Fin s → Polynomial ℚ)
    (Q : Fin s → M) (z : ℂ) :
    R (∑ a, c a • Q a) z = ∑ a, Polynomial.eval₂ (algebraMap ℚ ℂ) z (c a) * R (Q a) z :=
  (hR.sum s (fun a => c a • Q a) z).trans
    (Finset.sum_congr rfl (fun a _ => hR.smul (c a) (Q a) z))

/-- **Fibre lemma** for pairings: on a finitely generated submodule stable under `δ`, a pairing which
vanishes at `z = 1` vanishes on the disc. -/
theorem IsPairing.eq_zero_of_fibre {M : Type*} [AddCommGroup M] [Module (Polynomial ℚ) M]
    {δ : M → M} {i0 : ℕ} {R : M → ℂ → ℂ} (hR : IsPairing δ i0 R)
    (N : Submodule (Polynomial ℚ) M) (hfg : N.FG) (hN : ∀ a ∈ N, δ a ∈ N)
    (h1 : ∀ a ∈ N, R a 1 = 0) : ∀ a ∈ N, ∀ z ∈ Disc, R a z = 0 := by
  obtain ⟨s, Q, hQ⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hfg
  have hQmem : ∀ a, Q a ∈ N := by
    intro a
    rw [← hQ]
    exact Submodule.subset_span (Set.mem_range_self a)
  have hcomb : ∀ P ∈ N, ∃ c : Fin s → Polynomial ℚ, ∑ a, c a • Q a = P := by
    intro P hP
    rw [← hQ] at hP
    exact (Submodule.mem_span_range_iff_exists_fun (Polynomial ℚ)).mp hP
  choose b hb using fun a => hcomb (δ (Q a)) (hN (Q a) (hQmem a))
  have hy : SolvesOn (cmat (Matrix.of b)) i0 (fun z a => R (Q a) z) := by
    intro z hz a
    have hder := hR.deriv (Q a) z hz
    have e : (z ^ i0)⁻¹ * R (δ (Q a)) z
        = (sysMatrix (cmat (Matrix.of b)) i0 z).mulVec (fun a' => R (Q a') z) a := by
      rw [← hb a, hR.sum_smul, mulVec_apply_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a' _ => ?_)
      rw [sysMatrix_cmat_apply, Matrix.of_apply, mul_assoc]
    exact hder.congr_deriv e
  have hy1 : (fun z a => R (Q a) z) 1 = 0 :=
    funext (fun a => h1 (Q a) (hQmem a))
  intro P hP z hz
  obtain ⟨c, hc⟩ := hcomb P hP
  have hz0 := solvesOn_eq_zero (cmat (Matrix.of b)) i0 (fun z a => R (Q a) z) hy hy1 hz
  rw [← hc, hR.sum_smul]
  refine Finset.sum_eq_zero (fun a _ => ?_)
  have h0 : R (Q a) z = 0 := congrFun hz0 a
  rw [h0, mul_zero]

/-- **The system on a subquotient.** If the pairing vanishes on `T` and
`δ C_i ≡ ∑_j B_{i j} C_j` modulo `T`, then `(R(C_i))_i` is a solution of `Y' = z^(-i0) B Y`. -/
theorem IsPairing.solvesOn_quotient {M : Type*} [AddCommGroup M] [Module (Polynomial ℚ) M]
    {δ : M → M} {i0 : ℕ} {R : M → ℂ → ℂ} (hR : IsPairing δ i0 R)
    (T : Submodule (Polynomial ℚ) M) (hT : ∀ a ∈ T, ∀ z ∈ Disc, R a z = 0)
    {r : ℕ} (C : Fin r → M) (B : Matrix (Fin r) (Fin r) (Polynomial ℚ))
    (hB : ∀ i, δ (C i) - ∑ j, B i j • C j ∈ T) :
    SolvesOn (cmat B) i0 (fun z i => R (C i) z) := by
  intro z hz i
  have hder := hR.deriv (C i) z hz
  have hsplit : δ (C i) = ∑ j, B i j • C j + (δ (C i) - ∑ j, B i j • C j) := by
    abel
  have e1 : R (δ (C i)) z = ∑ j, Polynomial.eval₂ (algebraMap ℚ ℂ) z (B i j) * R (C j) z := by
    have h2 : R (∑ j, B i j • C j + (δ (C i) - ∑ j, B i j • C j)) z
        = ∑ j, Polynomial.eval₂ (algebraMap ℚ ℂ) z (B i j) * R (C j) z := by
      rw [hR.add, hT _ (hB i) z hz, add_zero, hR.sum_smul]
    rw [← hsplit] at h2
    exact h2
  have e : (z ^ i0)⁻¹ * R (δ (C i)) z
      = (sysMatrix (cmat B) i0 z).mulVec (fun j => R (C j) z) i := by
    rw [e1, mulVec_apply_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [sysMatrix_cmat_apply, mul_assoc]
  exact hder.congr_deriv e

/-- The remainder of the system on the subquotient is the pairing of the combination. -/
theorem IsPairing.remainder_eq {M : Type*} [AddCommGroup M] [Module (Polynomial ℚ) M]
    {δ : M → M} {i0 : ℕ} {R : M → ℂ → ℂ} (hR : IsPairing δ i0 R) {r : ℕ} (C : Fin r → M)
    (p : Fin r → Polynomial ℚ) (z : ℂ) :
    remainder (cvec p) (fun z i => R (C i) z) z = R (∑ i, p i • C i) z :=
  (remainder_cvec p (fun z i => R (C i) z) z).trans (hR.sum_smul p C z).symm

/-- A solution of a system gives a pairing on vectors of polynomials. -/
theorem isPairing_remainder {q : ℕ} (A0 : Matrix (Fin q) (Fin q) (Polynomial ℚ)) (i0 : ℕ)
    (Y : ℂ → Fin q → ℂ) (hY : SolvesOn (cmat A0) i0 Y) :
    IsPairing (stepD A0 i0) i0 (fun P z => remainder (cvec P) Y z) where
  add := fun a b z => by
    show remainder (cvec (a + b)) Y z = remainder (cvec a) Y z + remainder (cvec b) Y z
    rw [remainder_cvec, remainder_cvec, remainder_cvec, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Pi.add_apply, Polynomial.eval₂_add, add_mul]
  smul := fun p a z => by
    show remainder (cvec (p • a)) Y z
      = Polynomial.eval₂ (algebraMap ℚ ℂ) z p * remainder (cvec a) Y z
    rw [remainder_cvec, remainder_cvec, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul, Polynomial.eval₂_mul, mul_assoc]
  deriv := fun a z hz => by
    have h := hasDerivAt_remainder (cmat A0) i0 (cvec a) Y hY hz
    rw [stepD_cvec] at h
    exact h

end EFun

end
