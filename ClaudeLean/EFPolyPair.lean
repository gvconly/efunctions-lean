-- Polynomials in t with coefficients in ℚ[z], read with complex coefficients, and the pairing
--   G ↦ (z ↦ G(z ; ρ φ(z)))
-- for the operator z^i0 𝒟 (formula (3.4) of the note in the form of a pairing).
import Mathlib
import ClaudeLean.EFPoly
import ClaudeLean.EFPair

noncomputable section

namespace EFun

/-- A polynomial in `t` over `ℚ[z]`, read over `ℂ[z]`. -/
def cpoly {σ : Type*} : MvPolynomial σ (Polynomial ℚ) →+* MvPolynomial σ (Polynomial ℂ) :=
  MvPolynomial.map (Polynomial.mapRingHom (algebraMap ℚ ℂ))

theorem cpoly_C {σ : Type*} (p : Polynomial ℚ) :
    cpoly (MvPolynomial.C p : MvPolynomial σ (Polynomial ℚ))
      = MvPolynomial.C (p.map (algebraMap ℚ ℂ)) := by
  unfold cpoly
  rw [MvPolynomial.map_C, Polynomial.coe_mapRingHom]

theorem cpoly_X {σ : Type*} (x : σ) :
    cpoly (MvPolynomial.X x : MvPolynomial σ (Polynomial ℚ)) = MvPolynomial.X x := by
  unfold cpoly
  rw [MvPolynomial.map_X]

theorem coeff_cpoly {σ : Type*} (G : MvPolynomial σ (Polynomial ℚ)) (d : σ →₀ ℕ) :
    (cpoly G).coeff d = (G.coeff d).map (algebraMap ℚ ℂ) := by
  unfold cpoly
  rw [MvPolynomial.coeff_map, Polynomial.coe_mapRingHom]

theorem cder_cpoly {σ : Type*} (G : MvPolynomial σ (Polynomial ℚ)) :
    cder (cpoly G) = cpoly (cder G) := by
  refine MvPolynomial.ext _ _ (fun d => ?_)
  rw [coeff_cder, coeff_cpoly, coeff_cpoly, coeff_cder, Polynomial.derivative_map]

/-- The statement `∂/∂t_x` commutes with the change of coefficients, for one polynomial. -/
def PdC {σ : Type*} (x : σ) (G : MvPolynomial σ (Polynomial ℚ)) : Prop :=
  MvPolynomial.pderiv x (cpoly G) = cpoly (MvPolynomial.pderiv x G)

theorem pdC_C {σ : Type*} (x : σ) (p : Polynomial ℚ) : PdC x (MvPolynomial.C p) := by
  unfold PdC
  rw [cpoly_C, MvPolynomial.pderiv_C, MvPolynomial.pderiv_C, map_zero]

theorem pdC_add {σ : Type*} {x : σ} {p q : MvPolynomial σ (Polynomial ℚ)} (hp : PdC x p)
    (hq : PdC x q) : PdC x (p + q) := by
  unfold PdC at hp hq ⊢
  rw [map_add, map_add, hp, hq, map_add, map_add]

theorem pdC_mul_X {σ : Type*} {x : σ} {p : MvPolynomial σ (Polynomial ℚ)} (y : σ)
    (hp : PdC x p) : PdC x (p * MvPolynomial.X y) := by
  unfold PdC at hp ⊢
  have hL : MvPolynomial.pderiv x (cpoly (p * MvPolynomial.X y))
      = cpoly p * MvPolynomial.pderiv x (MvPolynomial.X y : MvPolynomial σ (Polynomial ℂ))
        + MvPolynomial.X y * cpoly (MvPolynomial.pderiv x p) := by
    rw [map_mul, cpoly_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp]
  have hX : cpoly (MvPolynomial.pderiv x (MvPolynomial.X y : MvPolynomial σ (Polynomial ℚ)))
      = MvPolynomial.pderiv x (MvPolynomial.X y : MvPolynomial σ (Polynomial ℂ)) := by
    by_cases hxy : x = y
    · rw [hxy, MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_self, map_one]
    · rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hxy), MvPolynomial.pderiv_X_of_ne (Ne.symm hxy),
        map_zero]
  have hR : cpoly (MvPolynomial.pderiv x (p * MvPolynomial.X y))
      = cpoly p * cpoly (MvPolynomial.pderiv x (MvPolynomial.X y : MvPolynomial σ (Polynomial ℚ)))
        + MvPolynomial.X y * cpoly (MvPolynomial.pderiv x p) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, cpoly_X]
  rw [hL, hR, hX]

theorem pderiv_cpoly {σ : Type*} (x : σ) (G : MvPolynomial σ (Polynomial ℚ)) :
    MvPolynomial.pderiv x (cpoly G) = cpoly (MvPolynomial.pderiv x G) :=
  MvPolynomial.induction_on (motive := PdC x) G (fun p => pdC_C x p)
    (fun _ _ hp hq => pdC_add hp hq) (fun _ y hp => pdC_mul_X y hp)

theorem bigD_cpoly {n k : ℕ} (S0 : Matrix (Fin k) (Fin k) (Polynomial ℚ)) (i0 : ℕ)
    (G : MvPolynomial (Fin n × Fin k) (Polynomial ℚ)) :
    cpoly (bigD S0 i0 G) = bigD (cmat S0) i0 (cpoly G) := by
  unfold bigD
  rw [map_sub, map_mul, cpoly_C, ← cder_cpoly, Polynomial.map_pow, Polynomial.map_X, map_sum]
  refine congrArg (fun t => MvPolynomial.C (Polynomial.X ^ i0) * cder (cpoly G) - t)
    (Finset.sum_congr rfl (fun i _ => ?_))
  rw [map_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_mul, map_mul, cpoly_C, cpoly_X, pderiv_cpoly]
  rfl

/-- The pairing `G ↦ (z ↦ G(z ; ρ φ(z)))`. -/
def polyPair {n k : ℕ} (ρ : Fin n → Fin k → ℂ) (φ : ℂ → Matrix (Fin k) (Fin k) ℂ)
    (G : MvPolynomial (Fin n × Fin k) (Polynomial ℚ)) (z : ℂ) : ℂ :=
  evalAt z (curve2 ρ φ z) (cpoly G)

/-- **Formula (3.4) as a pairing.** -/
theorem isPairing_polyPair {n k : ℕ} (ρ : Fin n → Fin k → ℂ)
    (S0 : Matrix (Fin k) (Fin k) (Polynomial ℚ)) (i0 : ℕ) (φ : ℂ → Matrix (Fin k) (Fin k) ℂ)
    (hφ : ∀ z ∈ Disc, ∀ a b, HasDerivAt (fun w => φ w a b)
      (-(φ z * sysMatrix (cmat S0) i0 z) a b) z) :
    IsPairing (bigD (n := n) S0 i0) i0 (polyPair ρ φ) where
  add := fun a b z => by
    unfold polyPair
    rw [map_add, map_add]
  smul := fun p a z => by
    unfold polyPair
    rw [MvPolynomial.smul_eq_C_mul, map_mul, cpoly_C, map_mul, evalAt_C, Polynomial.eval_map]
  deriv := fun a z hz => by
    have h := hasDerivAt_evalAt_bigD ρ (cmat S0) i0 φ hφ (cpoly a) hz
    rw [← bigD_cpoly] at h
    exact h

/-- The value of the pairing at `z = 1` (where `φ(1) = 1`) is the value of `G(1 ; ·)` at `ρ`. -/
theorem polyPair_one {n k : ℕ} (ρ : Fin n → Fin k → ℂ) (φ : ℂ → Matrix (Fin k) (Fin k) ℂ)
    (h1 : φ 1 = 1) (G : MvPolynomial (Fin n × Fin k) (Polynomial ℚ)) :
    polyPair ρ φ G 1 = evalAt 1 (fun x => ρ x.1 x.2) (cpoly G) := by
  have hc : curve2 ρ φ 1 = fun x => ρ x.1 x.2 := by
    funext x
    unfold curve2
    rw [h1]
    simp [Matrix.one_apply]
  unfold polyPair
  rw [hc]

end EFun

end
