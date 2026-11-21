-- The variables z, t^(i)_l, the vector field of the operator z^i0 · 𝒟 of the note, the curve
-- w ↦ (w ; ρ φ(w)), and formula (3.4):  (d/dw) G(w ; ρ φ(w)) = w^(-i0) (𝒟₀ G)(w ; ρ φ(w)).
import Mathlib
import ClaudeLean.EFChain
import ClaudeLean.EFDisc

noncomputable section

namespace EFun

/-- The variables: `none` is `z`, and `some (i, l)` is `t^(i)_l` (`i < n`, `l < k`). -/
abbrev Var (n k : ℕ) := Option (Fin n × Fin k)

/-- A polynomial in `z`, as a polynomial in all the variables. -/
def zpoly {R : Type*} [CommRing R] {n k : ℕ} (p : Polynomial R) : MvPolynomial (Var n k) R :=
  Polynomial.aeval (MvPolynomial.X (none : Var n k)) p

theorem eval_zpoly {R : Type*} [CommRing R] {n k : ℕ} (γ : Var n k → R) (p : Polynomial R) :
    MvPolynomial.eval γ (zpoly p) = p.eval (γ none) := by
  unfold zpoly
  rw [Polynomial.aeval_eq_sum_range, map_sum, Polynomial.eval_eq_sum_range]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [MvPolynomial.smul_eval, map_pow, MvPolynomial.eval_X]

/-- The vector field of `z^i0 · 𝒟`:  `z ↦ z^i0`,  `t^(i)_j ↦ -∑_l S0_{l j}(z) t^(i)_l`. -/
def sysField {R : Type*} [CommRing R] {n k : ℕ} (S0 : Matrix (Fin k) (Fin k) (Polynomial R))
    (i0 : ℕ) : Var n k → MvPolynomial (Var n k) R
  | none => MvPolynomial.X none ^ i0
  | some (i, j) => -∑ l, zpoly (S0 l j) * MvPolynomial.X (some (i, l))

/-- The operator `z^i0 · 𝒟` of the note. -/
def sysD {R : Type*} [CommRing R] {n k : ℕ} (S0 : Matrix (Fin k) (Fin k) (Polynomial R))
    (i0 : ℕ) (G : MvPolynomial (Var n k) R) : MvPolynomial (Var n k) R :=
  flowD (sysField S0 i0) G

/-- The curve `w ↦ (w ; ρ φ(w))`. -/
def curve {n k : ℕ} (ρ : Fin n → Fin k → ℂ) (φ : ℂ → Matrix (Fin k) (Fin k) ℂ) (w : ℂ) :
    Var n k → ℂ
  | none => w
  | some (i, j) => ∑ l, ρ i l * φ w l j

theorem sysMatrix_entry {q : ℕ} (A0 : Matrix (Fin q) (Fin q) (Polynomial ℂ)) (i0 : ℕ) (w : ℂ)
    (i j : Fin q) : sysMatrix A0 i0 w i j = (w ^ i0)⁻¹ * (A0 i j).eval w := by
  unfold sysMatrix
  rw [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]

/-- The curve satisfies the differential equations of the vector field. -/
theorem hasDerivAt_curve {n k : ℕ} (ρ : Fin n → Fin k → ℂ)
    (S0 : Matrix (Fin k) (Fin k) (Polynomial ℂ)) (i0 : ℕ) (φ : ℂ → Matrix (Fin k) (Fin k) ℂ)
    (hφ : ∀ z ∈ Disc, ∀ a b, HasDerivAt (fun w => φ w a b)
      (-(φ z * sysMatrix S0 i0 z) a b) z)
    {w : ℂ} (hw : w ∈ Disc) (x : Var n k) :
    HasDerivAt (fun u => curve ρ φ u x)
      ((w ^ i0)⁻¹ * MvPolynomial.eval (curve ρ φ w) (sysField S0 i0 x)) w := by
  cases x with
  | none =>
    have e0 : MvPolynomial.eval (curve ρ φ w) (sysField S0 i0 (none : Var n k)) = w ^ i0 := by
      show MvPolynomial.eval (curve ρ φ w) (MvPolynomial.X none ^ i0) = w ^ i0
      rw [map_pow, MvPolynomial.eval_X]
      rfl
    have e : (1 : ℂ) = (w ^ i0)⁻¹
        * MvPolynomial.eval (curve ρ φ w) (sysField S0 i0 (none : Var n k)) := by
      rw [e0, inv_mul_cancel₀ (pow_ne_zero i0 (ne_zero_of_mem_Disc hw))]
    have h : HasDerivAt (fun u : ℂ => u) 1 w := hasDerivAt_id' w
    exact h.congr_deriv e
  | some ij =>
    obtain ⟨i, j⟩ := ij
    have hd : ∀ l ∈ (Finset.univ : Finset (Fin k)), HasDerivAt (fun u => ρ i l * φ u l j)
        (ρ i l * (-(φ w * sysMatrix S0 i0 w) l j)) w :=
      fun l _ => (hφ w hw l j).const_mul (ρ i l)
    have hs : HasDerivAt (fun u => ∑ l, ρ i l * φ u l j)
        (∑ l, ρ i l * (-(φ w * sysMatrix S0 i0 w) l j)) w :=
      HasDerivAt.fun_sum hd
    have e1 : MvPolynomial.eval (curve ρ φ w) (sysField S0 i0 (some (i, j)))
        = -∑ b, (S0 b j).eval w * ∑ l, ρ i l * φ w l b := by
      show MvPolynomial.eval (curve ρ φ w)
        (-∑ b, zpoly (S0 b j) * MvPolynomial.X (some (i, b))) = _
      rw [map_neg, map_sum]
      refine congrArg Neg.neg (Finset.sum_congr rfl (fun b _ => ?_))
      rw [map_mul, eval_zpoly, MvPolynomial.eval_X]
      rfl
    have hL : ∑ l, ρ i l * (-(φ w * sysMatrix S0 i0 w) l j)
        = ∑ l, ∑ b, -((w ^ i0)⁻¹ * ((S0 b j).eval w * (ρ i l * φ w l b))) := by
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [Matrix.mul_apply, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [sysMatrix_entry]
      ring
    have hR : (w ^ i0)⁻¹ * (-∑ b, (S0 b j).eval w * ∑ l, ρ i l * φ w l b)
        = ∑ b, ∑ l, -((w ^ i0)⁻¹ * ((S0 b j).eval w * (ρ i l * φ w l b))) := by
      rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_neg_distrib]
    have e : ∑ l, ρ i l * (-(φ w * sysMatrix S0 i0 w) l j)
        = (w ^ i0)⁻¹ * MvPolynomial.eval (curve ρ φ w) (sysField S0 i0 (some (i, j))) := by
      rw [e1, hL, hR]
      exact Finset.sum_comm
    exact hs.congr_deriv e

/-- **Formula (3.4) of the note**: the derivative of `G(w ; ρ φ(w))` is
`w^(-i0) (z^i0 𝒟 G)(w ; ρ φ(w))`. -/
theorem hasDerivAt_eval_curve_sys {n k : ℕ} (ρ : Fin n → Fin k → ℂ)
    (S0 : Matrix (Fin k) (Fin k) (Polynomial ℂ)) (i0 : ℕ) (φ : ℂ → Matrix (Fin k) (Fin k) ℂ)
    (hφ : ∀ z ∈ Disc, ∀ a b, HasDerivAt (fun w => φ w a b)
      (-(φ z * sysMatrix S0 i0 z) a b) z)
    (G : MvPolynomial (Var n k) ℂ) {w : ℂ} (hw : w ∈ Disc) :
    HasDerivAt (fun u => MvPolynomial.eval (curve ρ φ u) G)
      ((w ^ i0)⁻¹ * MvPolynomial.eval (curve ρ φ w) (sysD S0 i0 G)) w :=
  hasDerivAt_eval_flow (sysField S0 i0) G (curve ρ φ) w (w ^ i0)
    (fun x => hasDerivAt_curve ρ S0 i0 φ hφ hw x)

end EFun

end
