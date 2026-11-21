-- Polynomials in the variables t^(i)_l with coefficients in polynomials in z:
--   cder  = derivative of the coefficients (∂/∂z),
--   bigD  = the operator z^i0 · 𝒟 of the note,
--   evalAt w v = evaluation at z = w, t = v,
-- the chain rule along a curve, and formula (3.4) of the note for the curve w ↦ (w ; ρ φ(w)).
import Mathlib
import ClaudeLean.EFUnique

noncomputable section

namespace EFun

/-! ### The derivative of the coefficients -/

/-- `∂/∂z` on polynomials in `t` with coefficients in `R[z]`. -/
def cder {R : Type*} [CommRing R] {σ : Type*} (G : MvPolynomial σ (Polynomial R)) :
    MvPolynomial σ (Polynomial R) :=
  ∑ d ∈ G.support, MvPolynomial.monomial d (Polynomial.derivative (G.coeff d))

theorem coeff_cder {R : Type*} [CommRing R] {σ : Type*} (G : MvPolynomial σ (Polynomial R))
    (d : σ →₀ ℕ) : (cder G).coeff d = Polynomial.derivative (G.coeff d) := by
  classical
  unfold cder
  rw [MvPolynomial.coeff_sum]
  by_cases h : d ∈ G.support
  · rw [Finset.sum_eq_single_of_mem d h]
    · simp [MvPolynomial.coeff_monomial]
    · intro b _ hb
      simp [MvPolynomial.coeff_monomial, hb]
  · have h0 : G.coeff d = 0 := by
      by_contra hne
      exact h (MvPolynomial.mem_support_iff.mpr hne)
    rw [h0, Polynomial.derivative_zero]
    refine Finset.sum_eq_zero (fun b hb => ?_)
    have hbd : b ≠ d := fun e => h (e ▸ hb)
    simp [MvPolynomial.coeff_monomial, hbd]

theorem cder_add {R : Type*} [CommRing R] {σ : Type*} (G H : MvPolynomial σ (Polynomial R)) :
    cder (G + H) = cder G + cder H := by
  refine MvPolynomial.ext _ _ (fun d => ?_)
  rw [coeff_cder, MvPolynomial.coeff_add, MvPolynomial.coeff_add, coeff_cder, coeff_cder,
    Polynomial.derivative_add]

theorem cder_C {R : Type*} [CommRing R] {σ : Type*} (p : Polynomial R) :
    cder (MvPolynomial.C p : MvPolynomial σ (Polynomial R))
      = MvPolynomial.C (Polynomial.derivative p) := by
  classical
  refine MvPolynomial.ext _ _ (fun d => ?_)
  rw [coeff_cder, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
  split_ifs <;> simp

theorem cder_mul_X {R : Type*} [CommRing R] {σ : Type*} (G : MvPolynomial σ (Polynomial R))
    (x : σ) : cder (G * MvPolynomial.X x) = cder G * MvPolynomial.X x := by
  classical
  refine MvPolynomial.ext _ _ (fun d => ?_)
  rw [coeff_cder, MvPolynomial.coeff_mul_X', MvPolynomial.coeff_mul_X', coeff_cder]
  split_ifs <;> simp

/-! ### The operator `z^i0 · 𝒟` -/

/-- `z^i0 𝒟 = z^i0 ∂/∂z - ∑_i ∑_{l,j} S0_{l j}(z) t^(i)_l ∂/∂t^(i)_j`. -/
def bigD {R : Type*} [CommRing R] {n k : ℕ} (S0 : Matrix (Fin k) (Fin k) (Polynomial R))
    (i0 : ℕ) (G : MvPolynomial (Fin n × Fin k) (Polynomial R)) :
    MvPolynomial (Fin n × Fin k) (Polynomial R) :=
  MvPolynomial.C (Polynomial.X ^ i0) * cder G
    - ∑ i : Fin n, ∑ l : Fin k, ∑ j : Fin k,
        MvPolynomial.C (S0 l j) * MvPolynomial.X (i, l) * MvPolynomial.pderiv (i, j) G

/-! ### Evaluation and the chain rule -/

/-- Evaluation at `z = w`, `t = v`. -/
def evalAt {τ : Type*} (w : ℂ) (v : τ → ℂ) : MvPolynomial τ (Polynomial ℂ) →+* ℂ :=
  MvPolynomial.eval₂Hom (Polynomial.evalRingHom w) v

theorem evalAt_C {τ : Type*} (w : ℂ) (v : τ → ℂ) (p : Polynomial ℂ) :
    evalAt w v (MvPolynomial.C p) = p.eval w := by
  unfold evalAt
  rw [MvPolynomial.eval₂Hom_C, Polynomial.coe_evalRingHom]

theorem evalAt_X {τ : Type*} (w : ℂ) (v : τ → ℂ) (x : τ) :
    evalAt w v (MvPolynomial.X x) = v x := by
  unfold evalAt
  rw [MvPolynomial.eval₂Hom_X']

/-- The statement of the chain rule for `G` along `u ↦ (u ; γ(u))` at the point `w`. -/
def ChainAt2 {τ : Type*} [Fintype τ] (γ : ℂ → τ → ℂ) (γ' : τ → ℂ) (w : ℂ)
    (G : MvPolynomial τ (Polynomial ℂ)) : Prop :=
  HasDerivAt (fun u => evalAt u (γ u) G)
    (evalAt w (γ w) (cder G) + ∑ x, evalAt w (γ w) (MvPolynomial.pderiv x G) * γ' x) w

theorem chainAt2_C {τ : Type*} [Fintype τ] (γ : ℂ → τ → ℂ) (γ' : τ → ℂ) (w : ℂ)
    (p : Polynomial ℂ) : ChainAt2 γ γ' w (MvPolynomial.C p) := by
  unfold ChainAt2
  have h0 : (∑ x, evalAt w (γ w) (MvPolynomial.pderiv x
      (MvPolynomial.C p : MvPolynomial τ (Polynomial ℂ))) * γ' x) = 0 := by
    simp
  have h1 : (fun u => evalAt u (γ u) (MvPolynomial.C p : MvPolynomial τ (Polynomial ℂ)))
      = fun u => p.eval u := by
    funext u
    rw [evalAt_C]
  rw [h0, h1, cder_C, evalAt_C, add_zero]
  exact p.hasDerivAt w

theorem chainAt2_add {τ : Type*} [Fintype τ] {γ : ℂ → τ → ℂ} {γ' : τ → ℂ} {w : ℂ}
    {p q : MvPolynomial τ (Polynomial ℂ)} (hp : ChainAt2 γ γ' w p) (hq : ChainAt2 γ γ' w q) :
    ChainAt2 γ γ' w (p + q) := by
  unfold ChainAt2 at hp hq ⊢
  have h := hp.add hq
  have e1 : (fun u => evalAt u (γ u) (p + q))
      = fun u => evalAt u (γ u) p + evalAt u (γ u) q := by
    funext u
    rw [map_add]
  have e3 : ∑ x, evalAt w (γ w) (MvPolynomial.pderiv x (p + q)) * γ' x
      = ∑ x, evalAt w (γ w) (MvPolynomial.pderiv x p) * γ' x
        + ∑ x, evalAt w (γ w) (MvPolynomial.pderiv x q) * γ' x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [map_add, map_add, add_mul]
  have e2 : evalAt w (γ w) (cder (p + q))
        + ∑ x, evalAt w (γ w) (MvPolynomial.pderiv x (p + q)) * γ' x
      = (evalAt w (γ w) (cder p) + ∑ x, evalAt w (γ w) (MvPolynomial.pderiv x p) * γ' x)
        + (evalAt w (γ w) (cder q) + ∑ x, evalAt w (γ w) (MvPolynomial.pderiv x q) * γ' x) := by
    rw [cder_add, map_add, e3]
    ring
  rw [e1, e2]
  exact h

/-- The Leibniz rule for the partial derivatives of `p * X x0`, after a ring homomorphism. -/
theorem sum_pderiv_mul_X {τ : Type*} [Fintype τ] {S A : Type*} [CommRing S] [CommRing A]
    (E : MvPolynomial τ S →+* A) (p : MvPolynomial τ S) (x0 : τ) (c : τ → A) :
    ∑ x, E (MvPolynomial.pderiv x (p * MvPolynomial.X x0)) * c x
      = (∑ x, E (MvPolynomial.pderiv x p) * c x) * E (MvPolynomial.X x0) + E p * c x0 := by
  classical
  have e3 : ∀ x, E (MvPolynomial.pderiv x (p * MvPolynomial.X x0)) * c x
      = E (MvPolynomial.pderiv x p) * c x * E (MvPolynomial.X x0)
        + E p * (if x = x0 then c x else 0) := by
    intro x
    have hl : MvPolynomial.pderiv x (p * MvPolynomial.X x0)
        = p * MvPolynomial.pderiv x (MvPolynomial.X x0 : MvPolynomial τ S)
          + MvPolynomial.X x0 * MvPolynomial.pderiv x p := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    by_cases hx : x = x0
    · have hi : (if x = x0 then c x else 0) = c x := by
        simp [hx]
      rw [hl, hi, hx, MvPolynomial.pderiv_X_self, map_add, map_mul, map_mul, map_one]
      ring
    · have hi : (if x = x0 then c x else 0) = 0 := by
        simp [hx]
      have h0 : MvPolynomial.pderiv x (MvPolynomial.X x0 : MvPolynomial τ S) = 0 :=
        MvPolynomial.pderiv_X_of_ne (Ne.symm hx)
      rw [hl, hi, h0, map_add, map_mul, map_mul, map_zero]
      ring
  have e4 : ∑ x, (if x = x0 then c x else 0) = c x0 := by
    simp
  have e5 : ∑ x, E (MvPolynomial.pderiv x (p * MvPolynomial.X x0)) * c x
      = ∑ x, (E (MvPolynomial.pderiv x p) * c x * E (MvPolynomial.X x0)
        + E p * (if x = x0 then c x else 0)) :=
    Finset.sum_congr rfl (fun x _ => e3 x)
  have e6 : ∑ x, E p * (if x = x0 then c x else 0) = E p * c x0 := by
    rw [← Finset.mul_sum, e4]
  have e7 : ∑ x, E (MvPolynomial.pderiv x p) * c x * E (MvPolynomial.X x0)
      = (∑ x, E (MvPolynomial.pderiv x p) * c x) * E (MvPolynomial.X x0) := by
    rw [Finset.sum_mul]
  rw [e5, Finset.sum_add_distrib, e7, e6]

theorem chainAt2_mul_X {τ : Type*} [Fintype τ] {γ : ℂ → τ → ℂ} {γ' : τ → ℂ} {w : ℂ}
    (hγ : ∀ x, HasDerivAt (fun u => γ u x) (γ' x) w)
    {p : MvPolynomial τ (Polynomial ℂ)} (x0 : τ) (hp : ChainAt2 γ γ' w p) :
    ChainAt2 γ γ' w (p * MvPolynomial.X x0) := by
  unfold ChainAt2 at hp ⊢
  have h := hp.mul (hγ x0)
  have e1 : (fun u => evalAt u (γ u) (p * MvPolynomial.X x0))
      = fun u => evalAt u (γ u) p * γ u x0 := by
    funext u
    rw [map_mul, evalAt_X]
  have e2 : evalAt w (γ w) (cder (p * MvPolynomial.X x0))
        + ∑ x, evalAt w (γ w) (MvPolynomial.pderiv x (p * MvPolynomial.X x0)) * γ' x
      = (evalAt w (γ w) (cder p) + ∑ x, evalAt w (γ w) (MvPolynomial.pderiv x p) * γ' x)
          * γ w x0
        + evalAt w (γ w) p * γ' x0 := by
    rw [cder_mul_X, map_mul, sum_pderiv_mul_X (evalAt w (γ w)) p x0 γ', evalAt_X]
    ring
  rw [e1, e2]
  exact h

/-- **Chain rule** for `u ↦ G(u ; γ(u))`. -/
theorem hasDerivAt_evalAt_curve {τ : Type*} [Fintype τ] (G : MvPolynomial τ (Polynomial ℂ))
    (γ : ℂ → τ → ℂ) (γ' : τ → ℂ) (w : ℂ) (hγ : ∀ x, HasDerivAt (fun u => γ u x) (γ' x) w) :
    HasDerivAt (fun u => evalAt u (γ u) G)
      (evalAt w (γ w) (cder G) + ∑ x, evalAt w (γ w) (MvPolynomial.pderiv x G) * γ' x) w :=
  MvPolynomial.induction_on (motive := ChainAt2 γ γ' w) G (fun p => chainAt2_C γ γ' w p)
    (fun _ _ hp hq => chainAt2_add hp hq) (fun _ x0 hp => chainAt2_mul_X hγ x0 hp)

/-! ### The curve `w ↦ ρ φ(w)` and formula (3.4) -/

theorem evalAt_bigD {n k : ℕ} (S0 : Matrix (Fin k) (Fin k) (Polynomial ℂ)) (i0 : ℕ)
    (G : MvPolynomial (Fin n × Fin k) (Polynomial ℂ)) (w : ℂ) (v : Fin n × Fin k → ℂ) :
    evalAt w v (bigD S0 i0 G) = w ^ i0 * evalAt w v (cder G)
      - ∑ i, ∑ l, ∑ j, (S0 l j).eval w * v (i, l) * evalAt w v (MvPolynomial.pderiv (i, j) G) := by
  unfold bigD
  rw [map_sub, map_mul, evalAt_C, Polynomial.eval_pow, Polynomial.eval_X, map_sum]
  refine congrArg (fun t => w ^ i0 * evalAt w v (cder G) - t)
    (Finset.sum_congr rfl (fun i _ => ?_))
  rw [map_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_mul, map_mul, evalAt_C, evalAt_X]

/-- The point `ρ φ(w)`: its coordinate `(i, j)` is `∑_l ρ_{i l} φ(w)_{l j}`. -/
def curve2 {n k : ℕ} (ρ : Fin n → Fin k → ℂ) (φ : ℂ → Matrix (Fin k) (Fin k) ℂ) (w : ℂ) :
    Fin n × Fin k → ℂ :=
  fun x => ∑ l, ρ x.1 l * φ w l x.2

theorem hasDerivAt_curve2 {n k : ℕ} (ρ : Fin n → Fin k → ℂ)
    (S0 : Matrix (Fin k) (Fin k) (Polynomial ℂ)) (i0 : ℕ) (φ : ℂ → Matrix (Fin k) (Fin k) ℂ)
    (hφ : ∀ z ∈ Disc, ∀ a b, HasDerivAt (fun w => φ w a b)
      (-(φ z * sysMatrix S0 i0 z) a b) z)
    {w : ℂ} (hw : w ∈ Disc) (x : Fin n × Fin k) :
    HasDerivAt (fun u => curve2 ρ φ u x)
      ((w ^ i0)⁻¹ * (-∑ b, (S0 b x.2).eval w * curve2 ρ φ w (x.1, b))) w := by
  have hd : ∀ l ∈ (Finset.univ : Finset (Fin k)), HasDerivAt (fun u => ρ x.1 l * φ u l x.2)
      (ρ x.1 l * (-(φ w * sysMatrix S0 i0 w) l x.2)) w :=
    fun l _ => (hφ w hw l x.2).const_mul (ρ x.1 l)
  have hs : HasDerivAt (fun u => ∑ l, ρ x.1 l * φ u l x.2)
      (∑ l, ρ x.1 l * (-(φ w * sysMatrix S0 i0 w) l x.2)) w :=
    HasDerivAt.fun_sum hd
  have hL : ∑ l, ρ x.1 l * (-(φ w * sysMatrix S0 i0 w) l x.2)
      = ∑ l, ∑ b, -((w ^ i0)⁻¹ * ((S0 b x.2).eval w * (ρ x.1 l * φ w l b))) := by
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [Matrix.mul_apply, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [sysMatrix_apply]
    ring
  have hR : (w ^ i0)⁻¹ * (-∑ b, (S0 b x.2).eval w * ∑ l, ρ x.1 l * φ w l b)
      = ∑ b, ∑ l, -((w ^ i0)⁻¹ * ((S0 b x.2).eval w * (ρ x.1 l * φ w l b))) := by
    rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_neg_distrib]
  have e : ∑ l, ρ x.1 l * (-(φ w * sysMatrix S0 i0 w) l x.2)
      = (w ^ i0)⁻¹ * (-∑ b, (S0 b x.2).eval w * curve2 ρ φ w (x.1, b)) := by
    show _ = (w ^ i0)⁻¹ * (-∑ b, (S0 b x.2).eval w * ∑ l, ρ x.1 l * φ w l b)
    rw [hL, hR]
    exact Finset.sum_comm
  exact hs.congr_deriv e

theorem flow_algebra {n k : ℕ} (c A wi : ℂ) (hc : c * wi = 1) (E : Fin n × Fin k → ℂ)
    (s : Fin k → Fin k → ℂ) (g : Fin n × Fin k → ℂ) :
    A + ∑ x, E x * (c * -∑ b, s b x.2 * g (x.1, b))
      = c * (wi * A - ∑ i, ∑ l, ∑ j, s l j * g (i, l) * E (i, j)) := by
  have hsum : ∑ x, E x * (c * -∑ b, s b x.2 * g (x.1, b))
      = ∑ i, ∑ j, E (i, j) * (c * -∑ b, s b j * g (i, b)) := by
    first
      | exact Fintype.sum_prod_type
      | exact Fintype.sum_prod_type _
  have hi : ∀ i, ∑ j, E (i, j) * (c * -∑ b, s b j * g (i, b))
      = -(c * ∑ l, ∑ j, s l j * g (i, l) * E (i, j)) := by
    intro i
    have hA : ∀ j, E (i, j) * (c * -∑ b, s b j * g (i, b))
        = ∑ b, -(c * (s b j * g (i, b) * E (i, j))) := by
      intro j
      rw [mul_neg, mul_neg, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun b _ => by ring)
    have hB : -(c * ∑ l, ∑ j, s l j * g (i, l) * E (i, j))
        = ∑ l, ∑ j, -(c * (s l j * g (i, l) * E (i, j))) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [Finset.mul_sum, Finset.sum_neg_distrib]
    have hC : ∑ j, E (i, j) * (c * -∑ b, s b j * g (i, b))
        = ∑ j, ∑ b, -(c * (s b j * g (i, b) * E (i, j))) :=
      Finset.sum_congr rfl (fun j _ => hA j)
    rw [hC, hB]
    exact Finset.sum_comm
  have h1 : ∑ x, E x * (c * -∑ b, s b x.2 * g (x.1, b))
      = -(c * ∑ i, ∑ l, ∑ j, s l j * g (i, l) * E (i, j)) := by
    rw [hsum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => hi i)
  rw [h1, mul_sub, ← mul_assoc, hc, one_mul, sub_eq_add_neg]

/-- **Formula (3.4) of the note**, for polynomials in `t` with coefficients in `ℂ[z]`:
the derivative of `G(w ; ρ φ(w))` is `w^(-i0) (z^i0 𝒟 G)(w ; ρ φ(w))`. -/
theorem hasDerivAt_evalAt_bigD {n k : ℕ} (ρ : Fin n → Fin k → ℂ)
    (S0 : Matrix (Fin k) (Fin k) (Polynomial ℂ)) (i0 : ℕ) (φ : ℂ → Matrix (Fin k) (Fin k) ℂ)
    (hφ : ∀ z ∈ Disc, ∀ a b, HasDerivAt (fun w => φ w a b)
      (-(φ z * sysMatrix S0 i0 z) a b) z)
    (G : MvPolynomial (Fin n × Fin k) (Polynomial ℂ)) {w : ℂ} (hw : w ∈ Disc) :
    HasDerivAt (fun u => evalAt u (curve2 ρ φ u) G)
      ((w ^ i0)⁻¹ * evalAt w (curve2 ρ φ w) (bigD S0 i0 G)) w := by
  have hw0 : w ^ i0 ≠ 0 := pow_ne_zero i0 (ne_zero_of_mem_Disc hw)
  have h := hasDerivAt_evalAt_curve G (curve2 ρ φ)
    (fun x => (w ^ i0)⁻¹ * (-∑ b, (S0 b x.2).eval w * curve2 ρ φ w (x.1, b))) w
    (fun x => hasDerivAt_curve2 ρ S0 i0 φ hφ hw x)
  have e : evalAt w (curve2 ρ φ w) (cder G)
        + ∑ x, evalAt w (curve2 ρ φ w) (MvPolynomial.pderiv x G)
            * ((w ^ i0)⁻¹ * (-∑ b, (S0 b x.2).eval w * curve2 ρ φ w (x.1, b)))
      = (w ^ i0)⁻¹ * evalAt w (curve2 ρ φ w) (bigD S0 i0 G) := by
    rw [evalAt_bigD]
    exact flow_algebra ((w ^ i0)⁻¹) (evalAt w (curve2 ρ φ w) (cder G)) (w ^ i0)
      (inv_mul_cancel₀ hw0) (fun x => evalAt w (curve2 ρ φ w) (MvPolynomial.pderiv x G))
      (fun b j => (S0 b j).eval w) (curve2 ρ φ w)
  exact h.congr_deriv e

end EFun

end
