-- The chain rule for a polynomial in several variables along a curve, and the flow of a
-- polynomial vector field: if γ'_x(w) = c⁻¹ f_x(γ(w)) for all x then
--   (d/dw) G(γ(w)) = c⁻¹ (∑_x f_x ∂G/∂x)(γ(w)).
-- This is formula (3.4) of the note, in general form.
import Mathlib

noncomputable section

namespace EFun

/-- The statement of the chain rule for `G` along the curve `γ` at the point `w`. -/
def ChainAt {τ : Type*} [Fintype τ] (γ : ℂ → τ → ℂ) (γ' : τ → ℂ) (w : ℂ)
    (G : MvPolynomial τ ℂ) : Prop :=
  HasDerivAt (fun u => MvPolynomial.eval (γ u) G)
    (∑ x, MvPolynomial.eval (γ w) (MvPolynomial.pderiv x G) * γ' x) w

theorem chainAt_C {τ : Type*} [Fintype τ] (γ : ℂ → τ → ℂ) (γ' : τ → ℂ) (w : ℂ) (a : ℂ) :
    ChainAt γ γ' w (MvPolynomial.C a) := by
  unfold ChainAt
  have h0 : (∑ x, MvPolynomial.eval (γ w)
      (MvPolynomial.pderiv x (MvPolynomial.C a : MvPolynomial τ ℂ)) * γ' x) = 0 := by
    simp
  have h1 : (fun u => MvPolynomial.eval (γ u) (MvPolynomial.C a : MvPolynomial τ ℂ))
      = fun _ => a := by
    funext u
    simp
  rw [h0, h1]
  exact hasDerivAt_const w a

theorem chainAt_add {τ : Type*} [Fintype τ] {γ : ℂ → τ → ℂ} {γ' : τ → ℂ} {w : ℂ}
    {p q : MvPolynomial τ ℂ} (hp : ChainAt γ γ' w p) (hq : ChainAt γ γ' w q) :
    ChainAt γ γ' w (p + q) := by
  unfold ChainAt at hp hq ⊢
  have h := hp.add hq
  have e1 : (fun u => MvPolynomial.eval (γ u) (p + q))
      = fun u => MvPolynomial.eval (γ u) p + MvPolynomial.eval (γ u) q := by
    funext u
    rw [map_add]
  have e2 : ∑ x, MvPolynomial.eval (γ w) (MvPolynomial.pderiv x (p + q)) * γ' x
      = ∑ x, MvPolynomial.eval (γ w) (MvPolynomial.pderiv x p) * γ' x
        + ∑ x, MvPolynomial.eval (γ w) (MvPolynomial.pderiv x q) * γ' x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [map_add, map_add, add_mul]
  rw [e1, e2]
  exact h

theorem chainAt_mul_X {τ : Type*} [Fintype τ] {γ : ℂ → τ → ℂ} {γ' : τ → ℂ} {w : ℂ}
    (hγ : ∀ x, HasDerivAt (fun u => γ u x) (γ' x) w)
    {p : MvPolynomial τ ℂ} (x0 : τ) (hp : ChainAt γ γ' w p) :
    ChainAt γ γ' w (p * MvPolynomial.X x0) := by
  classical
  unfold ChainAt at hp ⊢
  have h := hp.mul (hγ x0)
  have e1 : (fun u => MvPolynomial.eval (γ u) (p * MvPolynomial.X x0))
      = fun u => MvPolynomial.eval (γ u) p * γ u x0 := by
    funext u
    rw [map_mul, MvPolynomial.eval_X]
  have e3 : ∀ x, MvPolynomial.eval (γ w) (MvPolynomial.pderiv x (p * MvPolynomial.X x0)) * γ' x
      = MvPolynomial.eval (γ w) (MvPolynomial.pderiv x p) * γ' x * γ w x0
        + MvPolynomial.eval (γ w) p * (if x = x0 then γ' x else 0) := by
    intro x
    have hl : MvPolynomial.pderiv x (p * MvPolynomial.X x0)
        = p * MvPolynomial.pderiv x (MvPolynomial.X x0 : MvPolynomial τ ℂ)
          + MvPolynomial.X x0 * MvPolynomial.pderiv x p := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    by_cases hx : x = x0
    · have hi : (if x = x0 then γ' x else 0) = γ' x := by
        simp [hx]
      rw [hl, hi, hx, MvPolynomial.pderiv_X_self, map_add, map_mul, map_mul, map_one,
        MvPolynomial.eval_X]
      ring
    · have hi : (if x = x0 then γ' x else 0) = 0 := by
        simp [hx]
      have h0 : MvPolynomial.pderiv x (MvPolynomial.X x0 : MvPolynomial τ ℂ) = 0 :=
        MvPolynomial.pderiv_X_of_ne (Ne.symm hx)
      rw [hl, hi, h0, map_add, map_mul, map_mul, map_zero, MvPolynomial.eval_X]
      ring
  have e4 : ∑ x, (if x = x0 then γ' x else 0) = γ' x0 := by
    simp
  have e5 : ∑ x, MvPolynomial.eval (γ w) (MvPolynomial.pderiv x (p * MvPolynomial.X x0)) * γ' x
      = ∑ x, (MvPolynomial.eval (γ w) (MvPolynomial.pderiv x p) * γ' x * γ w x0
        + MvPolynomial.eval (γ w) p * (if x = x0 then γ' x else 0)) :=
    Finset.sum_congr rfl (fun x _ => e3 x)
  have e6 : ∑ x, MvPolynomial.eval (γ w) p * (if x = x0 then γ' x else 0)
      = MvPolynomial.eval (γ w) p * γ' x0 := by
    rw [← Finset.mul_sum, e4]
  have e7 : ∑ x, MvPolynomial.eval (γ w) (MvPolynomial.pderiv x p) * γ' x * γ w x0
      = (∑ x, MvPolynomial.eval (γ w) (MvPolynomial.pderiv x p) * γ' x) * γ w x0 := by
    rw [Finset.sum_mul]
  have e2 : ∑ x, MvPolynomial.eval (γ w) (MvPolynomial.pderiv x (p * MvPolynomial.X x0)) * γ' x
      = (∑ x, MvPolynomial.eval (γ w) (MvPolynomial.pderiv x p) * γ' x) * γ w x0
        + MvPolynomial.eval (γ w) p * γ' x0 := by
    rw [e5, Finset.sum_add_distrib, e7, e6]
  rw [e1, e2]
  exact h

/-- **Chain rule** for `u ↦ G(γ(u))`, `G` a polynomial in the variables `x ∈ τ`. -/
theorem hasDerivAt_eval_curve {τ : Type*} [Fintype τ] (G : MvPolynomial τ ℂ) (γ : ℂ → τ → ℂ)
    (γ' : τ → ℂ) (w : ℂ) (hγ : ∀ x, HasDerivAt (fun u => γ u x) (γ' x) w) :
    HasDerivAt (fun u => MvPolynomial.eval (γ u) G)
      (∑ x, MvPolynomial.eval (γ w) (MvPolynomial.pderiv x G) * γ' x) w :=
  MvPolynomial.induction_on (motive := ChainAt γ γ' w) G (fun a => chainAt_C γ γ' w a)
    (fun _ _ hp hq => chainAt_add hp hq) (fun _ x0 hp => chainAt_mul_X hγ x0 hp)

/-- The vector field `∑_x f_x ∂/∂x` applied to `G`. -/
def flowD {R : Type*} [CommRing R] {τ : Type*} [Fintype τ] (f : τ → MvPolynomial τ R)
    (G : MvPolynomial τ R) : MvPolynomial τ R :=
  ∑ x, f x * MvPolynomial.pderiv x G

theorem eval_flowD {R : Type*} [CommRing R] {τ : Type*} [Fintype τ] (f : τ → MvPolynomial τ R)
    (G : MvPolynomial τ R) (v : τ → R) :
    MvPolynomial.eval v (flowD f G)
      = ∑ x, MvPolynomial.eval v (f x) * MvPolynomial.eval v (MvPolynomial.pderiv x G) := by
  unfold flowD
  rw [map_sum]
  exact Finset.sum_congr rfl (fun x _ => map_mul (MvPolynomial.eval v) _ _)

/-- **The flow**: along a curve with `γ'_x(w) = c⁻¹ f_x(γ(w))`, the derivative of `G(γ(u))` at `w`
is `c⁻¹ (flowD f G)(γ(w))`. -/
theorem hasDerivAt_eval_flow {τ : Type*} [Fintype τ] (f : τ → MvPolynomial τ ℂ)
    (G : MvPolynomial τ ℂ) (γ : ℂ → τ → ℂ) (w c : ℂ)
    (hγ : ∀ x, HasDerivAt (fun u => γ u x) (c⁻¹ * MvPolynomial.eval (γ w) (f x)) w) :
    HasDerivAt (fun u => MvPolynomial.eval (γ u) G)
      (c⁻¹ * MvPolynomial.eval (γ w) (flowD f G)) w := by
  have h := hasDerivAt_eval_curve G γ (fun x => c⁻¹ * MvPolynomial.eval (γ w) (f x)) w hγ
  have e : ∑ x, MvPolynomial.eval (γ w) (MvPolynomial.pderiv x G)
        * (c⁻¹ * MvPolynomial.eval (γ w) (f x))
      = c⁻¹ * MvPolynomial.eval (γ w) (flowD f G) := by
    rw [eval_flowD, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun x _ => by ring)
  exact h.congr_deriv e

/-- `flowD f` is additive and satisfies the Leibniz rule. -/
theorem flowD_add {R : Type*} [CommRing R] {τ : Type*} [Fintype τ] (f : τ → MvPolynomial τ R)
    (G1 G2 : MvPolynomial τ R) : flowD f (G1 + G2) = flowD f G1 + flowD f G2 := by
  unfold flowD
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [map_add, mul_add]

theorem flowD_mul {R : Type*} [CommRing R] {τ : Type*} [Fintype τ] (f : τ → MvPolynomial τ R)
    (G1 G2 : MvPolynomial τ R) : flowD f (G1 * G2) = G1 * flowD f G2 + G2 * flowD f G1 := by
  unfold flowD
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

theorem flowD_X {R : Type*} [CommRing R] {τ : Type*} [Fintype τ] (f : τ → MvPolynomial τ R)
    (x0 : τ) : flowD f (MvPolynomial.X x0) = f x0 := by
  classical
  unfold flowD
  have h : ∀ x ∈ (Finset.univ : Finset τ),
      f x * MvPolynomial.pderiv x (MvPolynomial.X x0 : MvPolynomial τ R)
        = if x = x0 then f x else 0 := by
    intro x _
    by_cases hx : x = x0
    · rw [hx, MvPolynomial.pderiv_X_self, mul_one]
      simp
    · have h0 : MvPolynomial.pderiv x (MvPolynomial.X x0 : MvPolynomial τ R) = 0 :=
        MvPolynomial.pderiv_X_of_ne (Ne.symm hx)
      rw [h0, mul_zero]
      simp [hx]
  rw [Finset.sum_congr rfl h]
  simp

theorem flowD_C {R : Type*} [CommRing R] {τ : Type*} [Fintype τ] (f : τ → MvPolynomial τ R)
    (a : R) : flowD f (MvPolynomial.C a) = 0 := by
  unfold flowD
  simp

end EFun

end
