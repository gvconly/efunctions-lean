-- The matrix of power series U[G] = "G(zC)", where C is the rational matrix of multiplication by an
-- element θ of a finite extension K of ℚ, in a basis b of K over ℚ:
--     U[G]_{ij} = ∑_N G_N (C^N)_{ij} z^N        (G in ℚ[[z]]).
-- Algebra only:  U[p·G] = M(p)·U[G] with M(p) = "p(zC)" (a matrix of polynomials);
--                (U[G])' = C·U[G'];   U is additive;
--                for D ≠ 0 and θ ≠ 0 there are a polynomial Dt ≠ 0 and a matrix A of polynomials with
--                A·M(D) = Dt·1   (adjugate; det M(D) ≠ 0 by evaluation at a rational point).
import Mathlib
import ClaudeLean.EFERing

set_option linter.deprecated false

noncomputable section

namespace EFun

variable {K : Type} [Field K] [Algebra ℚ K] {ι : Type} [Fintype ι] [DecidableEq ι]
  (b : Module.Basis ι ℚ K) (θ : K)

/-- The matrix of multiplication by `θ^N` in the basis `b`. -/
def Lpow (N : ℕ) : Matrix ι ι ℚ := Algebra.leftMulMatrix b (θ ^ N)

theorem Lpow_add (m n : ℕ) (i j : ι) :
    Lpow b θ (m + n) i j = ∑ k, Lpow b θ m i k * Lpow b θ n k j := by
  unfold Lpow
  rw [pow_add, map_mul, Matrix.mul_apply]

/-- The entries of `U[G]`. -/
def UG (G : PowerSeries ℚ) (i j : ι) : PowerSeries ℚ :=
  PowerSeries.mk fun N => PowerSeries.coeff N G * Lpow b θ N i j

theorem coeff_UG (G : PowerSeries ℚ) (i j : ι) (N : ℕ) :
    PowerSeries.coeff N (UG b θ G i j) = PowerSeries.coeff N G * Lpow b θ N i j := by
  unfold UG
  rw [PowerSeries.coeff_mk]

/-- The matrix `M(p) = p(zC)`. -/
def MP (p : Polynomial ℚ) : Matrix ι ι (Polynomial ℚ) :=
  fun i j => ∑ m ∈ Finset.range (p.natDegree + 1),
    Polynomial.monomial m (p.coeff m * Lpow b θ m i j)

theorem MP_apply (p : Polynomial ℚ) (i j : ι) :
    MP b θ p i j = ∑ m ∈ Finset.range (p.natDegree + 1),
      Polynomial.monomial m (p.coeff m * Lpow b θ m i j) := rfl

theorem coeff_MP (p : Polynomial ℚ) (i j : ι) (m : ℕ) :
    (MP b θ p i j).coeff m = p.coeff m * Lpow b θ m i j := by
  rw [MP_apply, Polynomial.finset_sum_coeff]
  by_cases hm : m ∈ Finset.range (p.natDegree + 1)
  · rw [Finset.sum_eq_single m]
    · rw [Polynomial.coeff_monomial, if_pos rfl]
    · intro n _ hn
      rw [Polynomial.coeff_monomial, if_neg hn]
    · intro h
      exact absurd hm h
  · have hlt : p.natDegree < m := by
      have h1 : ¬ m < p.natDegree + 1 := fun h => hm (Finset.mem_range.mpr h)
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_mul]
    refine Finset.sum_eq_zero (fun n hn => ?_)
    have hne : n ≠ m := fun h => hm (h ▸ hn)
    rw [Polynomial.coeff_monomial, if_neg hne]

/-- `U[p G] = M(p) U[G]`. -/
theorem UG_pmul (p : Polynomial ℚ) (G : PowerSeries ℚ) (i j : ι) :
    UG b θ ((p : PowerSeries ℚ) * G) i j
      = ∑ k, (MP b θ p i k : PowerSeries ℚ) * UG b θ G k j := by
  ext N
  have hL : PowerSeries.coeff N (UG b θ ((p : PowerSeries ℚ) * G) i j)
      = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal N,
          (p.coeff q.1 * PowerSeries.coeff q.2 G) * Lpow b θ N i j := by
    rw [coeff_UG, PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [Polynomial.coeff_coe]
  have each : ∀ k, PowerSeries.coeff N ((MP b θ p i k : PowerSeries ℚ) * UG b θ G k j)
      = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal N,
          (p.coeff q.1 * Lpow b θ q.1 i k) * (PowerSeries.coeff q.2 G * Lpow b θ q.2 k j) := by
    intro k
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [Polynomial.coeff_coe, coeff_MP, coeff_UG]
  have e : ∑ k, PowerSeries.coeff N ((MP b θ p i k : PowerSeries ℚ) * UG b θ G k j)
      = ∑ k, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal N,
          (p.coeff q.1 * Lpow b θ q.1 i k) * (PowerSeries.coeff q.2 G * Lpow b θ q.2 k j) :=
    Finset.sum_congr rfl (fun k _ => each k)
  have hR : PowerSeries.coeff N (∑ k, (MP b θ p i k : PowerSeries ℚ) * UG b θ G k j)
      = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal N, ∑ k,
          (p.coeff q.1 * Lpow b θ q.1 i k) * (PowerSeries.coeff q.2 G * Lpow b θ q.2 k j) := by
    rw [map_sum, e]
    exact Finset.sum_comm
  rw [hL, hR]
  refine Finset.sum_congr rfl (fun q hq => ?_)
  have h : q.1 + q.2 = N := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
  rw [← h, Lpow_add, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

/-- `(U[G])' = C U[G']`. -/
theorem pderiv_UG (G : PowerSeries ℚ) (i j : ι) :
    pderiv (UG b θ G i j) = ∑ k, (Lpow b θ 1 i k) • UG b θ (pderiv G) k j := by
  ext N
  have hR : PowerSeries.coeff N (∑ k, (Lpow b θ 1 i k) • UG b θ (pderiv G) k j)
      = ∑ k, Lpow b θ 1 i k
          * (((N : ℚ) + 1) * PowerSeries.coeff (N + 1) G * Lpow b θ N k j) := by
    rw [map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [map_smul, smul_eq_mul, coeff_UG, coeff_pderiv]
  have e : Lpow b θ (N + 1) i j = ∑ k, Lpow b θ 1 i k * Lpow b θ N k j := by
    rw [Nat.add_comm N 1]
    exact Lpow_add b θ 1 N i j
  rw [coeff_pderiv, coeff_UG, hR, e, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

theorem UG_sum {κ : Type*} (s : Finset κ) (f : κ → PowerSeries ℚ) (i j : ι) :
    UG b θ (∑ a ∈ s, f a) i j = ∑ a ∈ s, UG b θ (f a) i j := by
  ext N
  have hL : PowerSeries.coeff N (UG b θ (∑ a ∈ s, f a) i j)
      = ∑ a ∈ s, PowerSeries.coeff N (f a) * Lpow b θ N i j := by
    rw [coeff_UG, map_sum, Finset.sum_mul]
  have hR : PowerSeries.coeff N (∑ a ∈ s, UG b θ (f a) i j)
      = ∑ a ∈ s, PowerSeries.coeff N (f a) * Lpow b θ N i j := by
    rw [map_sum]
    exact Finset.sum_congr rfl (fun a _ => coeff_UG b θ (f a) i j N)
  rw [hL, hR]

/-! ### Inverting `M(D)` up to a nonzero polynomial -/

theorem MP_eval (p : Polynomial ℚ) (z0 : ℚ) (i j : ι) :
    (MP b θ p i j).eval z0
      = (Algebra.leftMulMatrix b (Polynomial.eval₂ (algebraMap ℚ K) (z0 • θ) p)) i j := by
  have key : ∀ m : ℕ, algebraMap ℚ K (p.coeff m) * (z0 • θ) ^ m
      = (p.coeff m * z0 ^ m) • θ ^ m := by
    intro m
    rw [smul_pow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul]
  rw [MP_apply, Polynomial.eval_finset_sum, Polynomial.eval₂_eq_sum_range, map_sum,
    Matrix.sum_apply]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  have e1 : Lpow b θ m i j = (Algebra.leftMulMatrix b (θ ^ m)) i j := rfl
  rw [Polynomial.eval_monomial, key m, map_smul, Matrix.smul_apply, smul_eq_mul, e1]
  ring

theorem exists_eval_ne (hθ : θ ≠ 0) (D : Polynomial ℚ) (hD : D ≠ 0) :
    ∃ z0 : ℚ, Polynomial.eval₂ (algebraMap ℚ K) (z0 • θ) D ≠ 0 := by
  by_contra hcon
  have hall : ∀ z0 : ℚ, Polynomial.eval₂ (algebraMap ℚ K) (z0 • θ) D = 0 := by
    intro z0
    by_contra h
    exact hcon ⟨z0, h⟩
  have hinf : Set.Infinite {x : K | (D.map (algebraMap ℚ K)).IsRoot x} := by
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective (smul_left_injective ℚ hθ))
    rintro x ⟨z0, rfl⟩
    show (D.map (algebraMap ℚ K)).eval (z0 • θ) = 0
    rw [Polynomial.eval_map]
    exact hall z0
  have h0 := Polynomial.eq_zero_of_infinite_isRoot _ hinf
  exact hD ((Polynomial.map_eq_zero (algebraMap ℚ K)).mp h0)

theorem det_leftMul_ne (x : K) (hx : x ≠ 0) : (Algebra.leftMulMatrix b x).det ≠ 0 := by
  intro h
  have h1 : Algebra.leftMulMatrix b x * Algebra.leftMulMatrix b x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_one, h, zero_mul] at h2
  exact zero_ne_one h2

theorem det_MP_ne (hθ : θ ≠ 0) (D : Polynomial ℚ) (hD : D ≠ 0) : (MP b θ D).det ≠ 0 := by
  obtain ⟨z0, hz0⟩ := exists_eval_ne θ hθ D hD
  intro h
  have h2 := RingHom.map_det (Polynomial.evalRingHom z0) (MP b θ D)
  have h3 : (Polynomial.evalRingHom z0).mapMatrix (MP b θ D)
      = Algebra.leftMulMatrix b (Polynomial.eval₂ (algebraMap ℚ K) (z0 • θ) D) := by
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom]
    exact MP_eval b θ D z0 i j
  rw [h3, h, map_zero] at h2
  exact det_leftMul_ne b _ hz0 h2.symm

/-- `A · M(D) = Dt · 1` with `Dt ≠ 0`. -/
theorem exists_adj (hθ : θ ≠ 0) (D : Polynomial ℚ) (hD : D ≠ 0) :
    ∃ (Dt : Polynomial ℚ) (A : Matrix ι ι (Polynomial ℚ)), Dt ≠ 0 ∧
      ∀ l k, ∑ i, A l i * MP b θ D i k = if l = k then Dt else 0 := by
  refine ⟨(MP b θ D).det, (MP b θ D).adjugate, det_MP_ne b θ hθ D hD, fun l k => ?_⟩
  have h := congrFun (congrFun (Matrix.adjugate_mul (MP b θ D)) l) k
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero] at h
  exact h

end EFun

end
