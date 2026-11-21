-- Power series with rational coefficients as functions: sums, products, polynomials.
-- The vector of E-functions f as a solution of its differential system on the disc,
-- and the identity φ(z) f(z) = f(1).
import Mathlib
import ClaudeLean.EFEntire

noncomputable section

namespace EFun

/-- The series converges absolutely at every point. -/
def AbsConv (g : PowerSeries ℚ) : Prop :=
  ∀ z : ℂ, Summable fun N : ℕ => ‖cc g N * z ^ N‖

theorem AbsConv.hasSum {g : PowerSeries ℚ} (hg : AbsConv g) (z : ℂ) :
    HasSum (fun N : ℕ => cc g N * z ^ N) (efun g z) :=
  (hg z).of_norm.hasSum

theorem absConv_of_isEFunction (g : PowerSeries ℚ) (hg : IsEFunction g) : AbsConv g := by
  intro z
  obtain ⟨C, hC⟩ := hg.growth
  have hs : Summable fun N : ℕ => (C : ℝ) * (((C : ℝ) * ‖z‖) ^ N / (N.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial ((C : ℝ) * ‖z‖)).mul_left _
  exact Summable.of_nonneg_of_le (fun N => norm_nonneg _) (norm_term_le g C hC z) hs

theorem absConv_pderiv (g : PowerSeries ℚ) (hg : IsEFunction g) : AbsConv (pderiv g) := by
  intro z
  obtain ⟨C, hC⟩ := hg.growth
  have hz : z ∈ Metric.ball (0 : ℂ) (‖z‖ + 1) := by
    rw [mem_ball_zero_iff]
    linarith
  have hs : Summable fun N : ℕ => ubound C z (N + 1) :=
    (summable_nat_add_iff 1).mpr (summable_ubound C z)
  refine Summable.of_nonneg_of_le (fun N => norm_nonneg _) (fun N => ?_) hs
  rw [← dterm_succ g z N]
  exact norm_dterm_le g C hC z (N + 1) z hz

/-! ### Finite sums -/

theorem cc_sum {ι : Type*} (s : Finset ι) (g : ι → PowerSeries ℚ) (N : ℕ) :
    cc (∑ i ∈ s, g i) N = ∑ i ∈ s, cc (g i) N := by
  unfold cc
  rw [map_sum, Rat.cast_sum]

theorem AbsConv.sum {ι : Type*} (s : Finset ι) (g : ι → PowerSeries ℚ)
    (hg : ∀ i ∈ s, AbsConv (g i)) : AbsConv (∑ i ∈ s, g i) := by
  intro z
  have hs : Summable fun N : ℕ => ∑ i ∈ s, ‖cc (g i) N * z ^ N‖ :=
    summable_sum (fun i hi => hg i hi z)
  refine Summable.of_nonneg_of_le (fun N => norm_nonneg _) (fun N => ?_) hs
  rw [cc_sum, Finset.sum_mul]
  exact norm_sum_le _ _

theorem efun_sum {ι : Type*} (s : Finset ι) (g : ι → PowerSeries ℚ)
    (hg : ∀ i ∈ s, AbsConv (g i)) (z : ℂ) :
    efun (∑ i ∈ s, g i) z = ∑ i ∈ s, efun (g i) z := by
  have h : HasSum (fun N : ℕ => ∑ i ∈ s, cc (g i) N * z ^ N) (∑ i ∈ s, efun (g i) z) :=
    hasSum_sum (fun i hi => (hg i hi).hasSum z)
  have h2 : (fun N : ℕ => cc (∑ i ∈ s, g i) N * z ^ N)
      = fun N : ℕ => ∑ i ∈ s, cc (g i) N * z ^ N := by
    funext N
    rw [cc_sum, Finset.sum_mul]
  have h3 : HasSum (fun N : ℕ => cc (∑ i ∈ s, g i) N * z ^ N) (∑ i ∈ s, efun (g i) z) := by
    rw [h2]
    exact h
  exact h3.tsum_eq

/-! ### Products -/

theorem cc_mul (g1 g2 : PowerSeries ℚ) (N : ℕ) :
    cc (g1 * g2) N
      = ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal N, cc g1 kl.1 * cc g2 kl.2 := by
  unfold cc
  rw [PowerSeries.coeff_mul]
  rw [Rat.cast_sum]
  exact Finset.sum_congr rfl (fun kl _ => Rat.cast_mul _ _)

theorem term_mul (g1 g2 : PowerSeries ℚ) (z : ℂ) (N : ℕ) :
    ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal N,
        (cc g1 kl.1 * z ^ kl.1) * (cc g2 kl.2 * z ^ kl.2)
      = cc (g1 * g2) N * z ^ N := by
  rw [cc_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun kl hkl => ?_)
  have h : kl.1 + kl.2 = N := Finset.HasAntidiagonal.mem_antidiagonal.mp hkl
  rw [← h, pow_add]
  ring

theorem AbsConv.mul {g1 g2 : PowerSeries ℚ} (h1 : AbsConv g1) (h2 : AbsConv g2) :
    AbsConv (g1 * g2) := by
  intro z
  have h := summable_norm_sum_mul_antidiagonal_of_summable_norm (h1 z) (h2 z)
  refine h.congr (fun N => ?_)
  rw [term_mul g1 g2 z N]

/-- The function of a product is the product of the functions. -/
theorem efun_mul {g1 g2 : PowerSeries ℚ} (h1 : AbsConv g1) (h2 : AbsConv g2) (z : ℂ) :
    efun (g1 * g2) z = efun g1 z * efun g2 z := by
  have h := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (h1 z) (h2 z)
  have h3 : efun g1 z * efun g2 z = ∑' N : ℕ, cc (g1 * g2) N * z ^ N :=
    h.trans (tsum_congr (fun N => term_mul g1 g2 z N))
  exact h3.symm

/-! ### Polynomials -/

theorem cc_poly (p : Polynomial ℚ) (N : ℕ) :
    cc (p : PowerSeries ℚ) N = ((p.coeff N : ℚ) : ℂ) := by
  unfold cc
  rw [Polynomial.coeff_coe]

theorem poly_term_zero (p : Polynomial ℚ) (z : ℂ) (N : ℕ)
    (hN : N ∉ Finset.range (p.natDegree + 1)) : cc (p : PowerSeries ℚ) N * z ^ N = 0 := by
  have h : p.natDegree < N := by
    rw [Finset.mem_range] at hN
    omega
  rw [cc_poly, Polynomial.coeff_eq_zero_of_natDegree_lt h, Rat.cast_zero, zero_mul]

theorem absConv_poly (p : Polynomial ℚ) : AbsConv (p : PowerSeries ℚ) := by
  intro z
  have h0 : ∀ N ∉ Finset.range (p.natDegree + 1), ‖cc (p : PowerSeries ℚ) N * z ^ N‖ = 0 :=
    fun N hN => by rw [poly_term_zero p z N hN, norm_zero]
  exact summable_of_ne_finset_zero h0

/-- The function of a polynomial is its value. -/
theorem efun_poly (p : Polynomial ℚ) (z : ℂ) :
    efun (p : PowerSeries ℚ) z = Polynomial.eval₂ (algebraMap ℚ ℂ) z p := by
  have h : HasSum (fun N : ℕ => cc (p : PowerSeries ℚ) N * z ^ N)
      (∑ N ∈ Finset.range (p.natDegree + 1), cc (p : PowerSeries ℚ) N * z ^ N) :=
    hasSum_sum_of_ne_finset_zero (fun N hN => poly_term_zero p z N hN)
  have h2 : efun (p : PowerSeries ℚ) z
      = ∑ N ∈ Finset.range (p.natDegree + 1), cc (p : PowerSeries ℚ) N * z ^ N := h.tsum_eq
  rw [h2, Polynomial.eval₂_eq_sum_range]
  refine Finset.sum_congr rfl (fun N _ => ?_)
  rw [cc_poly, eq_ratCast]

theorem coe_X_pow (k : ℕ) :
    ((Polynomial.X ^ k : Polynomial ℚ) : PowerSeries ℚ) = (PowerSeries.X : PowerSeries ℚ) ^ k := by
  rw [Polynomial.coe_pow, Polynomial.coe_X]

/-! ### The differential system, for functions -/

/-- The relation `z^i0 f' = S0 f` between power series, as a relation between functions. -/
theorem efun_system {k : ℕ} (f : Fin k → PowerSeries ℚ) (hf : ∀ l, IsEFunction (f l))
    (S0 : Matrix (Fin k) (Fin k) (Polynomial ℚ)) (i0 : ℕ)
    (hS : ∀ l, (PowerSeries.X : PowerSeries ℚ) ^ i0 * pderiv (f l)
      = ∑ j, (S0 l j : PowerSeries ℚ) * f j)
    (l : Fin k) (z : ℂ) :
    z ^ i0 * efun (pderiv (f l)) z
      = ∑ j, Polynomial.eval₂ (algebraMap ℚ ℂ) z (S0 l j) * efun (f j) z := by
  have h1 : efun ((PowerSeries.X : PowerSeries ℚ) ^ i0 * pderiv (f l)) z
      = z ^ i0 * efun (pderiv (f l)) z := by
    rw [← coe_X_pow, efun_mul (absConv_poly (Polynomial.X ^ i0)) (absConv_pderiv (f l) (hf l)) z,
      efun_poly (Polynomial.X ^ i0) z, Polynomial.eval₂_pow, Polynomial.eval₂_X]
  have h2 : efun (∑ j, (S0 l j : PowerSeries ℚ) * f j) z
      = ∑ j, Polynomial.eval₂ (algebraMap ℚ ℂ) z (S0 l j) * efun (f j) z := by
    refine (efun_sum Finset.univ (fun j => (S0 l j : PowerSeries ℚ) * f j)
      (fun j _ => (absConv_poly (S0 l j)).mul (absConv_of_isEFunction (f j) (hf j))) z).trans ?_
    refine Finset.sum_congr rfl (fun j _ => ?_)
    exact (efun_mul (absConv_poly (S0 l j)) (absConv_of_isEFunction (f j) (hf j)) z).trans
      (by rw [efun_poly (S0 l j) z])
  rw [← h1, hS l, h2]

/-- The vector of functions `(f_l(z))`. -/
def fvec {k : ℕ} (f : Fin k → PowerSeries ℚ) (z : ℂ) : Fin k → ℂ := fun l => efun (f l) z

theorem fvec_one {k : ℕ} (f : Fin k → PowerSeries ℚ) (l : Fin k) :
    fvec f 1 l = ((val1 (f l) : ℝ) : ℂ) :=
  efun_one (f l)

theorem mulVec_eq {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) (v : Fin k → ℂ) (a : Fin k) :
    M.mulVec v a = ∑ b, M a b * v b :=
  rfl

theorem sysMatrix_apply_rat {k : ℕ} (S0 : Matrix (Fin k) (Fin k) (Polynomial ℚ)) (i0 : ℕ) (z : ℂ)
    (l j : Fin k) :
    sysMatrix (S0.map (Polynomial.map (algebraMap ℚ ℂ))) i0 z l j
      = (z ^ i0)⁻¹ * Polynomial.eval₂ (algebraMap ℚ ℂ) z (S0 l j) := by
  unfold sysMatrix
  rw [Matrix.smul_apply, Matrix.map_apply, Matrix.map_apply, Polynomial.eval_map, smul_eq_mul]

theorem sysMatrix_mulVec_fvec {k : ℕ} (f : Fin k → PowerSeries ℚ) (hf : ∀ l, IsEFunction (f l))
    (S0 : Matrix (Fin k) (Fin k) (Polynomial ℚ)) (i0 : ℕ)
    (hS : ∀ l, (PowerSeries.X : PowerSeries ℚ) ^ i0 * pderiv (f l)
      = ∑ j, (S0 l j : PowerSeries ℚ) * f j)
    {z : ℂ} (hz : z ≠ 0) (l : Fin k) :
    (sysMatrix (S0.map (Polynomial.map (algebraMap ℚ ℂ))) i0 z).mulVec (fvec f z) l
      = efun (pderiv (f l)) z := by
  have hz' : z ^ i0 ≠ 0 := pow_ne_zero i0 hz
  have h := efun_system f hf S0 i0 hS l z
  have e0 : (sysMatrix (S0.map (Polynomial.map (algebraMap ℚ ℂ))) i0 z).mulVec (fvec f z) l
      = ∑ j, sysMatrix (S0.map (Polynomial.map (algebraMap ℚ ℂ))) i0 z l j * efun (f j) z :=
    mulVec_eq _ _ _
  have e1 : ∑ j, sysMatrix (S0.map (Polynomial.map (algebraMap ℚ ℂ))) i0 z l j * efun (f j) z
      = (z ^ i0)⁻¹ * ∑ j, Polynomial.eval₂ (algebraMap ℚ ℂ) z (S0 l j) * efun (f j) z := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [sysMatrix_apply_rat, mul_assoc]
  rw [e0, e1, ← h, ← mul_assoc, inv_mul_cancel₀ hz', one_mul]

/-- **The vector `f` is a solution of `Y' = S Y` on the disc.** -/
theorem solvesOn_fvec {k : ℕ} (f : Fin k → PowerSeries ℚ) (hf : ∀ l, IsEFunction (f l))
    (S0 : Matrix (Fin k) (Fin k) (Polynomial ℚ)) (i0 : ℕ)
    (hS : ∀ l, (PowerSeries.X : PowerSeries ℚ) ^ i0 * pderiv (f l)
      = ∑ j, (S0 l j : PowerSeries ℚ) * f j) :
    SolvesOn (S0.map (Polynomial.map (algebraMap ℚ ℂ))) i0 (fvec f) := by
  intro z hz l
  have h := hasDerivAt_efun (f l) (hf l) z
  rw [← sysMatrix_mulVec_fvec f hf S0 i0 hS (ne_zero_of_mem_Disc hz) l] at h
  exact h

/-- **`φ(z) f(z) = f(1)` on the disc**, for a matrix function with `φ' = -φ S`, `φ(1) = 1`. -/
theorem phi_mulVec_fvec {k : ℕ} (f : Fin k → PowerSeries ℚ) (hf : ∀ l, IsEFunction (f l))
    (S0 : Matrix (Fin k) (Fin k) (Polynomial ℚ)) (i0 : ℕ)
    (hS : ∀ l, (PowerSeries.X : PowerSeries ℚ) ^ i0 * pderiv (f l)
      = ∑ j, (S0 l j : PowerSeries ℚ) * f j)
    (φ : ℂ → Matrix (Fin k) (Fin k) ℂ) (h1 : φ 1 = 1)
    (hφ : ∀ z ∈ Disc, ∀ a b, HasDerivAt (fun w => φ w a b)
      (-(φ z * sysMatrix (S0.map (Polynomial.map (algebraMap ℚ ℂ))) i0 z) a b) z)
    {z : ℂ} (hz : z ∈ Disc) :
    (φ z).mulVec (fvec f z) = fvec f 1 := by
  funext a
  have key : ∀ w ∈ Disc, HasDerivAt (fun u => ∑ b, φ u a b * efun (f b) u) 0 w := by
    intro w hw
    have hd : ∀ b ∈ (Finset.univ : Finset (Fin k)),
        HasDerivAt (fun u => φ u a b * efun (f b) u)
          ((-(φ w * sysMatrix (S0.map (Polynomial.map (algebraMap ℚ ℂ))) i0 w) a b) * efun (f b) w
            + φ w a b * efun (pderiv (f b)) w) w :=
      fun b _ => (hφ w hw a b).mul (hasDerivAt_efun (f b) (hf b) w)
    have hs : HasDerivAt (fun u => ∑ b, φ u a b * efun (f b) u)
        (∑ b, ((-(φ w * sysMatrix (S0.map (Polynomial.map (algebraMap ℚ ℂ))) i0 w) a b)
            * efun (f b) w + φ w a b * efun (pderiv (f b)) w)) w :=
      HasDerivAt.fun_sum hd
    have hG : ∀ b, efun (pderiv (f b)) w
        = (sysMatrix (S0.map (Polynomial.map (algebraMap ℚ ℂ))) i0 w).mulVec (fvec f w) b :=
      fun b => (sysMatrix_mulVec_fvec f hf S0 i0 hS (ne_zero_of_mem_Disc hw) b).symm
    have e1 : ∑ b, (-(φ w * sysMatrix (S0.map (Polynomial.map (algebraMap ℚ ℂ))) i0 w) a b)
          * efun (f b) w
        = -((φ w * sysMatrix (S0.map (Polynomial.map (algebraMap ℚ ℂ))) i0 w).mulVec
            (fvec f w) a) := by
      rw [mulVec_eq, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun b _ => neg_mul _ _)
    have e2 : ∑ b, φ w a b * efun (pderiv (f b)) w
        = (φ w).mulVec ((sysMatrix (S0.map (Polynomial.map (algebraMap ℚ ℂ))) i0 w).mulVec
            (fvec f w)) a := by
      rw [mulVec_eq]
      exact Finset.sum_congr rfl (fun b _ => by rw [hG b])
    have hz0 : (∑ b, ((-(φ w * sysMatrix (S0.map (Polynomial.map (algebraMap ℚ ℂ))) i0 w) a b)
            * efun (f b) w + φ w a b * efun (pderiv (f b)) w)) = 0 := by
      rw [Finset.sum_add_distrib, e1, e2, Matrix.mulVec_mulVec]
      ring
    rw [hz0] at hs
    exact hs
  have h := eq_of_hasDerivAt_zero key hz
  have h2 : (φ z).mulVec (fvec f z) a = (φ 1).mulVec (fvec f 1) a := by
    rw [mulVec_eq, mulVec_eq]
    exact h
  rw [h2, h1, Matrix.one_mulVec]

end EFun

end
