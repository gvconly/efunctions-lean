-- An E-function as an entire function: efun g z = ∑ [z^N]g · z^N.
-- Convergence for every z, the derivative (= the function of the derived series), the value at 1.
import Mathlib
import ClaudeLean.EFDisc

noncomputable section

namespace EFun

/-- The `N`-th coefficient of `g`, as a complex number. -/
def cc (g : PowerSeries ℚ) (N : ℕ) : ℂ := ((PowerSeries.coeff N g : ℚ) : ℂ)

/-- The function defined by a power series with rational coefficients. -/
def efun (g : PowerSeries ℚ) (z : ℂ) : ℂ := ∑' N : ℕ, cc g N * z ^ N

/-- The terms of the derived series, before the shift of the index. -/
def dterm (g : PowerSeries ℚ) (y : ℂ) (N : ℕ) : ℂ := cc g N * ((N : ℂ) * y ^ (N - 1))

/-- The summable bound for the derived series on the disc `|w| < ‖y‖ + 1`. -/
def ubound (C : ℕ) (y : ℂ) (N : ℕ) : ℝ :=
  (C : ℝ) * (C : ℝ) * (((C : ℝ) * (‖y‖ + 1)) ^ (N - 1) / ((N - 1).factorial : ℝ))

theorem norm_ratCast_complex (q : ℚ) : ‖((q : ℚ) : ℂ)‖ = |((q : ℚ) : ℝ)| := by
  rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]

theorem abs_coeff_le (g : PowerSeries ℚ) (C : ℕ) (hC : ∀ N : ℕ, |ecoeff g N| ≤ (C : ℚ) ^ (N + 1))
    (N : ℕ) : |((PowerSeries.coeff N g : ℚ) : ℝ)| ≤ (C : ℝ) * ((C : ℝ) ^ N / (N.factorial : ℝ)) := by
  have hN : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast N.factorial_pos
  have h1 : |((ecoeff g N : ℚ) : ℝ)| ≤ (C : ℝ) ^ (N + 1) := by exact_mod_cast hC N
  have h3 : ((PowerSeries.coeff N g : ℚ) : ℝ) = ((ecoeff g N : ℚ) : ℝ) / (N.factorial : ℝ) := by
    rw [eq_div_iff hN.ne']
    unfold ecoeff
    push_cast
    ring
  rw [h3, abs_div, abs_of_pos hN, div_le_iff₀ hN]
  calc |((ecoeff g N : ℚ) : ℝ)| ≤ (C : ℝ) ^ (N + 1) := h1
    _ = (C : ℝ) * ((C : ℝ) ^ N / (N.factorial : ℝ)) * (N.factorial : ℝ) := by
        rw [mul_assoc, div_mul_cancel₀ _ hN.ne', pow_succ, mul_comm]

theorem norm_cc_le (g : PowerSeries ℚ) (C : ℕ) (hC : ∀ N : ℕ, |ecoeff g N| ≤ (C : ℚ) ^ (N + 1))
    (N : ℕ) : ‖cc g N‖ ≤ (C : ℝ) * ((C : ℝ) ^ N / (N.factorial : ℝ)) := by
  unfold cc
  rw [norm_ratCast_complex]
  exact abs_coeff_le g C hC N

theorem norm_term_le (g : PowerSeries ℚ) (C : ℕ) (hC : ∀ N : ℕ, |ecoeff g N| ≤ (C : ℚ) ^ (N + 1))
    (z : ℂ) (N : ℕ) :
    ‖cc g N * z ^ N‖ ≤ (C : ℝ) * (((C : ℝ) * ‖z‖) ^ N / (N.factorial : ℝ)) := by
  rw [norm_mul, norm_pow]
  have h := norm_cc_le g C hC N
  have hz : 0 ≤ ‖z‖ ^ N := by positivity
  calc ‖cc g N‖ * ‖z‖ ^ N ≤ ((C : ℝ) * ((C : ℝ) ^ N / (N.factorial : ℝ))) * ‖z‖ ^ N :=
        mul_le_mul_of_nonneg_right h hz
    _ = (C : ℝ) * (((C : ℝ) * ‖z‖) ^ N / (N.factorial : ℝ)) := by
        rw [mul_pow]
        ring

/-- The series of an E-function converges at every point. -/
theorem summable_efun_terms (g : PowerSeries ℚ) (hg : IsEFunction g) (z : ℂ) :
    Summable fun N : ℕ => cc g N * z ^ N := by
  obtain ⟨C, hC⟩ := hg.growth
  have hs : Summable fun N : ℕ => (C : ℝ) * (((C : ℝ) * ‖z‖) ^ N / (N.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial ((C : ℝ) * ‖z‖)).mul_left _
  exact Summable.of_norm_bounded hs (norm_term_le g C hC z)

theorem summable_ubound (C : ℕ) (y : ℂ) : Summable (ubound C y) := by
  have hv : Summable fun n : ℕ =>
      (C : ℝ) * (C : ℝ) * (((C : ℝ) * (‖y‖ + 1)) ^ n / (n.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial ((C : ℝ) * (‖y‖ + 1))).mul_left _
  rw [← summable_nat_add_iff 1]
  refine hv.congr (fun n => ?_)
  unfold ubound
  rw [Nat.add_sub_cancel]

/-- The bound for the terms of the derived series on the disc `|w| < ‖y‖ + 1`. -/
theorem norm_dterm_le (g : PowerSeries ℚ) (C : ℕ) (hC : ∀ N : ℕ, |ecoeff g N| ≤ (C : ℚ) ^ (N + 1))
    (y : ℂ) (N : ℕ) (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) (‖y‖ + 1)) :
    ‖dterm g w N‖ ≤ ubound C y N := by
  have hwR : ‖w‖ ≤ ‖y‖ + 1 := le_of_lt (mem_ball_zero_iff.mp hw)
  cases N with
  | zero =>
    have h0 : dterm g w 0 = 0 := by
      unfold dterm
      simp
    rw [h0, norm_zero]
    unfold ubound
    positivity
  | succ n =>
    have hc := norm_cc_le g C hC (n + 1)
    have hn1 : (0 : ℝ) < ((n : ℝ) + 1) := by positivity
    have hnf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
    have hn1' : ((n : ℝ) + 1) ≠ 0 := hn1.ne'
    have hnf' : (n.factorial : ℝ) ≠ 0 := hnf.ne'
    have hpow : ‖w‖ ^ n ≤ (‖y‖ + 1) ^ n := pow_le_pow_left₀ (norm_nonneg w) hwR n
    have e1 : ‖dterm g w (n + 1)‖ = ‖cc g (n + 1)‖ * (((n : ℝ) + 1) * ‖w‖ ^ n) := by
      unfold dterm
      rw [Nat.add_sub_cancel, norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Nat.cast_add_one]
    have e2 : ubound C y (n + 1) =
        ((C : ℝ) * ((C : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ))) * (((n : ℝ) + 1) * (‖y‖ + 1) ^ n) := by
      unfold ubound
      rw [Nat.add_sub_cancel, Nat.factorial_succ, mul_pow]
      push_cast
      field_simp
      ring
    rw [e1, e2]
    exact mul_le_mul hc (mul_le_mul_of_nonneg_left hpow hn1.le) (by positivity) (by positivity)

theorem summable_dterm (g : PowerSeries ℚ) (hg : IsEFunction g) (y : ℂ) :
    Summable (dterm g y) := by
  obtain ⟨C, hC⟩ := hg.growth
  have hy : y ∈ Metric.ball (0 : ℂ) (‖y‖ + 1) := by
    rw [mem_ball_zero_iff]
    linarith
  exact Summable.of_norm_bounded (summable_ubound C y) (fun N => norm_dterm_le g C hC y N y hy)

/-- Termwise differentiation. -/
theorem hasDerivAt_efun_aux (g : PowerSeries ℚ) (hg : IsEFunction g) (y : ℂ) :
    HasDerivAt (efun g) (∑' N : ℕ, dterm g y N) y := by
  obtain ⟨C, hC⟩ := hg.growth
  have hy : y ∈ Metric.ball (0 : ℂ) (‖y‖ + 1) := by
    rw [mem_ball_zero_iff]
    linarith
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (‖y‖ + 1) := Metric.mem_ball_self (by positivity)
  have key := hasDerivAt_tsum_of_isPreconnected (g := fun (N : ℕ) (w : ℂ) => cc g N * w ^ N)
    (g' := fun (N : ℕ) (w : ℂ) => dterm g w N) (u := ubound C y)
    (summable_ubound C y) Metric.isOpen_ball Metric.isPreconnected_ball
    (fun N w _ => (hasDerivAt_pow N w).const_mul (cc g N))
    (fun N w hw => norm_dterm_le g C hC y N w hw) h0 (summable_efun_terms g hg 0) hy
  exact key

theorem cc_pderiv (g : PowerSeries ℚ) (N : ℕ) :
    cc (pderiv g) N = ((N : ℂ) + 1) * cc g (N + 1) := by
  unfold cc
  rw [coeff_pderiv]
  push_cast
  ring

theorem dterm_succ (g : PowerSeries ℚ) (y : ℂ) (N : ℕ) :
    dterm g y (N + 1) = cc (pderiv g) N * y ^ N := by
  unfold dterm
  rw [cc_pderiv, Nat.add_sub_cancel]
  push_cast
  ring

theorem dterm_zero (g : PowerSeries ℚ) (y : ℂ) : dterm g y 0 = 0 := by
  unfold dterm
  simp

/-- The derived series, summed, is the function of the derivative of the power series. -/
theorem tsum_dterm (g : PowerSeries ℚ) (hg : IsEFunction g) (y : ℂ) :
    ∑' N : ℕ, dterm g y N = efun (pderiv g) y := by
  have hs : Summable fun n : ℕ => dterm g y (n + 1) :=
    (summable_nat_add_iff 1).mpr (summable_dterm g hg y)
  have h1 := (hasSum_nat_add_iff (f := dterm g y) 1).mp hs.hasSum
  rw [Finset.sum_range_one, dterm_zero, add_zero] at h1
  rw [h1.tsum_eq]
  unfold efun
  exact tsum_congr (fun N => dterm_succ g y N)

/-- **The derivative of an E-function** is the function of the derived series. -/
theorem hasDerivAt_efun (g : PowerSeries ℚ) (hg : IsEFunction g) (y : ℂ) :
    HasDerivAt (efun g) (efun (pderiv g) y) y := by
  have h := hasDerivAt_efun_aux g hg y
  rw [tsum_dterm g hg y] at h
  exact h

theorem differentiable_efun (g : PowerSeries ℚ) (hg : IsEFunction g) : Differentiable ℂ (efun g) :=
  fun y => (hasDerivAt_efun g hg y).differentiableAt

theorem analyticAt_efun (g : PowerSeries ℚ) (hg : IsEFunction g) (z : ℂ) :
    AnalyticAt ℂ (efun g) z :=
  (differentiable_efun g hg).analyticAt z

/-- The value at `1` of the function is the real number `val1 g`. -/
theorem efun_one (g : PowerSeries ℚ) : efun g 1 = ((val1 g : ℝ) : ℂ) := by
  unfold efun val1
  rw [Complex.ofReal_tsum]
  refine tsum_congr (fun N => ?_)
  unfold cc
  rw [one_pow, mul_one, Complex.ofReal_ratCast]

end EFun

end
