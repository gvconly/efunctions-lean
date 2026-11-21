-- Basic facts about the disc |z - 1| < 1, and the algebra of the Nilsson class:
-- sums, products (orders add), and functions z^K h(z) with h analytic at 0.
import Mathlib
import ClaudeLean.EFInputs

noncomputable section

namespace EFun

theorem one_mem_Disc : (1 : ℂ) ∈ Disc := Metric.mem_ball_self one_pos

theorem isOpen_Disc : IsOpen Disc := Metric.isOpen_ball

theorem isPreconnected_Disc : IsPreconnected Disc := Metric.isPreconnected_ball

theorem re_pos_of_mem_Disc {z : ℂ} (hz : z ∈ Disc) : 0 < z.re := by
  have h : dist z 1 < 1 := Metric.mem_ball.mp hz
  rw [Complex.dist_eq] at h
  have h1 : |(z - 1).re| ≤ ‖z - 1‖ := Complex.abs_re_le_norm (z - 1)
  have h2 : (z - 1).re = z.re - 1 := by simp
  have h3 := (abs_lt.mp (lt_of_le_of_lt h1 h)).1
  rw [h2] at h3
  linarith

theorem ne_zero_of_mem_Disc {z : ℂ} (hz : z ∈ Disc) : z ≠ 0 := by
  intro h
  have h1 := re_pos_of_mem_Disc hz
  rw [h] at h1
  simp at h1

theorem mem_slitPlane_of_mem_Disc {z : ℂ} (hz : z ∈ Disc) : z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (re_pos_of_mem_Disc hz))

/-- A function with zero derivative on the disc is constant there. -/
theorem eq_of_hasDerivAt_zero {F : ℂ → ℂ} (h : ∀ z ∈ Disc, HasDerivAt F 0 z) {z : ℂ}
    (hz : z ∈ Disc) : F z = F 1 := by
  have hd : DifferentiableOn ℂ F Disc :=
    fun x hx => (h x hx).differentiableAt.differentiableWithinAt
  have he : Set.EqOn (deriv F) 0 Disc := fun x hx => (h x hx).deriv
  exact isOpen_Disc.is_const_of_deriv_eq_zero isPreconnected_Disc hd he hz one_mem_Disc

/-! ### Algebra of the Nilsson class -/

theorem NilssonGE.add {g1 g2 : ℂ → ℂ} {κ : ℝ} (h1 : NilssonGE g1 κ) (h2 : NilssonGE g2 κ) :
    NilssonGE (fun z => g1 z + g2 z) κ := by
  obtain ⟨k1, t1, ha1, he1, r1, hr1, hs1⟩ := h1
  obtain ⟨k2, t2, ha2, he2, r2, hr2, hs2⟩ := h2
  refine ⟨k1 + k2, Fin.append t1 t2, ?_, ?_, min r1 r2, lt_min hr1 hr2, ?_⟩
  · intro i
    induction i using Fin.addCases with
    | left a => rw [Fin.append_left]; exact ha1 a
    | right b => rw [Fin.append_right]; exact ha2 b
  · intro i
    induction i using Fin.addCases with
    | left a => rw [Fin.append_left]; exact he1 a
    | right b => rw [Fin.append_right]; exact he2 b
  · intro z hz hzr
    show g1 z + g2 z = _
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [hs1 z hz (lt_of_lt_of_le hzr (min_le_left _ _)),
      hs2 z hz (lt_of_lt_of_le hzr (min_le_right _ _))]

theorem NilssonGE.mul {g1 g2 : ℂ → ℂ} {κ1 κ2 : ℝ} (h1 : NilssonGE g1 κ1) (h2 : NilssonGE g2 κ2) :
    NilssonGE (fun z => g1 z * g2 z) (κ1 + κ2) := by
  obtain ⟨k1, t1, ha1, he1, r1, hr1, hs1⟩ := h1
  obtain ⟨k2, t2, ha2, he2, r2, hr2, hs2⟩ := h2
  refine ⟨k1 * k2, fun i =>
    ⟨(t1 (finProdFinEquiv.symm i).1).e + (t2 (finProdFinEquiv.symm i).2).e,
     (t1 (finProdFinEquiv.symm i).1).j + (t2 (finProdFinEquiv.symm i).2).j,
     fun z => (t1 (finProdFinEquiv.symm i).1).h z * (t2 (finProdFinEquiv.symm i).2).h z⟩,
    ?_, ?_, min r1 r2, lt_min hr1 hr2, ?_⟩
  · intro i
    show AnalyticAt ℂ (fun z => (t1 (finProdFinEquiv.symm i).1).h z *
      (t2 (finProdFinEquiv.symm i).2).h z) 0
    exact (ha1 (finProdFinEquiv.symm i).1).fun_mul (ha2 (finProdFinEquiv.symm i).2)
  · intro i
    show κ1 + κ2 ≤ ((t1 (finProdFinEquiv.symm i).1).e + (t2 (finProdFinEquiv.symm i).2).e).re
    rw [Complex.add_re]
    exact add_le_add (he1 _) (he2 _)
  · intro z hz hzr
    have hz0 : z ≠ 0 := ne_zero_of_mem_Disc hz
    show g1 z * g2 z = _
    rw [hs1 z hz (lt_of_lt_of_le hzr (min_le_left _ _)),
      hs2 z hz (lt_of_lt_of_le hzr (min_le_right _ _)), Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hR := Equiv.sum_comp (finProdFinEquiv (m := k1) (n := k2)).symm
      (fun p : Fin k1 × Fin k2 => NilssonTerm.eval
        ⟨(t1 p.1).e + (t2 p.2).e, (t1 p.1).j + (t2 p.2).j,
          fun z => (t1 p.1).h z * (t2 p.2).h z⟩ z)
    refine Eq.trans ?_ hR.symm
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    show (z ^ (t1 a).e * Complex.log z ^ (t1 a).j * (t1 a).h z) *
        (z ^ (t2 b).e * Complex.log z ^ (t2 b).j * (t2 b).h z) =
      z ^ ((t1 a).e + (t2 b).e) * Complex.log z ^ ((t1 a).j + (t2 b).j) *
        ((t1 a).h z * (t2 b).h z)
    rw [Complex.cpow_add _ _ hz0, pow_add]
    ring

/-- `z^K h(z)` with `h` analytic at `0` has order at least `K`. -/
theorem nilssonGE_pow_mul (K : ℕ) {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) :
    NilssonGE (fun z => z ^ K * h z) (K : ℝ) := by
  refine ⟨1, fun _ => ⟨(K : ℂ), 0, h⟩, fun _ => hh, fun _ => ?_, 1, one_pos, ?_⟩
  · show (K : ℝ) ≤ ((K : ℂ)).re
    exact le_of_eq (Complex.natCast_re K).symm
  · intro z _ _
    rw [Fin.sum_univ_one]
    show z ^ K * h z = z ^ (K : ℂ) * Complex.log z ^ 0 * h z
    rw [Complex.cpow_natCast, pow_zero, mul_one]

/-- A function analytic at `0` has order at least `0`. -/
theorem nilssonGE_of_analyticAt {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) : NilssonGE h 0 := by
  refine ⟨1, fun _ => ⟨0, 0, h⟩, fun _ => hh, fun _ => ?_, 1, one_pos, ?_⟩
  · show (0 : ℝ) ≤ ((0 : ℂ)).re
    simp
  · intro z _ _
    rw [Fin.sum_univ_one]
    show h z = z ^ (0 : ℂ) * Complex.log z ^ 0 * h z
    rw [Complex.cpow_zero, pow_zero, mul_one, one_mul]

end EFun

end
