-- Orders at 0 and non-vanishing near 1.
--   NilssonGE.congr_near : the Nilsson class only depends on the function near 0 in the disc;
--   nilsson_common : a common order for finitely many Nilsson functions;
--   exists_order_zero : for an entire function d with d(1) ≠ 0, 1/d has order ≥ -a at 0 (a ∈ ℕ),
--                       and d ≠ 0 in the disc near 0;
--   shiftS, efun_shift, nilssonGE_efun_of_coeff_zero : a series with coefficient growth whose first K
--                       coefficients vanish defines a function of order ≥ K at 0;
--   exists_ball_ne_zero : d ≠ 0 on a closed ball |z - 1| ≤ ρ, 0 < ρ < 1.
import Mathlib
import ClaudeLean.EFSys
import ClaudeLean.EFMatFun

set_option linter.deprecated false

noncomputable section

namespace EFun

theorem NilssonGE.congr_near {g1 g2 : ℂ → ℂ} {κ : ℝ} (h : NilssonGE g1 κ) (r0 : ℝ)
    (hr0 : 0 < r0) (heq : ∀ z ∈ Disc, ‖z‖ < r0 → g2 z = g1 z) : NilssonGE g2 κ := by
  obtain ⟨k, t, ha, he, r, hr, hs⟩ := h
  exact ⟨k, t, ha, he, min r r0, lt_min hr hr0, fun z hz hzr =>
    (heq z hz (lt_of_lt_of_le hzr (min_le_right _ _))).trans
      (hs z hz (lt_of_lt_of_le hzr (min_le_left _ _)))⟩

theorem nilsson_common {ι : Type*} [Fintype ι] (g : ι → ℂ → ℂ)
    (h : ∀ i, ∃ κ : ℝ, NilssonGE (g i) κ) : ∃ κ : ℝ, ∀ i, NilssonGE (g i) κ := by
  choose κf hκf using h
  refine ⟨-(∑ i, |κf i|), fun i => (hκf i).mono ?_⟩
  have h1 : |κf i| ≤ ∑ i, |κf i| :=
    Finset.single_le_sum (f := fun i => |κf i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  have h2 : -|κf i| ≤ κf i := (abs_le.mp (le_refl |κf i|)).1
  linarith

theorem mem_Disc_of_norm_sub_le {z : ℂ} {ρ : ℝ} (hρ : ρ < 1) (h : ‖z - 1‖ ≤ ρ) : z ∈ Disc := by
  have h1 : dist z 1 < 1 := by
    rw [Complex.dist_eq]
    exact lt_of_le_of_lt h hρ
  exact Metric.mem_ball.mpr h1

/-! ### The order at `0` of an entire function -/

theorem exists_order_zero (d : ℂ → ℂ) (hd : Differentiable ℂ d) (h1 : d 1 ≠ 0) :
    ∃ a : ℕ, NilssonGE (fun z => (d z)⁻¹) (-(a : ℝ)) ∧
      ∃ r : ℝ, 0 < r ∧ ∀ z ∈ Disc, ‖z‖ < r → d z ≠ 0 := by
  have han : AnalyticOnNhd ℂ d Set.univ := hd.differentiableOn.analyticOnNhd isOpen_univ
  have han0 : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ)) Set.univ :=
    (differentiable_const (0 : ℂ)).differentiableOn.analyticOnNhd isOpen_univ
  have ha0 : AnalyticAt ℂ d 0 := han 0 (Set.mem_univ 0)
  have hnz : ¬ ∀ᶠ z in nhds (0 : ℂ), d z = 0 := by
    intro hev
    have h : Set.EqOn d (fun _ : ℂ => (0 : ℂ)) Set.univ :=
      han.eqOn_of_preconnected_of_eventuallyEq han0 isPreconnected_univ (Set.mem_univ 0) hev
    exact h1 (h (Set.mem_univ 1))
  obtain ⟨a, g, hg, hg0, hev⟩ := (ha0.exists_eventuallyEq_pow_smul_nonzero_iff).mpr hnz
  have hgc : ∀ᶠ z in nhds (0 : ℂ), g z ≠ 0 := hg.continuousAt.eventually_ne hg0
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hev.and hgc)
  have hfac : ∀ z : ℂ, ‖z‖ < r → d z = z ^ a * g z ∧ g z ≠ 0 := by
    intro z hz
    have hz' : dist z 0 < r := by
      rw [dist_zero_right]
      exact hz
    have h := hball hz'
    have h2 : d z = (z - 0) ^ a • g z := h.1
    rw [sub_zero, smul_eq_mul] at h2
    exact ⟨h2, h.2⟩
  have hinv : AnalyticAt ℂ (fun z => (g z)⁻¹) 0 := hg.inv hg0
  refine ⟨a, ?_, r, hr, fun z hz hzr => ?_⟩
  · refine ⟨1, fun _ => ⟨-(a : ℂ), 0, fun z => (g z)⁻¹⟩, fun _ => hinv, fun _ => ?_, r, hr, ?_⟩
    · show -(a : ℝ) ≤ (-(a : ℂ)).re
      exact le_of_eq (by rw [Complex.neg_re, Complex.natCast_re])
    · intro z hz hzr
      obtain ⟨h2, _⟩ := hfac z hzr
      rw [Fin.sum_univ_one]
      show (d z)⁻¹ = z ^ (-(a : ℂ)) * Complex.log z ^ 0 * (g z)⁻¹
      rw [h2, Complex.cpow_neg, Complex.cpow_natCast, pow_zero, mul_one, mul_inv]
  · obtain ⟨h2, h3⟩ := hfac z hzr
    rw [h2]
    exact mul_ne_zero (pow_ne_zero a (ne_zero_of_mem_Disc hz)) h3

/-! ### Series whose first coefficients vanish -/

/-- The series `∑ a_{N+K} z^N`. -/
def shiftS (K : ℕ) (g : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun N => PowerSeries.coeff (N + K) g

theorem cc_shiftS (K : ℕ) (g : PowerSeries ℚ) (N : ℕ) : cc (shiftS K g) N = cc g (N + K) := by
  unfold cc shiftS
  rw [PowerSeries.coeff_mk]

theorem egrow_shiftS (K : ℕ) {g : PowerSeries ℚ} (h : EGrow g) : EGrow (shiftS K g) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨(C + 1) ^ (K + 1), fun N => ?_⟩
  have h1 : |ecoeff (shiftS K g) N| ≤ |ecoeff g (N + K)| := by
    unfold ecoeff shiftS
    rw [PowerSeries.coeff_mk, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.factorial_le (Nat.le_add_right N K)) (abs_nonneg _)
  have hCC : (C : ℚ) ≤ ((C + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.le_succ C
  have h1C : (1 : ℚ) ≤ ((C + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.le_add_left 1 C
  have h2 : (C : ℚ) ^ (N + K + 1) ≤ ((C + 1 : ℕ) : ℚ) ^ (N + K + 1) :=
    pow_le_pow_left₀ (Nat.cast_nonneg C) hCC (N + K + 1)
  have hexp : N + K + 1 ≤ (K + 1) * (N + 1) := by
    have e : (K + 1) * (N + 1) = K * N + (N + K + 1) := by ring
    rw [e]
    exact Nat.le_add_left _ _
  have h3 : ((C + 1 : ℕ) : ℚ) ^ (N + K + 1) ≤ ((C + 1 : ℕ) : ℚ) ^ ((K + 1) * (N + 1)) :=
    pow_le_pow_right₀ h1C hexp
  have h4 : ((C + 1 : ℕ) : ℚ) ^ ((K + 1) * (N + 1))
      = (((C + 1) ^ (K + 1) : ℕ) : ℚ) ^ (N + 1) := by
    rw [pow_mul, Nat.cast_pow]
  exact h1.trans ((hC (N + K)).trans (h2.trans (h3.trans (le_of_eq h4))))

theorem efun_shift {g : PowerSeries ℚ} (hg : EGrow g) (K : ℕ)
    (hK : ∀ N : ℕ, N < K → PowerSeries.coeff N g = 0) (z : ℂ) :
    efun g z = z ^ K * efun (shiftS K g) z := by
  have hsumf : Summable fun n : ℕ => cc g n * z ^ n := ((absConv_of_grow hg) z).of_norm
  have h0 : ∑ i ∈ Finset.range K, cc g i * z ^ i = 0 :=
    Finset.sum_eq_zero (fun i hi => by
      have hi' : i < K := Finset.mem_range.mp hi
      have hc : cc g i = 0 := by
        unfold cc
        rw [hK i hi', Rat.cast_zero]
      rw [hc, zero_mul])
  have hsplit : ∑ i ∈ Finset.range K, cc g i * z ^ i
      + ∑' i : ℕ, cc g (i + K) * z ^ (i + K) = ∑' i : ℕ, cc g i * z ^ i :=
    Summable.sum_add_tsum_nat_add K hsumf
  rw [h0, zero_add] at hsplit
  have hefun : efun g z = ∑' i : ℕ, cc g (i + K) * z ^ (i + K) := hsplit.symm
  have hs2 : Summable fun i : ℕ => cc (shiftS K g) i * z ^ i :=
    ((absConv_of_grow (egrow_shiftS K hg)) z).of_norm
  have h3 : ∑' i : ℕ, z ^ K * (cc (shiftS K g) i * z ^ i)
      = z ^ K * ∑' i : ℕ, cc (shiftS K g) i * z ^ i :=
    Summable.tsum_mul_left _ hs2
  have h4 : ∑' i : ℕ, cc g (i + K) * z ^ (i + K)
      = ∑' i : ℕ, z ^ K * (cc (shiftS K g) i * z ^ i) :=
    tsum_congr (fun i => by
      rw [cc_shiftS, pow_add]
      ring)
  show efun g z = z ^ K * ∑' i : ℕ, cc (shiftS K g) i * z ^ i
  exact hefun.trans (h4.trans h3)

/-- A series with coefficient growth whose first `K` coefficients vanish: order at least `K`. -/
theorem nilssonGE_efun_of_coeff_zero {g : PowerSeries ℚ} (hg : EGrow g) (K : ℕ)
    (hK : ∀ N : ℕ, N < K → PowerSeries.coeff N g = 0) : NilssonGE (efun g) (K : ℝ) := by
  have hd : Differentiable ℂ (efun (shiftS K g)) :=
    differentiable_efun_of_grow (egrow_shiftS K hg)
  have ha : AnalyticAt ℂ (efun (shiftS K g)) 0 :=
    (hd.differentiableOn.analyticOnNhd isOpen_univ) 0 (Set.mem_univ 0)
  exact (nilssonGE_pow_mul K ha).congr (fun z _ => efun_shift hg K hK z)

/-! ### Near `1` -/

theorem exists_ball_ne_zero (d : ℂ → ℂ) (hd : Differentiable ℂ d) (h1 : d 1 ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ z : ℂ, ‖z - 1‖ ≤ ρ → d z ≠ 0 := by
  have hev : ∀ᶠ z in nhds (1 : ℂ), d z ≠ 0 := (hd 1).continuousAt.eventually_ne h1
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hmin0 : 0 < min (ε / 2) (1 / 2) := lt_min (half_pos hε) (by norm_num)
  have hmin1 : min (ε / 2) (1 / 2) < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine ⟨min (ε / 2) (1 / 2), hmin0, hmin1, fun z hz => ?_⟩
  have hz' : dist z 1 < ε := by
    rw [Complex.dist_eq]
    exact lt_of_le_of_lt (hz.trans (min_le_left _ _)) (half_lt_self hε)
  exact hball hz'

end EFun

end
