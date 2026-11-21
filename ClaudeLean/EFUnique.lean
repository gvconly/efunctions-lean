-- Uniqueness for the linear system Y' = A Y on the disc |z - 1| < 1:
-- a solution with Y(1) = 0 vanishes; two solutions with the same value at 1 coincide.
-- (Gronwall's inequality along the segment from 1 to z.)
import Mathlib
import ClaudeLean.EFDisc

noncomputable section

namespace EFun

/-- The segment from `1` to `z`. -/
def seg (z : ℂ) (t : ℝ) : ℂ := 1 + (t : ℂ) * (z - 1)

theorem seg_zero (z : ℂ) : seg z 0 = 1 := by
  unfold seg
  simp

theorem seg_one (z : ℂ) : seg z 1 = z := by
  unfold seg
  simp

theorem continuous_seg (z : ℂ) : Continuous (seg z) := by
  show Continuous (fun t : ℝ => (1 : ℂ) + (t : ℂ) * (z - 1))
  fun_prop

theorem hasDerivAt_seg (z : ℂ) (t : ℝ) : HasDerivAt (seg z) (z - 1) t := by
  show HasDerivAt (fun s : ℝ => (1 : ℂ) + (s : ℂ) * (z - 1)) (z - 1) t
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) ((1 : ℝ) : ℂ) t := (hasDerivAt_id t).ofReal_comp
  have h2 := (h1.mul_const (z - 1)).const_add (1 : ℂ)
  have e : ((1 : ℝ) : ℂ) * (z - 1) = z - 1 := by
    rw [Complex.ofReal_one, one_mul]
  exact h2.congr_deriv e

theorem seg_mem_Disc {z : ℂ} (hz : z ∈ Disc) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    seg z t ∈ Disc := by
  have hz' : dist z 1 < 1 := Metric.mem_ball.mp hz
  rw [Complex.dist_eq] at hz'
  refine Metric.mem_ball.mpr ?_
  rw [Complex.dist_eq]
  have h : seg z t - 1 = (t : ℂ) * (z - 1) := by
    unfold seg
    ring
  rw [h, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  calc t * ‖z - 1‖ ≤ 1 * ‖z - 1‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
    _ = ‖z - 1‖ := one_mul _
    _ < 1 := hz'

theorem sysMatrix_apply {q : ℕ} (A0 : Matrix (Fin q) (Fin q) (Polynomial ℂ)) (i0 : ℕ) (w : ℂ)
    (i j : Fin q) : sysMatrix A0 i0 w i j = (w ^ i0)⁻¹ * (A0 i j).eval w := by
  unfold sysMatrix
  rw [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]

theorem norm_entry_le {q : ℕ} (F : Fin q → Fin q → ℂ) (i j : Fin q) : ‖F i j‖ ≤ ‖F‖ :=
  (norm_le_pi_norm (F i) j).trans (norm_le_pi_norm F i)

/-- The entries of the matrix of the system are bounded on the segment. -/
theorem exists_bound_seg {q : ℕ} (A0 : Matrix (Fin q) (Fin q) (Polynomial ℂ)) (i0 : ℕ) {z : ℂ}
    (hz : z ∈ Disc) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j : Fin q,
      ‖sysMatrix A0 i0 (seg z t) i j‖ ≤ C := by
  have hseg : Continuous (seg z) := continuous_seg z
  have hcont : ContinuousOn (fun (t : ℝ) (i j : Fin q) => sysMatrix A0 i0 (seg z t) i j)
      (Set.Icc (0 : ℝ) 1) := by
    refine continuousOn_pi.mpr (fun i => continuousOn_pi.mpr (fun j => ?_))
    have e : (fun t : ℝ => sysMatrix A0 i0 (seg z t) i j)
        = fun t : ℝ => ((seg z t) ^ i0)⁻¹ * (A0 i j).eval (seg z t) := by
      funext t
      rw [sysMatrix_apply]
    have hp : Continuous (fun t : ℝ => (A0 i j).eval (seg z t)) :=
      (Polynomial.continuous (A0 i j)).comp hseg
    have hinv : ContinuousOn (fun t : ℝ => ((seg z t) ^ i0)⁻¹) (Set.Icc (0 : ℝ) 1) :=
      (hseg.pow i0).continuousOn.inv₀
        (fun t ht => pow_ne_zero i0 (ne_zero_of_mem_Disc (seg_mem_Disc hz ht)))
    show ContinuousOn (fun t : ℝ => sysMatrix A0 i0 (seg z t) i j) (Set.Icc (0 : ℝ) 1)
    rw [e]
    exact hinv.mul hp.continuousOn
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hcont
  have h00 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_refl 0, zero_le_one⟩
  refine ⟨C, (norm_nonneg _).trans (hC 0 h00), fun t ht i j => ?_⟩
  exact (norm_entry_le (fun i j : Fin q => sysMatrix A0 i0 (seg z t) i j) i j).trans (hC t ht)

theorem mulVec_apply_sum {q : ℕ} (M : Matrix (Fin q) (Fin q) ℂ) (v : Fin q → ℂ) (a : Fin q) :
    M.mulVec v a = ∑ b, M a b * v b :=
  rfl

theorem norm_mulVec_le {q : ℕ} (M : Matrix (Fin q) (Fin q) ℂ) (C : ℝ) (hC0 : 0 ≤ C)
    (hM : ∀ i j, ‖M i j‖ ≤ C) (x : Fin q → ℂ) : ‖M.mulVec x‖ ≤ (q : ℝ) * C * ‖x‖ := by
  have h0 : 0 ≤ (q : ℝ) * C * ‖x‖ :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg q) hC0) (norm_nonneg x)
  refine (pi_norm_le_iff_of_nonneg h0).mpr (fun i => ?_)
  rw [mulVec_apply_sum]
  calc ‖∑ j, M i j * x j‖ ≤ ∑ j, ‖M i j * x j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin q, C * ‖x‖ := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        rw [norm_mul]
        exact mul_le_mul (hM i j) (norm_le_pi_norm x j) (norm_nonneg _) hC0
    _ = (q : ℝ) * C * ‖x‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

theorem lipschitz_aux {q : ℕ} (M : Matrix (Fin q) (Fin q) ℂ) (C : ℝ) (hC0 : 0 ≤ C)
    (hM : ∀ i j, ‖M i j‖ ≤ C) (a : ℂ) (K : NNReal) (hK : (K : ℝ) = ‖a‖ * ((q : ℝ) * C)) :
    LipschitzOnWith K (fun x : Fin q → ℂ => a • M.mulVec x) Set.univ := by
  refine lipschitzOnWith_iff_norm_sub_le.mpr ?_
  intro x _ y _
  have e : a • M.mulVec x - a • M.mulVec y = a • M.mulVec (x - y) := by
    rw [Matrix.mulVec_sub, smul_sub]
  have h := norm_mulVec_le M C hC0 hM (x - y)
  rw [hK]
  show ‖a • M.mulVec x - a • M.mulVec y‖ ≤ ‖a‖ * ((q : ℝ) * C) * ‖x - y‖
  rw [e, norm_smul]
  calc ‖a‖ * ‖M.mulVec (x - y)‖ ≤ ‖a‖ * ((q : ℝ) * C * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left h (norm_nonneg a)
    _ = ‖a‖ * ((q : ℝ) * C) * ‖x - y‖ := by ring

/-- The derivative of a solution along the segment. -/
theorem hasDerivAt_along_seg {q : ℕ} (A0 : Matrix (Fin q) (Fin q) (Polynomial ℂ)) (i0 : ℕ)
    (Y : ℂ → Fin q → ℂ) (hY : SolvesOn A0 i0 Y) {z : ℂ} (hz : z ∈ Disc) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ => Y (seg z s))
      ((z - 1) • (sysMatrix A0 i0 (seg z t)).mulVec (Y (seg z t))) t := by
  refine hasDerivAt_pi.mpr (fun i => ?_)
  have h1 := hY (seg z t) (seg_mem_Disc hz ht) i
  have h2 := HasDerivAt.scomp t h1 (hasDerivAt_seg z t)
  exact h2

/-- **Uniqueness**: a solution of `Y' = A Y` on the disc which vanishes at `1` vanishes. -/
theorem solvesOn_eq_zero {q : ℕ} (A0 : Matrix (Fin q) (Fin q) (Polynomial ℂ)) (i0 : ℕ)
    (Y : ℂ → Fin q → ℂ) (hY : SolvesOn A0 i0 Y) (h1 : Y 1 = 0) {z : ℂ} (hz : z ∈ Disc) :
    Y z = 0 := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_seg A0 i0 hz
  have hK0 : 0 ≤ ‖z - 1‖ * ((q : ℝ) * C) :=
    mul_nonneg (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg q) hC0)
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => Y (seg z s))
      ((z - 1) • (sysMatrix A0 i0 (seg z t)).mulVec (Y (seg z t))) t :=
    fun t ht => hasDerivAt_along_seg A0 i0 Y hY hz ht
  have hv0 : ∀ t : ℝ, (z - 1) • (sysMatrix A0 i0 (seg z t)).mulVec (0 : Fin q → ℂ) = 0 :=
    fun t => by rw [Matrix.mulVec_zero, smul_zero]
  have ha : Y (seg z 0) = 0 := by
    rw [seg_zero]
    exact h1
  obtain ⟨K, hK⟩ : ∃ K : NNReal, (K : ℝ) = ‖z - 1‖ * ((q : ℝ) * C) := ⟨⟨_, hK0⟩, rfl⟩
  have key := ODE_solution_unique_of_mem_Icc_right
    (v := fun (t : ℝ) (x : Fin q → ℂ) => (z - 1) • (sysMatrix A0 i0 (seg z t)).mulVec x)
    (s := fun _ => Set.univ) (K := K)
    (f := fun s : ℝ => Y (seg z s)) (g := fun _ => (0 : Fin q → ℂ)) (a := 0) (b := 1)
    (fun t ht => lipschitz_aux (sysMatrix A0 i0 (seg z t)) C hC0
      (fun i j => hC t ⟨ht.1, ht.2.le⟩ i j) (z - 1) K hK)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (fun _ _ => Set.mem_univ _)
    continuousOn_const
    (fun t _ => ((hasDerivAt_const t (0 : Fin q → ℂ)).congr_deriv (hv0 t).symm).hasDerivWithinAt)
    (fun _ _ => Set.mem_univ _)
    ha
  have h11 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl 1⟩
  have h : Y (seg z 1) = 0 := key h11
  rw [seg_one] at h
  exact h

theorem SolvesOn.sub {q : ℕ} {A0 : Matrix (Fin q) (Fin q) (Polynomial ℂ)} {i0 : ℕ}
    {Y1 Y2 : ℂ → Fin q → ℂ} (h1 : SolvesOn A0 i0 Y1) (h2 : SolvesOn A0 i0 Y2) :
    SolvesOn A0 i0 (fun z => Y1 z - Y2 z) := by
  intro z hz i
  have h := (h1 z hz i).sub (h2 z hz i)
  have e : (sysMatrix A0 i0 z).mulVec (Y1 z) i - (sysMatrix A0 i0 z).mulVec (Y2 z) i
      = (sysMatrix A0 i0 z).mulVec (Y1 z - Y2 z) i := by
    rw [Matrix.mulVec_sub, Pi.sub_apply]
  exact h.congr_deriv e

/-- **Uniqueness**: two solutions with the same value at `1` coincide on the disc. -/
theorem solvesOn_ext {q : ℕ} (A0 : Matrix (Fin q) (Fin q) (Polynomial ℂ)) (i0 : ℕ)
    (Y1 Y2 : ℂ → Fin q → ℂ) (h1 : SolvesOn A0 i0 Y1) (h2 : SolvesOn A0 i0 Y2)
    (h : Y1 1 = Y2 1) {z : ℂ} (hz : z ∈ Disc) : Y1 z = Y2 z := by
  have h0 : Y1 1 - Y2 1 = 0 := by
    rw [h, sub_self]
  have h3 := solvesOn_eq_zero A0 i0 (fun z => Y1 z - Y2 z) (h1.sub h2) h0 hz
  exact sub_eq_zero.mp h3

end EFun

end
