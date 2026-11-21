-- General facts about a system Y' = A Y in coordinates (A = z^(-i0) A0, A0 a matrix of polynomials):
--   * a fundamental matrix gives all the solutions, and their Nilsson property at 0;
--   * the fibre lemma: for a submodule N of polynomial vectors, stable under Δ₀, a solution whose
--     remainders vanish at z = 1 for all P in N has identically zero remainders for all P in N.
import Mathlib
import ClaudeLean.EFRemainder
import ClaudeLean.EFSeries

noncomputable section

namespace EFun
open Polynomial

/-! ### More on the Nilsson class -/

theorem NilssonGE.congr {g1 g2 : ℂ → ℂ} {κ : ℝ} (h : NilssonGE g1 κ)
    (heq : ∀ z ∈ Disc, g2 z = g1 z) : NilssonGE g2 κ := by
  obtain ⟨k, t, ha, he, r, hr, hs⟩ := h
  exact ⟨k, t, ha, he, r, hr, fun z hz hzr => (heq z hz).trans (hs z hz hzr)⟩

theorem nilssonGE_zero (κ : ℝ) : NilssonGE (fun _ => (0 : ℂ)) κ :=
  ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, 1, one_pos,
    fun z _ _ => by simp⟩

theorem NilssonGE.finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℂ → ℂ) (κ : ℝ)
    (h : ∀ i ∈ s, NilssonGE (g i) κ) : NilssonGE (fun z => ∑ i ∈ s, g i z) κ := by
  have h1 : NilssonGE (∑ i ∈ s, g i) κ :=
    Finset.sum_induction g (fun f => NilssonGE f κ) (fun a b ha hb => NilssonGE.add ha hb)
      (nilssonGE_zero κ) h
  exact h1.congr (fun z _ => (Finset.sum_apply z s g).symm)

theorem NilssonGE.mul_const {g : ℂ → ℂ} {κ : ℝ} (h : NilssonGE g κ) (c : ℂ) :
    NilssonGE (fun z => g z * c) κ :=
  (h.mul (nilssonGE_of_analyticAt (h := fun _ => c) analyticAt_const)).mono
    (le_of_eq (add_zero κ).symm)

/-! ### Fundamental matrices -/

/-- A constant combination of solutions is a solution. -/
theorem solvesOn_mulVec_const {q : ℕ} {A0 : Matrix (Fin q) (Fin q) (Polynomial ℂ)} {i0 : ℕ}
    {U : ℂ → Matrix (Fin q) (Fin q) ℂ} (hU : ∀ j, SolvesOn A0 i0 (fun z i => U z i j))
    (v : Fin q → ℂ) : SolvesOn A0 i0 (fun z => (U z).mulVec v) := by
  intro z hz i
  have hd : ∀ j ∈ (Finset.univ : Finset (Fin q)), HasDerivAt (fun w => U w i j * v j)
      ((sysMatrix A0 i0 z).mulVec (fun i' => U z i' j) i * v j) z :=
    fun j _ => (hU j z hz i).mul_const (v j)
  have hs : HasDerivAt (fun w => ∑ j, U w i j * v j)
      (∑ j, (sysMatrix A0 i0 z).mulVec (fun i' => U z i' j) i * v j) z :=
    HasDerivAt.fun_sum hd
  have h1 : ∀ j, (sysMatrix A0 i0 z).mulVec (fun i' => U z i' j) i * v j
      = ∑ l, sysMatrix A0 i0 z i l * (U z l j * v j) := by
    intro j
    rw [mulVec_apply_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun l _ => mul_assoc _ _ _)
  have h2 : ∀ l, sysMatrix A0 i0 z i l * (U z).mulVec v l
      = ∑ j, sysMatrix A0 i0 z i l * (U z l j * v j) := by
    intro l
    rw [mulVec_apply_sum, Finset.mul_sum]
  have e1 : ∑ j, (sysMatrix A0 i0 z).mulVec (fun i' => U z i' j) i * v j
      = ∑ j, ∑ l, sysMatrix A0 i0 z i l * (U z l j * v j) :=
    Finset.sum_congr rfl (fun j _ => h1 j)
  have e2 : (sysMatrix A0 i0 z).mulVec ((U z).mulVec v) i
      = ∑ l, ∑ j, sysMatrix A0 i0 z i l * (U z l j * v j) := by
    rw [mulVec_apply_sum]
    exact Finset.sum_congr rfl (fun l _ => h2 l)
  have e : ∑ j, (sysMatrix A0 i0 z).mulVec (fun i' => U z i' j) i * v j
      = (sysMatrix A0 i0 z).mulVec ((U z).mulVec v) i := by
    rw [e1, e2]
    exact Finset.sum_comm
  exact hs.congr_deriv e

/-- With a fundamental matrix `U` (`U(1) = 1`, columns are solutions), every solution is
`U(z) Y(1)` on the disc. -/
theorem eq_mulVec_of_fundamental {q : ℕ} (A0 : Matrix (Fin q) (Fin q) (Polynomial ℂ)) (i0 : ℕ)
    (U : ℂ → Matrix (Fin q) (Fin q) ℂ) (hone : U 1 = 1)
    (hU : ∀ j, SolvesOn A0 i0 (fun z i => U z i j))
    (Y : ℂ → Fin q → ℂ) (hY : SolvesOn A0 i0 Y) {z : ℂ} (hz : z ∈ Disc) :
    Y z = (U z).mulVec (Y 1) := by
  have h := solvesOn_mulVec_const hU (Y 1)
  have h1 : Y 1 = (U 1).mulVec (Y 1) := by
    rw [hone, Matrix.one_mulVec]
  exact solvesOn_ext A0 i0 Y (fun z => (U z).mulVec (Y 1)) hY h h1 hz

/-- If the entries of a fundamental matrix are in the Nilsson class at `0`, then `0` is at worst a
regular singularity in the sense of `RegularAtZero`. -/
theorem regularAtZero_of_fundamental {q : ℕ} (A0 : Matrix (Fin q) (Fin q) (Polynomial ℂ))
    (i0 : ℕ) (U : ℂ → Matrix (Fin q) (Fin q) ℂ) (hone : U 1 = 1)
    (hU : ∀ j, SolvesOn A0 i0 (fun z i => U z i j))
    (hN : ∀ i j, ∃ κ : ℝ, NilssonGE (fun z => U z i j) κ) : RegularAtZero A0 i0 := by
  intro Y hY i
  choose κ hκ using hN
  refine ⟨-∑ j, |κ i j|, ?_⟩
  have h1 : ∀ j ∈ (Finset.univ : Finset (Fin q)),
      NilssonGE (fun z => U z i j * Y 1 j) (-∑ j, |κ i j|) := by
    intro j _
    have hle : -∑ j, |κ i j| ≤ κ i j := by
      have h2 : |κ i j| ≤ ∑ j, |κ i j| :=
        Finset.single_le_sum (fun l _ => abs_nonneg (κ i l)) (Finset.mem_univ j)
      have h3 := neg_abs_le (κ i j)
      linarith
    exact ((hκ i j).mul_const (Y 1 j)).mono hle
  have h2 := NilssonGE.finset_sum Finset.univ (fun j z => U z i j * Y 1 j) _ h1
  refine h2.congr (fun z hz => ?_)
  exact congrFun (eq_mulVec_of_fundamental A0 i0 U hone hU Y hY hz) i

/-! ### Rational vectors and matrices, read with complex coefficients -/

/-- A vector of polynomials with rational coefficients, read with complex coefficients. -/
def cvec {q : ℕ} (P : Fin q → Polynomial ℚ) : Fin q → Polynomial ℂ :=
  fun i => (P i).map (algebraMap ℚ ℂ)

/-- A matrix of polynomials with rational coefficients, read with complex coefficients. -/
def cmat {q : ℕ} (A0 : Matrix (Fin q) (Fin q) (Polynomial ℚ)) :
    Matrix (Fin q) (Fin q) (Polynomial ℂ) :=
  A0.map (Polynomial.map (algebraMap ℚ ℂ))

theorem sysMatrix_cmat_apply {q : ℕ} (A0 : Matrix (Fin q) (Fin q) (Polynomial ℚ)) (i0 : ℕ)
    (z : ℂ) (i j : Fin q) :
    sysMatrix (cmat A0) i0 z i j = (z ^ i0)⁻¹ * Polynomial.eval₂ (algebraMap ℚ ℂ) z (A0 i j) :=
  sysMatrix_apply_rat A0 i0 z i j

theorem stepD_cvec {q : ℕ} (A0 : Matrix (Fin q) (Fin q) (Polynomial ℚ)) (i0 : ℕ)
    (P : Fin q → Polynomial ℚ) : stepD (cmat A0) i0 (cvec P) = cvec (stepD A0 i0 P) := by
  funext i
  unfold stepD cvec cmat
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.derivative_map, Polynomial.map_sum, Matrix.map_apply]

theorem remainder_cvec {q : ℕ} (P : Fin q → Polynomial ℚ) (Y : ℂ → Fin q → ℂ) (z : ℂ) :
    remainder (cvec P) Y z = ∑ i, Polynomial.eval₂ (algebraMap ℚ ℂ) z (P i) * Y z i := by
  unfold remainder cvec
  exact Finset.sum_congr rfl (fun i _ => by rw [Polynomial.eval_map])

theorem eval₂_sum_smul {q s : ℕ} (c : Fin s → Polynomial ℚ) (Q : Fin s → Fin q → Polynomial ℚ)
    (z : ℂ) (i : Fin q) :
    Polynomial.eval₂ (algebraMap ℚ ℂ) z ((∑ a, c a • Q a) i)
      = ∑ a, Polynomial.eval₂ (algebraMap ℚ ℂ) z (c a)
          * Polynomial.eval₂ (algebraMap ℚ ℂ) z (Q a i) := by
  have hr : ∀ p : Polynomial ℚ, Polynomial.eval₂ (algebraMap ℚ ℂ) z p
      = Polynomial.eval₂RingHom (algebraMap ℚ ℂ) z p := fun _ => rfl
  rw [Finset.sum_apply, hr, map_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Pi.smul_apply, smul_eq_mul, map_mul, ← hr, ← hr]

theorem remainder_cvec_sum_smul {q s : ℕ} (c : Fin s → Polynomial ℚ)
    (Q : Fin s → Fin q → Polynomial ℚ) (Y : ℂ → Fin q → ℂ) (z : ℂ) :
    remainder (cvec (∑ a, c a • Q a)) Y z
      = ∑ a, Polynomial.eval₂ (algebraMap ℚ ℂ) z (c a) * remainder (cvec (Q a)) Y z := by
  have e1 : remainder (cvec (∑ a, c a • Q a)) Y z
      = ∑ i, ∑ a, Polynomial.eval₂ (algebraMap ℚ ℂ) z (c a)
          * (Polynomial.eval₂ (algebraMap ℚ ℂ) z (Q a i) * Y z i) := by
    rw [remainder_cvec]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [eval₂_sum_smul, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun a _ => mul_assoc _ _ _)
  have e2 : ∑ a, Polynomial.eval₂ (algebraMap ℚ ℂ) z (c a) * remainder (cvec (Q a)) Y z
      = ∑ a, ∑ i, Polynomial.eval₂ (algebraMap ℚ ℂ) z (c a)
          * (Polynomial.eval₂ (algebraMap ℚ ℂ) z (Q a i) * Y z i) := by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [remainder_cvec, Finset.mul_sum]
  rw [e1, e2]
  exact Finset.sum_comm

/-! ### The fibre lemma -/

/-- **Fibre lemma.** Let `N` be a submodule of vectors of polynomials, stable under `Δ₀`, and `Y` a
solution. If the remainders `P · Y` vanish at `z = 1` for all `P ∈ N`, they vanish on the disc. -/
theorem remainder_eq_zero_of_fibre {q : ℕ} (A0 : Matrix (Fin q) (Fin q) (Polynomial ℚ)) (i0 : ℕ)
    (N : Submodule (Polynomial ℚ) (Fin q → Polynomial ℚ))
    (hN : ∀ P ∈ N, stepD A0 i0 P ∈ N)
    (Y : ℂ → Fin q → ℂ) (hY : SolvesOn (cmat A0) i0 Y)
    (h1 : ∀ P ∈ N, remainder (cvec P) Y 1 = 0) :
    ∀ P ∈ N, ∀ z ∈ Disc, remainder (cvec P) Y z = 0 := by
  have hfg : N.FG := IsNoetherian.noetherian N
  obtain ⟨s, Q, hQ⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hfg
  have hQmem : ∀ a, Q a ∈ N := by
    intro a
    rw [← hQ]
    exact Submodule.subset_span (Set.mem_range_self a)
  have hcomb : ∀ P ∈ N, ∃ c : Fin s → Polynomial ℚ, ∑ a, c a • Q a = P := by
    intro P hP
    rw [← hQ] at hP
    exact (Submodule.mem_span_range_iff_exists_fun (Polynomial ℚ)).mp hP
  choose b hb using fun a => hcomb (stepD A0 i0 (Q a)) (hN (Q a) (hQmem a))
  have hy : SolvesOn (cmat (Matrix.of b)) i0 (fun z a => remainder (cvec (Q a)) Y z) := by
    intro z hz a
    have hder := hasDerivAt_remainder (cmat A0) i0 (cvec (Q a)) Y hY hz
    have e : (z ^ i0)⁻¹ * remainder (stepD (cmat A0) i0 (cvec (Q a))) Y z
        = (sysMatrix (cmat (Matrix.of b)) i0 z).mulVec
            (fun a' => remainder (cvec (Q a')) Y z) a := by
      rw [stepD_cvec, ← hb a, remainder_cvec_sum_smul, mulVec_apply_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a' _ => ?_)
      rw [sysMatrix_cmat_apply, Matrix.of_apply, mul_assoc]
    exact hder.congr_deriv e
  have hy1 : (fun z a => remainder (cvec (Q a)) Y z) 1 = 0 :=
    funext (fun a => h1 (Q a) (hQmem a))
  intro P hP z hz
  obtain ⟨c, hc⟩ := hcomb P hP
  have hz0 := solvesOn_eq_zero (cmat (Matrix.of b)) i0
    (fun z a => remainder (cvec (Q a)) Y z) hy hy1 hz
  rw [← hc, remainder_cvec_sum_smul]
  refine Finset.sum_eq_zero (fun a _ => ?_)
  have h0 : remainder (cvec (Q a)) Y z = 0 := congrFun hz0 a
  rw [h0, mul_zero]

end EFun

end
