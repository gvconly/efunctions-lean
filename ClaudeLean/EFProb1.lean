-- Problem 1 (Corollary 1 of the note): the irrationality measure of F(α), F an E-function with
-- rational coefficients, α a real algebraic number.
--   irr_measure_abs : the statement for a field K finite over ℚ with a basis b, θ ∈ K, θ ≠ 0, and
--                     a ring homomorphism ψ : K → ℝ, α = ψ(θ)  (files EFMatB, EFMatC, EFDed);
--   problem1_fine   : K = ℚ(α) with the basis 1, α, …, α^(d-1):  |F(α) - p/q| ≥ C q^(-d(n+1)-ε)
--                     with some n ≤ d;
--   problem1        : the exponent d(d+1);
--   problem1_main   : the same, from the two quoted inputs of Theorem 1.
import Mathlib
import ClaudeLean.EFMatB
import ClaudeLean.EFMatC
import ClaudeLean.EFDed

set_option linter.deprecated false

noncomputable section

namespace EFun

section General

variable {K : Type} [Field K] [Algebra ℚ K] {ι : Type} [Fintype ι] [DecidableEq ι]
  (b : Module.Basis ι ℚ K) (θ : K)

/-- The irrationality measure of `F(ψ θ)`: the general statement.  The numbers `g_k(1)` are the
coefficients of the characteristic polynomial of the matrix `U[F](1)`; `n + 1` is the dimension over
`ℚ` of the span of `1, g_0(1), …, g_{d-1}(1)` (`IndepR`, `RepR`). -/
theorem irr_measure_abs (hM : ∀ n, Measure n) [Nonempty ι] (hθ : θ ≠ 0) (ψ : K →+* ℝ)
    (F : PowerSeries ℚ) (hF : IsEFunction F) (hirr : Irrational (valAt F (ψ θ)))
    (d : ℕ) (hd : Fintype.card ι = d) :
    ∃ (n : ℕ) (s : Fin n → Fin d), n ≤ d ∧
      IndepR (fun i => val1 (gk b θ F (isEFunction_UG b θ hθ hF) (s i))) ∧
      (∀ k : Fin d, RepR (fun i => val1 (gk b θ F (isEFunction_UG b θ hθ hF) (s i)))
        (val1 (gk b θ F (isEFunction_UG b θ hθ hF) k))) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (p : ℤ) (q : ℕ), 0 < q →
        C / (q : ℝ) ^ (((d * (n + 1) : ℕ) : ℝ) + ε)
          ≤ |valAt F (ψ θ) - (p : ℝ) / (q : ℝ)| := by
  have hd1 : 1 ≤ d := by
    rw [← hd]
    exact Nat.succ_le_of_lt Fintype.card_pos
  exact root_measure hM hd1 (chi b θ F (isEFunction_UG b θ hθ hF))
    (chi_monic b θ F (isEFunction_UG b θ hθ hF))
    ((chi_natDegree b θ F (isEFunction_UG b θ hθ hF)).trans hd)
    (fun k : Fin d => gk b θ F (isEFunction_UG b θ hθ hF) (k : ℕ))
    (fun k => isEFunction_gk b θ F (isEFunction_UG b θ hθ hF) k)
    (fun k => chi_coeff b θ F (isEFunction_UG b θ hθ hF) k)
    (valAt F (ψ θ)) (chi_root b θ F (isEFunction_UG b θ hθ hF) ψ) hirr

end General

theorem rpow_div_mono {C q e1 e2 : ℝ} (hC : 0 ≤ C) (hq : 1 ≤ q) (he : e1 ≤ e2) :
    C / q ^ e2 ≤ C / q ^ e1 := by
  have hpos : 0 < q ^ e1 := Real.rpow_pos_of_pos (by linarith) _
  have h3 := one_div_le_one_div_of_le hpos (Real.rpow_le_rpow_of_exponent_le hq he)
  have h4 := mul_le_mul_of_nonneg_left h3 hC
  rw [← div_eq_mul_one_div, ← div_eq_mul_one_div] at h4
  exact h4

/-- **Problem 1, fine form.**  Let `F ∈ ℚ[[z]]` be an E-function and `α ≠ 0` a real algebraic number
of degree `d` such that `F(α)` is irrational.  There is `n ≤ d` such that for every `ε > 0` there is
`C > 0` with `|F(α) - p/q| ≥ C / q^(d(n+1)+ε)` for all integers `p` and `q ≥ 1`. -/
theorem problem1_fine (hM : ∀ n, Measure n) (F : PowerSeries ℚ) (hF : IsEFunction F) (α : ℝ)
    (hα : IsIntegral ℚ α) (hα0 : α ≠ 0) (hirr : Irrational (valAt F α)) :
    ∃ n : ℕ, n ≤ (minpoly ℚ α).natDegree ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℤ) (q : ℕ), 0 < q →
        C / (q : ℝ) ^ ((((minpoly ℚ α).natDegree * (n + 1) : ℕ) : ℝ) + ε)
          ≤ |valAt F α - (p : ℝ) / (q : ℝ)| := by
  have hdim : (IntermediateField.adjoin.powerBasis hα).dim = (minpoly ℚ α).natDegree :=
    IntermediateField.adjoin.powerBasis_dim hα
  have hpos : 0 < (IntermediateField.adjoin.powerBasis hα).dim := by
    rw [hdim]
    exact minpoly.natDegree_pos hα
  have : Nonempty (Fin (IntermediateField.adjoin.powerBasis hα).dim) := ⟨⟨0, hpos⟩⟩
  have hcoe : ((IntermediateField.AdjoinSimple.gen ℚ α : IntermediateField.adjoin ℚ ({α} : Set ℝ))
      : ℝ) = α := IntermediateField.AdjoinSimple.coe_gen ℚ α
  have hθ : IntermediateField.AdjoinSimple.gen ℚ α ≠ 0 := by
    intro h
    apply hα0
    rw [h] at hcoe
    simpa using hcoe.symm
  have hψ : (algebraMap (IntermediateField.adjoin ℚ ({α} : Set ℝ)) ℝ)
      (IntermediateField.AdjoinSimple.gen ℚ α) = α :=
    (IntermediateField.algebraMap_apply _ _).trans hcoe
  have hirr' : Irrational (valAt F ((algebraMap (IntermediateField.adjoin ℚ ({α} : Set ℝ)) ℝ)
      (IntermediateField.AdjoinSimple.gen ℚ α))) := by
    rw [hψ]
    exact hirr
  have hd : Fintype.card (Fin (IntermediateField.adjoin.powerBasis hα).dim)
      = (minpoly ℚ α).natDegree := by
    rw [Fintype.card_fin]
    exact hdim
  obtain ⟨n, _, hn, -, -, hmeas⟩ := irr_measure_abs (IntermediateField.adjoin.powerBasis hα).basis
    (IntermediateField.AdjoinSimple.gen ℚ α) hM hθ
    (algebraMap (IntermediateField.adjoin ℚ ({α} : Set ℝ)) ℝ) F hF hirr'
    (minpoly ℚ α).natDegree hd
  rw [hψ] at hmeas
  exact ⟨n, hn, hmeas⟩

/-- **Problem 1.**  Let `F ∈ ℚ[[z]]` be an E-function and `α ≠ 0` a real algebraic number of degree
`d` such that `F(α)` is irrational.  Then for every `ε > 0` there is `C > 0` with
`|F(α) - p/q| ≥ C / q^(d(d+1)+ε)` for all integers `p` and `q ≥ 1`:  `μ(F(α)) ≤ d(d+1)`. -/
theorem problem1 (hM : ∀ n, Measure n) (F : PowerSeries ℚ) (hF : IsEFunction F) (α : ℝ)
    (hα : IsIntegral ℚ α) (hα0 : α ≠ 0) (hirr : Irrational (valAt F α)) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℤ) (q : ℕ), 0 < q →
      C / (q : ℝ) ^ ((((minpoly ℚ α).natDegree * ((minpoly ℚ α).natDegree + 1) : ℕ) : ℝ) + ε)
        ≤ |valAt F α - (p : ℝ) / (q : ℝ)| := by
  obtain ⟨n, hn, h⟩ := problem1_fine hM F hF α hα hα0 hirr
  obtain ⟨C, hC, hb⟩ := h ε hε
  refine ⟨C, hC, fun p q hq => ?_⟩
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h1 : (minpoly ℚ α).natDegree * (n + 1)
      ≤ (minpoly ℚ α).natDegree * ((minpoly ℚ α).natDegree + 1) :=
    Nat.mul_le_mul_left _ (Nat.succ_le_succ hn)
  have h2 : (((minpoly ℚ α).natDegree * (n + 1) : ℕ) : ℝ)
      ≤ (((minpoly ℚ α).natDegree * ((minpoly ℚ α).natDegree + 1) : ℕ) : ℝ) :=
    Nat.cast_le.mpr h1
  have hexp : (((minpoly ℚ α).natDegree * (n + 1) : ℕ) : ℝ) + ε
      ≤ (((minpoly ℚ α).natDegree * ((minpoly ℚ α).natDegree + 1) : ℕ) : ℝ) + ε := by
    linarith
  exact (rpow_div_mono hC.le hqR hexp).trans (hb p q hq)

/-- **Problem 1, from the two quoted inputs of Theorem 1.** -/
theorem problem1_main (hSys : SystemInput) (hMul : MultiplicityInput) (F : PowerSeries ℚ)
    (hF : IsEFunction F) (α : ℝ) (hα : IsIntegral ℚ α) (hα0 : α ≠ 0)
    (hirr : Irrational (valAt F α)) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℤ) (q : ℕ), 0 < q →
      C / (q : ℝ) ^ ((((minpoly ℚ α).natDegree * ((minpoly ℚ α).natDegree + 1) : ℕ) : ℝ) + ε)
        ≤ |valAt F α - (p : ℝ) / (q : ℝ)| :=
  problem1 (main_goal hSys hMul) F hF α hα hα0 hirr ε hε

end EFun

end
