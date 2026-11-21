-- E-functions with rational coefficients (strict sense), their values at 1,
-- and the target statement of the E-function project (Theorem 1 of the note on Problem 1).
-- Nothing deep is proved here: definitions, the convergence of the series at 1, one example.
import Mathlib

noncomputable section

namespace EFun

/-- For `g = ∑ a_N z^N / N!` the sequence `a_N = N! · [z^N] g`. -/
def ecoeff (g : PowerSeries ℚ) (N : ℕ) : ℚ := (N.factorial : ℚ) * PowerSeries.coeff N g

/-- The derivative of a power series with rational coefficients. -/
def pderiv (g : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun N => ((N : ℚ) + 1) * PowerSeries.coeff (N + 1) g

theorem coeff_pderiv (g : PowerSeries ℚ) (N : ℕ) :
    PowerSeries.coeff N (pderiv g) = ((N : ℚ) + 1) * PowerSeries.coeff (N + 1) g := by
  unfold pderiv
  rw [PowerSeries.coeff_mk]

/-- `g` satisfies a nonzero linear differential equation with polynomial coefficients:
`∑_i p_i g^(i) = 0`, not all `p_i` zero. -/
def Holonomic (g : PowerSeries ℚ) : Prop :=
  ∃ (r : ℕ) (p : Fin (r + 1) → Polynomial ℚ), p ≠ 0 ∧
    ∑ i : Fin (r + 1), (p i : PowerSeries ℚ) * (pderiv^[i.val] g) = 0

/-- An E-function in the strict sense with rational coefficients (Fischler–Rivoal, Definition 1,
for the field `ℚ`): `g = ∑ a_N z^N/N!` is holonomic, `|a_N| ≤ C^(N+1)`, and `a_0, …, a_N` have a
common denominator at most `C^(N+1)`. -/
structure IsEFunction (g : PowerSeries ℚ) : Prop where
  holonomic : Holonomic g
  growth : ∃ C : ℕ, ∀ N : ℕ, |ecoeff g N| ≤ (C : ℚ) ^ (N + 1)
  denominators : ∃ C : ℕ, ∀ N : ℕ, ∃ Δ : ℕ, 0 < Δ ∧ Δ ≤ C ^ (N + 1) ∧
    ∀ N' : ℕ, N' ≤ N → ∃ z : ℤ, (Δ : ℚ) * ecoeff g N' = (z : ℚ)

/-- The value at `1` of a power series with rational coefficients (the sum of its coefficients). -/
def val1 (g : PowerSeries ℚ) : ℝ :=
  ∑' N : ℕ, ((PowerSeries.coeff N g : ℚ) : ℝ)

/-- The series defining the value at `1` of an E-function converges. -/
theorem summable_coeff (g : PowerSeries ℚ) (hg : IsEFunction g) :
    Summable fun N : ℕ => ((PowerSeries.coeff N g : ℚ) : ℝ) := by
  obtain ⟨C, hC⟩ := hg.growth
  have hs : Summable fun N : ℕ => (C : ℝ) * ((C : ℝ) ^ N / (N.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial (C : ℝ)).mul_left _
  have hb : ∀ N : ℕ, ‖((PowerSeries.coeff N g : ℚ) : ℝ)‖ ≤
      (C : ℝ) * ((C : ℝ) ^ N / (N.factorial : ℝ)) := by
    intro N
    have hN : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast N.factorial_pos
    have h1 : |((ecoeff g N : ℚ) : ℝ)| ≤ (C : ℝ) ^ (N + 1) := by exact_mod_cast hC N
    have h3 : ((PowerSeries.coeff N g : ℚ) : ℝ) = ((ecoeff g N : ℚ) : ℝ) / (N.factorial : ℝ) := by
      rw [eq_div_iff hN.ne']
      unfold ecoeff
      push_cast
      ring
    rw [Real.norm_eq_abs, h3, abs_div, abs_of_pos hN, div_le_iff₀ hN]
    calc |((ecoeff g N : ℚ) : ℝ)| ≤ (C : ℝ) ^ (N + 1) := h1
      _ = (C : ℝ) * ((C : ℝ) ^ N / (N.factorial : ℝ)) * (N.factorial : ℝ) := by
          rw [mul_assoc, div_mul_cancel₀ _ hN.ne', pow_succ, mul_comm]
  exact Summable.of_norm_bounded hs hb

/-- `1, g_1(1), …, g_n(1)` are linearly independent over `ℚ`. -/
def ValuesIndependent {n : ℕ} (g : Fin n → PowerSeries ℚ) : Prop :=
  ∀ h : Fin (n + 1) → ℤ,
    (h 0 : ℝ) + ∑ i : Fin n, (h i.succ : ℝ) * val1 (g i) = 0 → h = 0

/-- The height of an integer vector: `max(1, max |h_i|)`. -/
def height {n : ℕ} (h : Fin n → ℤ) : ℝ :=
  max 1 ((Finset.univ.sup fun i => (h i).natAbs : ℕ) : ℝ)

/-- **The target.** For E-functions `g_1, …, g_n ∈ ℚ[[z]]` such that `1, g_1(1), …, g_n(1)` are
linearly independent over `ℚ`, and every `ε > 0`:
`|h_0 + h_1 g_1(1) + … + h_n g_n(1)| ≥ c · H^(-n-ε)` for all nonzero integer vectors `h`. -/
def Measure (n : ℕ) : Prop :=
  ∀ g : Fin n → PowerSeries ℚ, (∀ i, IsEFunction (g i)) → ValuesIndependent g →
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ h : Fin (n + 1) → ℤ, h ≠ 0 →
      c * height h ^ (-(n : ℝ) - ε) ≤
        |(h 0 : ℝ) + ∑ i : Fin n, (h i.succ : ℝ) * val1 (g i)|

/-! ### A sanity check of the definition: the exponential series is an E-function. -/

/-- The exponential series `∑ z^N / N!`. -/
def expSeries : PowerSeries ℚ := PowerSeries.mk fun N => (1 : ℚ) / (N.factorial : ℚ)

theorem ecoeff_expSeries (N : ℕ) : ecoeff expSeries N = 1 := by
  have hN : (N.factorial : ℚ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
  unfold ecoeff expSeries
  rw [PowerSeries.coeff_mk]
  exact mul_one_div_cancel hN

theorem pderiv_expSeries : pderiv expSeries = expSeries := by
  ext N
  rw [coeff_pderiv]
  unfold expSeries
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, Nat.factorial_succ]
  have hN : (N.factorial : ℚ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
  have hN1 : ((N : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  rw [one_div, one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ hN1, one_mul]

theorem isEFunction_expSeries : IsEFunction expSeries := by
  refine ⟨?_, ⟨1, ?_⟩, ⟨1, ?_⟩⟩
  · refine ⟨1, ![-1, 1], ?_, ?_⟩
    · intro h
      have h1 := congrFun h 1
      simp at h1
    · rw [Fin.sum_univ_two]
      show ((![(-1 : Polynomial ℚ), 1] 0 : Polynomial ℚ) : PowerSeries ℚ) * expSeries +
        ((![(-1 : Polynomial ℚ), 1] 1 : Polynomial ℚ) : PowerSeries ℚ) * pderiv expSeries = 0
      rw [pderiv_expSeries]
      simp
  · intro N
    rw [ecoeff_expSeries]
    simp
  · intro N
    refine ⟨1, Nat.one_pos, ?_, ?_⟩
    · simp
    · intro N' _
      exact ⟨1, by rw [ecoeff_expSeries]; simp⟩

end EFun

end
