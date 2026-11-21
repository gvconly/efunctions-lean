-- Transcendental values of E-functions: a measure of transcendence with the exponent d + ε.
--   linIndep_pow_of_transcendental : if θ is transcendental then 1, θ, …, θ^d are linearly
--                                    independent over ℚ;
--   pow_measure_transc : if θ = g(1) is transcendental (g an E-function with rational coefficients)
--                        then |P(θ)| ≥ κ H^(-d-ε) for every P ∈ ℤ[x] of degree ≤ d with P(θ) ≠ 0 and
--                        coefficients at most H ≥ 1 in absolute value.
import Mathlib
import ClaudeLean.EFPowVal

set_option linter.deprecated false

noncomputable section

namespace EFun

/-- The powers `1, θ, …, θ^d` of a transcendental real number are linearly independent over `ℚ`. -/
theorem linIndep_pow_of_transcendental (θ : ℝ) (htr : Transcendental ℚ θ) (d : ℕ) :
    LinearIndependent ℚ (fun j : Fin (d + 1) => θ ^ (j : ℕ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  obtain ⟨p, hpdef⟩ : ∃ p : Polynomial ℚ,
      p = ∑ j : Fin (d + 1), Polynomial.monomial (j : ℕ) (c j) := ⟨_, rfl⟩
  have hterm : ∀ j : Fin (d + 1),
      Polynomial.aeval θ (Polynomial.monomial (j : ℕ) (c j)) = c j • θ ^ (j : ℕ) := by
    intro j
    have h1 : Polynomial.aeval θ (Polynomial.monomial (j : ℕ) (c j))
        = ((c j : ℚ) : ℝ) * θ ^ (j : ℕ) := by
      rw [Polynomial.aeval_monomial, eq_ratCast (algebraMap ℚ ℝ) (c j)]
    exact h1.trans (rat_smul_eqR (c j) (θ ^ (j : ℕ))).symm
  have hp : Polynomial.aeval θ p = 0 := by
    rw [hpdef, map_sum]
    exact (Finset.sum_congr rfl (fun j _ => hterm j)).trans hc
  have hp0 : p = 0 := transcendental_iff.mp htr p hp
  intro j
  have hcoef : p.coeff (j : ℕ) = c j := by
    rw [hpdef, Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
    · rw [Polynomial.coeff_monomial, if_pos rfl]
    · intro b _ hb
      rw [Polynomial.coeff_monomial, if_neg (fun h => hb (Fin.ext h))]
    · intro h
      exact absurd (Finset.mem_univ j) h
  rw [← hcoef, hp0, Polynomial.coeff_zero]

/-- **A measure of transcendence for transcendental values of E-functions.**  Let `g ∈ ℚ[[z]]` be an
E-function such that `θ = g(1)` is transcendental.  For every `d ≥ 0` and `ε > 0` there is `κ > 0`
with `|P(θ)| ≥ κ H^(-d-ε)` for every `P ∈ ℤ[x]` of degree `≤ d` with coefficients at most `H` in
absolute value (`H ≥ 1`) and with `P(θ) ≠ 0`. -/
theorem pow_measure_transc (hM : ∀ n, Measure n) (g : PowerSeries ℚ) (hg : IsEFunction g)
    (htr : Transcendental ℚ (val1 g)) (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (P : Polynomial ℤ) (H : ℝ), P.natDegree ≤ d → 1 ≤ H →
      (∀ j, |((P.coeff j : ℤ) : ℝ)| ≤ H) → Polynomial.aeval (val1 g) P ≠ 0 →
      κ * H ^ (-((d : ℝ) + ε)) ≤ |Polynomial.aeval (val1 g) P| :=
  pow_measure_indep hM g hg d (linIndep_pow_of_transcendental (val1 g) htr d) ε hε

/-- The same, from the two quoted inputs of Theorem 1. -/
theorem pow_measure_transc_main (hSys : SystemInput) (hMul : MultiplicityInput)
    (g : PowerSeries ℚ) (hg : IsEFunction g) (htr : Transcendental ℚ (val1 g)) (d : ℕ) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (P : Polynomial ℤ) (H : ℝ), P.natDegree ≤ d → 1 ≤ H →
      (∀ j, |((P.coeff j : ℤ) : ℝ)| ≤ H) → Polynomial.aeval (val1 g) P ≠ 0 →
      κ * H ^ (-((d : ℝ) + ε)) ≤ |Polynomial.aeval (val1 g) P| :=
  pow_measure_transc (main_goal hSys hMul) g hg htr d ε hε

end EFun

end
