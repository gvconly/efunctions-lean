-- Polynomials in one value of an E-function (a measure of transcendence).
--   g ∈ ℚ[[z]] an E-function, θ = g(1), d ≥ 0.
--   dimPow g d   : the dimension D over ℚ of the space spanned by 1, θ, …, θ^d;
--   pow_measure  : |P(θ)| ≥ κ H^(-(D-1)-ε) for every P ∈ ℤ[x] of degree ≤ d with P(θ) ≠ 0 and
--                  coefficients at most H ≥ 1 in absolute value;
--   dimPow_of_linIndep : D = d + 1 if 1, θ, …, θ^d are linearly independent over ℚ; the exponent is
--                  then d + ε.
import Mathlib
import ClaudeLean.EFMonoVal

set_option linter.deprecated false

noncomputable section

namespace EFun

/-- The E-function `g^(k+1)`. -/
def powF (g : PowerSeries ℚ) (hg : IsEFunction g) (k : ℕ) : PowerSeries ℚ :=
  ((⟨g, mem_efSubring.mpr hg⟩ : efSubring) ^ (k + 1)).1

theorem isEFunction_powF (g : PowerSeries ℚ) (hg : IsEFunction g) (k : ℕ) :
    IsEFunction (powF g hg k) :=
  mem_efSubring.mp ((⟨g, mem_efSubring.mpr hg⟩ : efSubring) ^ (k + 1)).2

theorem val1_powF (g : PowerSeries ℚ) (hg : IsEFunction g) (k : ℕ) :
    val1 (powF g hg k) = val1 g ^ (k + 1) :=
  map_pow ev1 (⟨g, mem_efSubring.mpr hg⟩ : efSubring) (k + 1)

/-- The numbers `1, θ, …, θ^d`, `θ = g(1)`. -/
def powSet (g : PowerSeries ℚ) (d : ℕ) : Set ℝ :=
  {x | ∃ j : ℕ, j ≤ d ∧ x = val1 g ^ j}

/-- The dimension over `ℚ` of the space spanned by `1, θ, …, θ^d`, `θ = g(1)`. -/
def dimPow (g : PowerSeries ℚ) (d : ℕ) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ (powSet g d))

/-- `P(θ)` as a linear form in `1, θ, …, θ^d` for a polynomial of degree `≤ d`. -/
theorem aeval_eq_formP (θ : ℝ) (d : ℕ) (P : Polynomial ℤ) (hd : P.natDegree ≤ d) :
    ((P.coeff 0 : ℤ) : ℝ) + ∑ k : Fin d, ((P.coeff ((k : ℕ) + 1) : ℤ) : ℝ) * θ ^ ((k : ℕ) + 1)
      = Polynomial.aeval θ P := by
  have h1 : Polynomial.aeval θ P
      = ∑ j ∈ Finset.range (d + 1), ((P.coeff j : ℤ) : ℝ) * θ ^ j := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' (algebraMap ℤ ℝ)
      (Nat.lt_add_one_of_le hd) θ]
    exact Finset.sum_congr rfl (fun j _ =>
      congrArg (fun y : ℝ => y * θ ^ j) (eq_intCast (algebraMap ℤ ℝ) (P.coeff j)))
  have h2 : ∑ j ∈ Finset.range (d + 1), ((P.coeff j : ℤ) : ℝ) * θ ^ j
      = ∑ l : Fin (d + 1), ((P.coeff (l : ℕ) : ℤ) : ℝ) * θ ^ (l : ℕ) :=
    (Fin.sum_univ_eq_sum_range (fun j => ((P.coeff j : ℤ) : ℝ) * θ ^ j) (d + 1)).symm
  have h3 : ∑ l : Fin (d + 1), ((P.coeff (l : ℕ) : ℤ) : ℝ) * θ ^ (l : ℕ)
      = ((P.coeff 0 : ℤ) : ℝ) * θ ^ 0
        + ∑ k : Fin d, ((P.coeff ((k : ℕ) + 1) : ℤ) : ℝ) * θ ^ ((k : ℕ) + 1) :=
    Fin.sum_univ_succ (fun l : Fin (d + 1) => ((P.coeff (l : ℕ) : ℤ) : ℝ) * θ ^ (l : ℕ))
  have h4 : ((P.coeff 0 : ℤ) : ℝ) * θ ^ 0 = ((P.coeff 0 : ℤ) : ℝ) := by
    rw [pow_zero, mul_one]
  have h5 : Polynomial.aeval θ P
      = ((P.coeff 0 : ℤ) : ℝ) * θ ^ 0
        + ∑ k : Fin d, ((P.coeff ((k : ℕ) + 1) : ℤ) : ℝ) * θ ^ ((k : ℕ) + 1) :=
    h1.trans (h2.trans h3)
  rw [h4] at h5
  exact h5.symm

/-- The dimension of the span of `1, θ, …, θ^d` from a maximal independent subfamily. -/
theorem finrank_powSet (g : PowerSeries ℚ) (d : ℕ) {n : ℕ} (s : Fin n → Fin d)
    (hI : IndepR (fun i => val1 g ^ ((s i : ℕ) + 1)))
    (hR : ∀ k : Fin d, RepR (fun i => val1 g ^ ((s i : ℕ) + 1)) (val1 g ^ ((k : ℕ) + 1))) :
    Module.finrank ℚ (Submodule.span ℚ (powSet g d)) = n + 1 := by
  refine finrank_span_real (fun i => val1 g ^ ((s i : ℕ) + 1)) hI (powSet g d) ?_ ?_
  · rintro x ⟨j, hj, rfl⟩
    cases j with
    | zero => exact repR_of_eq (pow_zero (val1 g)).symm (repR_one _)
    | succ j' => exact hR ⟨j', Nat.lt_of_succ_le hj⟩
  · intro l
    induction l using Fin.cases with
    | zero =>
      have hm : (1 : ℝ) ∈ powSet g d := ⟨0, Nat.zero_le d, (pow_zero (val1 g)).symm⟩
      show (1 : ℝ) ∈ Submodule.span ℚ (powSet g d)
      exact Submodule.subset_span hm
    | succ i =>
      have hm : val1 g ^ ((s i : ℕ) + 1) ∈ powSet g d :=
        ⟨(s i : ℕ) + 1, Nat.succ_le_of_lt (s i).isLt, rfl⟩
      show val1 g ^ ((s i : ℕ) + 1) ∈ Submodule.span ℚ (powSet g d)
      exact Submodule.subset_span hm

/-- `1 ≤ D ≤ d + 1`. -/
theorem dimPow_le (g : PowerSeries ℚ) (d : ℕ) : 1 ≤ dimPow g d ∧ dimPow g d ≤ d + 1 := by
  obtain ⟨n, s, hn, hI, hR⟩ := exists_rep d (fun k : Fin d => val1 g ^ ((k : ℕ) + 1))
  have hD : dimPow g d = n + 1 := finrank_powSet g d s hI hR
  rw [hD]
  exact ⟨Nat.le_add_left 1 n, Nat.add_le_add_right hn 1⟩

/-- `D = d + 1` if `1, θ, …, θ^d` are linearly independent over `ℚ`. -/
theorem dimPow_of_linIndep (g : PowerSeries ℚ) (d : ℕ)
    (h : LinearIndependent ℚ (fun j : Fin (d + 1) => val1 g ^ (j : ℕ))) :
    dimPow g d = d + 1 := by
  have hset : powSet g d = Set.range (fun j : Fin (d + 1) => val1 g ^ (j : ℕ)) := by
    ext x
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, Nat.lt_succ_of_le hj⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨(j : ℕ), Nat.le_of_lt_succ j.isLt, rfl⟩
  unfold dimPow
  rw [hset, finrank_span_eq_card h, Fintype.card_fin]

/-- **Polynomials in one value of an E-function, fine form.** -/
theorem pow_measure_fine (hM : ∀ n, Measure n) (g : PowerSeries ℚ) (hg : IsEFunction g) (d : ℕ) :
    ∃ n : ℕ, n ≤ d ∧ dimPow g d = n + 1 ∧
      ∀ ε : ℝ, 0 < ε → ∃ κ : ℝ, 0 < κ ∧ ∀ (P : Polynomial ℤ) (H : ℝ), P.natDegree ≤ d → 1 ≤ H →
        (∀ j, |((P.coeff j : ℤ) : ℝ)| ≤ H) → Polynomial.aeval (val1 g) P ≠ 0 →
        κ * H ^ (-((n : ℝ) + ε)) ≤ |Polynomial.aeval (val1 g) P| := by
  obtain ⟨n, s, hn, hI, hR, hb⟩ := measure_dep_val hM (fun k : Fin d => powF g hg (k : ℕ))
    (fun k => isEFunction_powF g hg (k : ℕ)) (fun k : Fin d => val1 g ^ ((k : ℕ) + 1))
    (fun k => val1_powF g hg (k : ℕ))
  refine ⟨n, hn, finrank_powSet g d s hI hR, fun ε hε => ?_⟩
  obtain ⟨κ, hκ, hk⟩ := hb ε hε
  refine ⟨κ, hκ, fun P H hd hH hc hne => ?_⟩
  have hw0 : 0 ≤ (n : ℝ) + ε := by
    have h := Nat.cast_nonneg (α := ℝ) n
    linarith
  exact bound_transfer (fun l : Fin (d + 1) => P.coeff (l : ℕ)) H κ ((n : ℝ) + ε) hκ hw0 hH
    (fun l => hc (l : ℕ)) (aeval_eq_formP (val1 g) d P hd)
    (hk (fun l : Fin (d + 1) => P.coeff (l : ℕ))) hne

/-- **Polynomials in one value of an E-function.**  Let `g ∈ ℚ[[z]]` be an E-function, `θ = g(1)`,
`d ≥ 0`, and let `D` be the dimension over `ℚ` of the space spanned by `1, θ, …, θ^d`.  For every
`ε > 0` there is `κ > 0` such that `|P(θ)| ≥ κ H^(-(D-1)-ε)` for every `P ∈ ℤ[x]` of degree `≤ d`
with coefficients at most `H` in absolute value (`H ≥ 1`) and with `P(θ) ≠ 0`. -/
theorem pow_measure (hM : ∀ n, Measure n) (g : PowerSeries ℚ) (hg : IsEFunction g) (d : ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (P : Polynomial ℤ) (H : ℝ), P.natDegree ≤ d → 1 ≤ H →
      (∀ j, |((P.coeff j : ℤ) : ℝ)| ≤ H) → Polynomial.aeval (val1 g) P ≠ 0 →
      κ * H ^ (-(((dimPow g d : ℕ) : ℝ) - 1 + ε)) ≤ |Polynomial.aeval (val1 g) P| := by
  obtain ⟨n, -, hD, hb⟩ := pow_measure_fine hM g hg d
  obtain ⟨κ, hκ, hk⟩ := hb ε hε
  refine ⟨κ, hκ, fun P H hd hH hc hne => ?_⟩
  have h := hk P H hd hH hc hne
  have e : ((dimPow g d : ℕ) : ℝ) - 1 + ε = (n : ℝ) + ε := by
    rw [hD, Nat.cast_add, Nat.cast_one]
    ring
  rw [e]
  exact h

/-- **A measure of transcendence.**  If `1, θ, …, θ^d` are linearly independent over `ℚ`
(`θ = g(1)`, `g` an E-function with rational coefficients), then for every `ε > 0` there is `κ > 0`
with `|P(θ)| ≥ κ H^(-d-ε)` for every `P ∈ ℤ[x]` of degree `≤ d` with coefficients at most `H` in
absolute value (`H ≥ 1`) and with `P(θ) ≠ 0`. -/
theorem pow_measure_indep (hM : ∀ n, Measure n) (g : PowerSeries ℚ) (hg : IsEFunction g) (d : ℕ)
    (hli : LinearIndependent ℚ (fun j : Fin (d + 1) => val1 g ^ (j : ℕ))) (ε : ℝ) (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (P : Polynomial ℤ) (H : ℝ), P.natDegree ≤ d → 1 ≤ H →
      (∀ j, |((P.coeff j : ℤ) : ℝ)| ≤ H) → Polynomial.aeval (val1 g) P ≠ 0 →
      κ * H ^ (-((d : ℝ) + ε)) ≤ |Polynomial.aeval (val1 g) P| := by
  obtain ⟨κ, hκ, hk⟩ := pow_measure hM g hg d ε hε
  refine ⟨κ, hκ, fun P H hd hH hc hne => ?_⟩
  have h := hk P H hd hH hc hne
  have e : ((dimPow g d : ℕ) : ℝ) - 1 + ε = (d : ℝ) + ε := by
    rw [dimPow_of_linIndep g d hli, Nat.cast_add, Nat.cast_one]
    ring
  rw [e] at h
  exact h

/-- The same, from the two quoted inputs of Theorem 1. -/
theorem pow_measure_main (hSys : SystemInput) (hMul : MultiplicityInput) (g : PowerSeries ℚ)
    (hg : IsEFunction g) (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (P : Polynomial ℤ) (H : ℝ), P.natDegree ≤ d → 1 ≤ H →
      (∀ j, |((P.coeff j : ℤ) : ℝ)| ≤ H) → Polynomial.aeval (val1 g) P ≠ 0 →
      κ * H ^ (-(((dimPow g d : ℕ) : ℝ) - 1 + ε)) ≤ |Polynomial.aeval (val1 g) P| :=
  pow_measure (main_goal hSys hMul) g hg d ε hε

end EFun

end
