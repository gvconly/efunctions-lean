-- Polynomials in values of E-functions, part 3: polynomials of bounded total degree.
--   g_1, …, g_m ∈ ℚ[[z]] E-functions, θ = (g_1(1), …, g_m(1)), d ≥ 0.
--   dimMono g d  : the dimension D over ℚ of the space spanned by the numbers θ^t, |t| ≤ d;
--   poly_measure : |P(θ)| ≥ κ H^(-(D-1)-ε) for every P ∈ ℤ[x_1, …, x_m] of total degree ≤ d with
--                  P(θ) ≠ 0 and coefficients at most H ≥ 1 in absolute value.
import Mathlib
import ClaudeLean.EFPolyVal

set_option linter.deprecated false

noncomputable section

namespace EFun

/-- All exponent vectors `t` with `t_i ≤ d` for every `i`. -/
def boxFs (m d : ℕ) : Finset (Fin m →₀ ℕ) :=
  (Finset.univ : Finset (Fin m → Fin (d + 1))).image
    (fun f => Finsupp.equivFunOnFinite.symm (fun i => ((f i : Fin (d + 1)) : ℕ)))

theorem mem_boxFs {m d : ℕ} (t : Fin m →₀ ℕ) (h : ∀ i, t i ≤ d) : t ∈ boxFs m d := by
  unfold boxFs
  refine Finset.mem_image.mpr ⟨fun i => ⟨t i, Nat.lt_succ_of_le (h i)⟩, Finset.mem_univ _, ?_⟩
  ext i
  rfl

/-- The exponent vectors `t ≠ 0` with `t_1 + … + t_m ≤ d`. -/
def degFs (m d : ℕ) : Finset (Fin m →₀ ℕ) :=
  (boxFs m d).filter (fun t => t ≠ 0 ∧ ∑ i, t i ≤ d)

theorem zero_notMem_degFs (m d : ℕ) : (0 : Fin m →₀ ℕ) ∉ degFs m d := by
  intro h
  exact (Finset.mem_filter.mp h).2.1 rfl

theorem coord_le_of_sum_le {m d : ℕ} (t : Fin m →₀ ℕ) (h : ∑ i, t i ≤ d) (i : Fin m) :
    t i ≤ d :=
  (Finset.single_le_sum (f := fun j => t j) (fun j _ => Nat.zero_le (t j))
    (Finset.mem_univ i)).trans h

theorem mem_degFs {m d : ℕ} (t : Fin m →₀ ℕ) (h0 : t ≠ 0) (h : ∑ i, t i ≤ d) :
    t ∈ degFs m d :=
  Finset.mem_filter.mpr ⟨mem_boxFs t (coord_le_of_sum_le t h), h0, h⟩

/-- The monomials of a polynomial of total degree `≤ d`. -/
theorem supp_of_totalDegree {m d : ℕ} (P : MvPolynomial (Fin m) ℤ) (hd : P.totalDegree ≤ d) :
    ∀ t ∈ P.support, t = 0 ∨ t ∈ degFs m d := by
  intro t ht
  by_cases h0 : t = 0
  · exact Or.inl h0
  · have h1 : (t.sum fun _ k => k) ≤ P.totalDegree := MvPolynomial.le_totalDegree ht
    have h2 : (t.sum fun _ k => k) = ∑ i, t i :=
      Finsupp.sum_fintype t (fun _ k => k) (fun _ => rfl)
    exact Or.inr (mem_degFs t h0 ((le_of_eq h2.symm).trans (h1.trans hd)))

/-- The values at `(g_1(1), …, g_m(1))` of the monomials of total degree `≤ d`. -/
def monoSet {m : ℕ} (g : Fin m → PowerSeries ℚ) (d : ℕ) : Set ℝ :=
  {x | ∃ t : Fin m →₀ ℕ, ∑ i, t i ≤ d ∧ x = ∏ i, val1 (g i) ^ t i}

theorem monoSet_eq {m : ℕ} (g : Fin m → PowerSeries ℚ) (d : ℕ) :
    monoSet g d = monoSetS g (degFs m d) := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    by_cases h0 : t = 0
    · exact ⟨t, Or.inl h0, rfl⟩
    · exact ⟨t, Or.inr (mem_degFs t h0 ht), rfl⟩
  · rintro ⟨t, ht, rfl⟩
    rcases ht with h0 | ht
    · refine ⟨t, ?_, rfl⟩
      rw [h0]
      simp
    · exact ⟨t, (Finset.mem_filter.mp ht).2.2, rfl⟩

/-- The dimension over `ℚ` of the space spanned by the monomials of total degree `≤ d` in the numbers
`g_1(1), …, g_m(1)`. -/
def dimMono {m : ℕ} (g : Fin m → PowerSeries ℚ) (d : ℕ) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ (monoSet g d))

/-- **Polynomials in values of E-functions.**  Let `g_1, …, g_m ∈ ℚ[[z]]` be E-functions,
`θ_i = g_i(1)`, `d ≥ 0`, and let `D` be the dimension over `ℚ` of the space spanned by the monomials
of total degree `≤ d` in `θ_1, …, θ_m`.  For every `ε > 0` there is `κ > 0` such that
`|P(θ_1, …, θ_m)| ≥ κ H^(-(D-1)-ε)` for every `P ∈ ℤ[x_1, …, x_m]` of total degree `≤ d` with
coefficients at most `H` in absolute value (`H ≥ 1`) and with `P(θ) ≠ 0`. -/
theorem poly_measure (hM : ∀ n, Measure n) {m : ℕ} (g : Fin m → PowerSeries ℚ)
    (hg : ∀ i, IsEFunction (g i)) (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (P : MvPolynomial (Fin m) ℤ) (H : ℝ), P.totalDegree ≤ d → 1 ≤ H →
      (∀ t : Fin m →₀ ℕ, |((P.coeff t : ℤ) : ℝ)| ≤ H) →
      MvPolynomial.aeval (fun i => val1 (g i)) P ≠ 0 →
      κ * H ^ (-(((dimMono g d : ℕ) : ℝ) - 1 + ε))
        ≤ |MvPolynomial.aeval (fun i => val1 (g i)) P| := by
  obtain ⟨n, -, hdim, hb⟩ := poly_measure_supp hM g hg (degFs m d) (zero_notMem_degFs m d)
  have hD : dimMono g d = n + 1 := by
    unfold dimMono
    rw [monoSet_eq g d]
    exact hdim
  obtain ⟨κ, hκ, hk⟩ := hb ε hε
  refine ⟨κ, hκ, fun P H hd hH hc hne => ?_⟩
  have h := hk P H (supp_of_totalDegree P hd) hH hc hne
  have e : ((dimMono g d : ℕ) : ℝ) - 1 + ε = (n : ℝ) + ε := by
    rw [hD, Nat.cast_add, Nat.cast_one]
    ring
  rw [e]
  exact h

/-- The dimension `D` is at least `1` and at most the number of monomials of degree `≤ d`. -/
theorem dimMono_le {m : ℕ} (g : Fin m → PowerSeries ℚ) (d : ℕ) :
    1 ≤ dimMono g d ∧ dimMono g d ≤ (degFs m d).card + 1 := by
  obtain ⟨n, hn, hdim⟩ := dim_monoSetS g (degFs m d)
  have hD : dimMono g d = n + 1 := by
    unfold dimMono
    rw [monoSet_eq g d]
    exact hdim
  rw [hD]
  exact ⟨Nat.le_add_left 1 n, Nat.add_le_add_right hn 1⟩

/-- **Polynomials in values of E-functions, from the two quoted inputs of Theorem 1.** -/
theorem poly_measure_main (hSys : SystemInput) (hMul : MultiplicityInput) {m : ℕ}
    (g : Fin m → PowerSeries ℚ) (hg : ∀ i, IsEFunction (g i)) (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (P : MvPolynomial (Fin m) ℤ) (H : ℝ), P.totalDegree ≤ d → 1 ≤ H →
      (∀ t : Fin m →₀ ℕ, |((P.coeff t : ℤ) : ℝ)| ≤ H) →
      MvPolynomial.aeval (fun i => val1 (g i)) P ≠ 0 →
      κ * H ^ (-(((dimMono g d : ℕ) : ℝ) - 1 + ε))
        ≤ |MvPolynomial.aeval (fun i => val1 (g i)) P| :=
  poly_measure (main_goal hSys hMul) g hg d ε hε

end EFun

end
