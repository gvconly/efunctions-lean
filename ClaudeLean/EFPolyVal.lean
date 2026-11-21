-- Polynomials in values of E-functions, part 2: polynomials with prescribed monomials.
--   g_1, …, g_m ∈ ℚ[[z]] E-functions, θ = (g_1(1), …, g_m(1)), S a finite set of monomials x^t,
--   t ≠ 0.  For polynomials P ∈ ℤ[x_1, …, x_m] all of whose monomials are 1 or in S:
--   aeval_eq_form      : P(θ) = (constant term) + ∑_{t ∈ S} (coefficient of x^t) · θ^t;
--   dim_monoSetS       : the space spanned by 1 and the θ^t, t ∈ S, has dimension n + 1, n ≤ |S|;
--   poly_measure_supp  : |P(θ)| ≥ κ H^(-n-ε) whenever P(θ) ≠ 0 and all coefficients of P are at
--                        most H ≥ 1 in absolute value; here n + 1 is the dimension over ℚ of the
--                        space spanned by the numbers 1 and θ^t, t ∈ S, and n ≤ |S|.
import Mathlib
import ClaudeLean.EFMonoVal

set_option linter.deprecated false

noncomputable section

namespace EFun

/-- The exponents of the `k`-th element of a finite set `S` of monomials. -/
def expS {m : ℕ} (S : Finset (Fin m →₀ ℕ)) (k : Fin S.card) : Fin m → ℕ :=
  fun i => (S.equivFin.symm k).1 i

/-- The coefficients of `P`: the constant term, then the coefficients of the monomials of `S`. -/
def coefV {m : ℕ} (S : Finset (Fin m →₀ ℕ)) (P : MvPolynomial (Fin m) ℤ) : Fin (S.card + 1) → ℤ :=
  fcons (P.coeff 0) (fun k => P.coeff (S.equivFin.symm k).1)

/-- One term of `P(θ)`, `θ_i = g_i(1)`. -/
def termP {m : ℕ} (g : Fin m → PowerSeries ℚ) (P : MvPolynomial (Fin m) ℤ) (t : Fin m →₀ ℕ) : ℝ :=
  ((P.coeff t : ℤ) : ℝ) * ∏ i, val1 (g i) ^ t i

theorem mono_zero {m : ℕ} (g : Fin m → PowerSeries ℚ) :
    ∏ i, val1 (g i) ^ (0 : Fin m →₀ ℕ) i = 1 :=
  Finset.prod_eq_one (fun i _ => by simp)

theorem termP_zero {m : ℕ} (g : Fin m → PowerSeries ℚ) (P : MvPolynomial (Fin m) ℤ) :
    termP g P 0 = ((P.coeff 0 : ℤ) : ℝ) := by
  unfold termP
  rw [mono_zero g, mul_one]

/-- `P(θ)` as the sum of its terms. -/
theorem aeval_eq_sum {m : ℕ} (g : Fin m → PowerSeries ℚ) (P : MvPolynomial (Fin m) ℤ) :
    MvPolynomial.aeval (fun i => val1 (g i)) P = ∑ t ∈ P.support, termP g P t := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  exact Finset.sum_congr rfl (fun t _ =>
    congrArg (fun y : ℝ => y * ∏ i, val1 (g i) ^ t i)
      (eq_intCast (algebraMap ℤ ℝ) (P.coeff t)))

/-- `P(θ)` as a linear form in `1` and the monomials of `S`. -/
theorem aeval_eq_form {m : ℕ} (g : Fin m → PowerSeries ℚ) (S : Finset (Fin m →₀ ℕ))
    (hS : (0 : Fin m →₀ ℕ) ∉ S) (P : MvPolynomial (Fin m) ℤ)
    (hP : ∀ t ∈ P.support, t = 0 ∨ t ∈ S) :
    ((coefV S P 0 : ℤ) : ℝ)
        + ∑ k : Fin S.card, ((coefV S P k.succ : ℤ) : ℝ) * monoV g (expS S k)
      = MvPolynomial.aeval (fun i => val1 (g i)) P := by
  have hsub : P.support ⊆ insert (0 : Fin m →₀ ℕ) S := by
    intro t ht
    rcases hP t ht with h | h
    · rw [h]
      exact Finset.mem_insert_self 0 S
    · exact Finset.mem_insert_of_mem h
  have h2 : ∑ t ∈ P.support, termP g P t = ∑ t ∈ insert (0 : Fin m →₀ ℕ) S, termP g P t := by
    refine Finset.sum_subset hsub (fun t _ ht => ?_)
    have hc : P.coeff t = 0 := by
      by_contra hne
      exact ht (MvPolynomial.mem_support_iff.mpr hne)
    unfold termP
    rw [hc, Int.cast_zero, zero_mul]
  have h3 : ∑ t ∈ insert (0 : Fin m →₀ ℕ) S, termP g P t
      = termP g P 0 + ∑ t ∈ S, termP g P t :=
    Finset.sum_insert hS
  have h4 : ∑ t ∈ S, termP g P t = ∑ k : Fin S.card, termP g P (S.equivFin.symm k).1 :=
    (Finset.sum_coe_sort S (termP g P)).symm.trans
      (Equiv.sum_comp S.equivFin.symm (fun x : { x // x ∈ S } => termP g P x.1)).symm
  have h5 : MvPolynomial.aeval (fun i => val1 (g i)) P
      = ((P.coeff 0 : ℤ) : ℝ)
        + ∑ k : Fin S.card, termP g P (S.equivFin.symm k).1 := by
    rw [aeval_eq_sum g P, h2, h3, termP_zero g P, h4]
  exact h5.symm

/-- The values of the monomials `1` and `x^t`, `t ∈ S`, at the point `(g_1(1), …, g_m(1))`. -/
def monoSetS {m : ℕ} (g : Fin m → PowerSeries ℚ) (S : Finset (Fin m →₀ ℕ)) : Set ℝ :=
  {x | ∃ t : Fin m →₀ ℕ, (t = 0 ∨ t ∈ S) ∧ x = ∏ i, val1 (g i) ^ t i}

/-- The dimension of the span of `1` and the `θ^t`, `t ∈ S`, from a maximal independent subfamily. -/
theorem finrank_monoSetS {m : ℕ} (g : Fin m → PowerSeries ℚ) (S : Finset (Fin m →₀ ℕ)) {n : ℕ}
    (s : Fin n → Fin S.card) (hI : IndepR (fun i => monoV g (expS S (s i))))
    (hR : ∀ k, RepR (fun i => monoV g (expS S (s i))) (monoV g (expS S k))) :
    Module.finrank ℚ (Submodule.span ℚ (monoSetS g S)) = n + 1 := by
  refine finrank_span_real (fun i => monoV g (expS S (s i))) hI (monoSetS g S) ?_ ?_
  · rintro x ⟨t, ht, rfl⟩
    rcases ht with h0 | ht
    · subst h0
      exact repR_of_eq (mono_zero g).symm (repR_one _)
    · have hk : (S.equivFin.symm (S.equivFin ⟨t, ht⟩)).1 = t :=
        congrArg Subtype.val (S.equivFin.symm_apply_apply ⟨t, ht⟩)
      have hmon : monoV g (expS S (S.equivFin ⟨t, ht⟩)) = ∏ i, val1 (g i) ^ t i :=
        congrArg (fun u : Fin m →₀ ℕ => ∏ i, val1 (g i) ^ u i) hk
      exact repR_of_eq hmon (hR (S.equivFin ⟨t, ht⟩))
  · intro l
    induction l using Fin.cases with
    | zero =>
      have hm : (1 : ℝ) ∈ monoSetS g S := ⟨0, Or.inl rfl, (mono_zero g).symm⟩
      show (1 : ℝ) ∈ Submodule.span ℚ (monoSetS g S)
      exact Submodule.subset_span hm
    | succ i =>
      have hm : monoV g (expS S (s i)) ∈ monoSetS g S :=
        ⟨(S.equivFin.symm (s i)).1, Or.inr (S.equivFin.symm (s i)).2, rfl⟩
      show monoV g (expS S (s i)) ∈ Submodule.span ℚ (monoSetS g S)
      exact Submodule.subset_span hm

/-- The dimension of the span of `1` and the `θ^t`, `t ∈ S`, is `n + 1` with some `n ≤ |S|`. -/
theorem dim_monoSetS {m : ℕ} (g : Fin m → PowerSeries ℚ) (S : Finset (Fin m →₀ ℕ)) :
    ∃ n : ℕ, n ≤ S.card ∧ Module.finrank ℚ (Submodule.span ℚ (monoSetS g S)) = n + 1 := by
  obtain ⟨n, s, hn, hI, hR⟩ := exists_rep S.card (fun k => monoV g (expS S k))
  exact ⟨n, hn, finrank_monoSetS g S s hI hR⟩

/-- **Polynomials with prescribed monomials in values of E-functions.**  Let `g_1, …, g_m ∈ ℚ[[z]]`
be E-functions, `θ_i = g_i(1)`, and `S` a finite set of exponent vectors `t ≠ 0`.  Let `n + 1` be the
dimension over `ℚ` of the space spanned by `1` and the numbers `θ^t`, `t ∈ S`.  For every `ε > 0`
there is `κ > 0` such that `|P(θ)| ≥ κ H^(-n-ε)` for every `P ∈ ℤ[x_1, …, x_m]` whose monomials are
`1` or in `S`, whose coefficients are at most `H` in absolute value (`H ≥ 1`), and with
`P(θ) ≠ 0`. -/
theorem poly_measure_supp (hM : ∀ n, Measure n) {m : ℕ} (g : Fin m → PowerSeries ℚ)
    (hg : ∀ i, IsEFunction (g i)) (S : Finset (Fin m →₀ ℕ)) (hS : (0 : Fin m →₀ ℕ) ∉ S) :
    ∃ n : ℕ, n ≤ S.card ∧ Module.finrank ℚ (Submodule.span ℚ (monoSetS g S)) = n + 1 ∧
      ∀ ε : ℝ, 0 < ε → ∃ κ : ℝ, 0 < κ ∧ ∀ (P : MvPolynomial (Fin m) ℤ) (H : ℝ),
        (∀ t ∈ P.support, t = 0 ∨ t ∈ S) → 1 ≤ H →
        (∀ t : Fin m →₀ ℕ, |((P.coeff t : ℤ) : ℝ)| ≤ H) →
        MvPolynomial.aeval (fun i => val1 (g i)) P ≠ 0 →
        κ * H ^ (-((n : ℝ) + ε)) ≤ |MvPolynomial.aeval (fun i => val1 (g i)) P| := by
  obtain ⟨n, s, hn, hI, hR, hb⟩ := mono_measure hM g hg (expS S)
  refine ⟨n, hn, finrank_monoSetS g S s hI hR, fun ε hε => ?_⟩
  obtain ⟨κ, hκ, hk⟩ := hb ε hε
  refine ⟨κ, hκ, fun P H hP hH hc hne => ?_⟩
  have hw0 : 0 ≤ (n : ℝ) + ε := by
    have h := Nat.cast_nonneg (α := ℝ) n
    linarith
  have hcl : ∀ l, |((coefV S P l : ℤ) : ℝ)| ≤ H := by
    intro l
    induction l using Fin.cases with
    | zero => exact hc 0
    | succ k => exact hc (S.equivFin.symm k).1
  exact bound_transfer (coefV S P) H κ ((n : ℝ) + ε) hκ hw0 hH hcl
    (aeval_eq_form g S hS P hP) (hk (coefV S P)) hne

/-- The same, from the two quoted inputs of Theorem 1. -/
theorem poly_measure_supp_main (hSys : SystemInput) (hMul : MultiplicityInput) {m : ℕ}
    (g : Fin m → PowerSeries ℚ) (hg : ∀ i, IsEFunction (g i)) (S : Finset (Fin m →₀ ℕ))
    (hS : (0 : Fin m →₀ ℕ) ∉ S) :
    ∃ n : ℕ, n ≤ S.card ∧ Module.finrank ℚ (Submodule.span ℚ (monoSetS g S)) = n + 1 ∧
      ∀ ε : ℝ, 0 < ε → ∃ κ : ℝ, 0 < κ ∧ ∀ (P : MvPolynomial (Fin m) ℤ) (H : ℝ),
        (∀ t ∈ P.support, t = 0 ∨ t ∈ S) → 1 ≤ H →
        (∀ t : Fin m →₀ ℕ, |((P.coeff t : ℤ) : ℝ)| ≤ H) →
        MvPolynomial.aeval (fun i => val1 (g i)) P ≠ 0 →
        κ * H ^ (-((n : ℝ) + ε)) ≤ |MvPolynomial.aeval (fun i => val1 (g i)) P| :=
  poly_measure_supp (main_goal hSys hMul) g hg S hS

end EFun

end
