-- The monomial generators of W = Pol_D ⊕ (Pol_{D−1})^n.
--   TupIdx n k D : the pairs (κ, d), d an exponent of degree tdeg D κ (a finite type);
--   monQ (κ, d)  : the tuple with the monomial t^d in the component κ;
--   span_monQ    : they generate W over ℚ[z];
--   fib1, polyPair_one_eq : the value at z = 1 of the pairing G ↦ G(z; ρφ(z)) is G(1; ρ);
--   mono_sep     : a complex combination of the monQ which is killed at z = 1 by all the basic
--                  pairings is zero (a polynomial vanishing at all points is zero).
import Mathlib
import ClaudeLean.EFFin
import ClaudeLean.EFFrame5

set_option linter.deprecated false

noncomputable section

namespace EFun

theorem le_deg {σ : Type*} (d : σ →₀ ℕ) (x : σ) : d x ≤ Finsupp.degree d :=
  Finsupp.le_degree x d

theorem tdeg_le (D : ℕ) {n : ℕ} (κ : Fin (n + 1)) : tdeg D κ ≤ D := by
  unfold tdeg
  split_ifs <;> omega

/-- The index set of the monomial generators of `W`. -/
abbrev TupIdx (n k D : ℕ) : Type :=
  {x : Fin (n + 1) × ((Fin n × Fin k) →₀ ℕ) // Finsupp.degree x.2 = tdeg D x.1}

/-- A code of an index, in a finite type. -/
def tupCode {n k D : ℕ} (x : TupIdx n k D) :
    Fin (n + 1) × ((Fin n × Fin k) → Fin (D + 1)) :=
  (x.1.1, fun y => ⟨x.1.2 y,
    Nat.lt_succ_of_le (((le_deg x.1.2 y).trans (le_of_eq x.2)).trans (tdeg_le D x.1.1))⟩)

theorem tupCode_injective {n k D : ℕ} :
    Function.Injective (tupCode (n := n) (k := k) (D := D)) := by
  intro x y h
  have h1' : (tupCode x).1 = (tupCode y).1 := congrArg Prod.fst h
  have h1 : x.1.1 = y.1.1 := h1'
  have h2 : ∀ z, x.1.2 z = y.1.2 z := by
    intro z
    have h3 : (tupCode x).2 z = (tupCode y).2 z := congrFun (congrArg Prod.snd h) z
    exact congrArg Fin.val h3
  exact Subtype.ext (Prod.ext h1 (Finsupp.ext h2))

instance tupIdx_finite (n k D : ℕ) : Finite (TupIdx n k D) :=
  Finite.of_injective tupCode tupCode_injective

instance tupIdx_fintype (n k D : ℕ) : Fintype (TupIdx n k D) :=
  Fintype.ofFinite _

/-- The tuple with `G` in the component `κ` and `0` elsewhere. -/
def tsingle {n k : ℕ} (κ : Fin (n + 1)) (G : MvPolynomial (Fin n × Fin k) (Polynomial ℚ)) :
    Tup n k :=
  fun κ' => if κ' = κ then G else 0

theorem tsingle_same {n k : ℕ} (κ : Fin (n + 1))
    (G : MvPolynomial (Fin n × Fin k) (Polynomial ℚ)) : tsingle κ G κ = G :=
  if_pos rfl

theorem tsingle_ne {n k : ℕ} (κ : Fin (n + 1))
    (G : MvPolynomial (Fin n × Fin k) (Polynomial ℚ)) {κ' : Fin (n + 1)} (h : κ' ≠ κ) :
    tsingle κ G κ' = 0 :=
  if_neg h

/-- The monomial generators. -/
def monQ {n k D : ℕ} (x : TupIdx n k D) : Tup n k :=
  tsingle x.1.1 (MvPolynomial.monomial x.1.2 1)

theorem monQ_mem {n k D : ℕ} (x : TupIdx n k D) : monQ x ∈ Wmod n k D := by
  rw [mem_Wmod]
  intro κ
  by_cases h : κ = x.1.1
  · rw [h]
    show (tsingle x.1.1 (MvPolynomial.monomial x.1.2 (1 : Polynomial ℚ)) x.1.1).IsHomogeneous
      (tdeg D x.1.1)
    rw [tsingle_same]
    exact MvPolynomial.isHomogeneous_monomial _ x.2
  · show (tsingle x.1.1 (MvPolynomial.monomial x.1.2 (1 : Polynomial ℚ)) κ).IsHomogeneous
      (tdeg D κ)
    rw [tsingle_ne _ _ h]
    intro d hd
    exact (hd (by simp)).elim

/-- A tuple is the sum of its components. -/
theorem sum_tsingle {n k : ℕ} (P : Tup n k) : P = ∑ κ, tsingle κ (P κ) := by
  funext κ'
  rw [Finset.sum_apply]
  have e : ∑ κ, tsingle κ (P κ) κ' = ∑ κ, (if κ' = κ then P κ else 0) :=
    Finset.sum_congr rfl (fun κ _ => rfl)
  rw [e, Finset.sum_ite_eq, if_pos (Finset.mem_univ κ')]

theorem mem_span_monQ {n k D : ℕ} (P : Tup n k) (hP : P ∈ Wmod n k D) :
    P ∈ Submodule.span (Polynomial ℚ) (Set.range (monQ (n := n) (k := k) (D := D))) := by
  have hP' := (mem_Wmod P).mp hP
  have hcomp : ∀ κ : Fin (n + 1), tsingle κ (P κ)
      ∈ Submodule.span (Polynomial ℚ) (Set.range (monQ (n := n) (k := k) (D := D))) := by
    intro κ
    -- the monomials of the component κ
    have hmon : ∀ d ∈ (P κ).support, tsingle κ (MvPolynomial.monomial d ((P κ).coeff d))
        ∈ Submodule.span (Polynomial ℚ) (Set.range (monQ (n := n) (k := k) (D := D))) := by
      intro d hd
      have hdeg : Finsupp.degree d = tdeg D κ := by
        by_contra hne
        exact (MvPolynomial.mem_support_iff.mp hd) ((hP' κ).coeff_eq_zero hne)
      have e : tsingle κ (MvPolynomial.monomial d ((P κ).coeff d))
          = (P κ).coeff d • monQ (⟨(κ, d), hdeg⟩ : TupIdx n k D) := by
        funext κ'
        show (if κ' = κ then MvPolynomial.monomial d ((P κ).coeff d) else 0)
          = (P κ).coeff d • (if κ' = κ then MvPolynomial.monomial d (1 : Polynomial ℚ) else 0)
        by_cases h : κ' = κ
        · rw [if_pos h, if_pos h]
          rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        · rw [if_neg h, if_neg h, smul_zero]
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
    have e2 : tsingle κ (P κ)
        = ∑ d ∈ (P κ).support, tsingle κ (MvPolynomial.monomial d ((P κ).coeff d)) := by
      funext κ'
      rw [Finset.sum_apply]
      show (if κ' = κ then P κ else 0)
        = ∑ d ∈ (P κ).support,
            (if κ' = κ then MvPolynomial.monomial d ((P κ).coeff d) else 0)
      by_cases h : κ' = κ
      · have e3 : ∑ d ∈ (P κ).support,
              (if κ' = κ then MvPolynomial.monomial d ((P κ).coeff d) else 0)
            = ∑ d ∈ (P κ).support, MvPolynomial.monomial d ((P κ).coeff d) :=
          Finset.sum_congr rfl (fun d _ => if_pos h)
        rw [if_pos h, e3]
        exact (MvPolynomial.support_sum_monomial_coeff (P κ)).symm
      · rw [if_neg h]
        exact (Finset.sum_eq_zero (fun d _ => if_neg h)).symm
    rw [e2]
    exact Submodule.sum_mem _ hmon
  rw [sum_tsingle P]
  exact Submodule.sum_mem _ (fun κ _ => hcomp κ)

/-- The monomial generators, enumerated, generate `W`. -/
theorem span_monQ_fin (n k D : ℕ) :
    Submodule.span (Polynomial ℚ) (Set.range
      (fun a : Fin (Fintype.card (TupIdx n k D)) =>
        monQ ((Fintype.equivFin (TupIdx n k D)).symm a))) = Wmod n k D := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, rfl⟩
    exact monQ_mem _
  · intro P hP
    have h1 := mem_span_monQ P hP
    have hle : Submodule.span (Polynomial ℚ) (Set.range (monQ (n := n) (k := k) (D := D)))
        ≤ Submodule.span (Polynomial ℚ) (Set.range
          (fun a : Fin (Fintype.card (TupIdx n k D)) =>
            monQ ((Fintype.equivFin (TupIdx n k D)).symm a))) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, rfl⟩
      exact Submodule.subset_span ⟨Fintype.equivFin (TupIdx n k D) x,
        congrArg monQ (Equiv.symm_apply_apply (Fintype.equivFin (TupIdx n k D)) x)⟩
    exact hle h1

/-! ### Values at `z = 1` -/

/-- The fibre at `z = 1`, with complex coefficients. -/
def fib1 {σ : Type*} : MvPolynomial σ (Polynomial ℚ) →+* MvPolynomial σ ℂ :=
  MvPolynomial.map ((algebraMap ℚ ℂ).comp (Polynomial.evalRingHom 1))

/-- The value at `z = 1` of the pairing `G ↦ G(z ; ρ φ(z))` is `G(1 ; ρ)`. -/
theorem polyPair_one_eq {n k : ℕ} (ρ : Fin n → Fin k → ℂ) (φ : ℂ → Matrix (Fin k) (Fin k) ℂ)
    (h1 : φ 1 = 1) (G : MvPolynomial (Fin n × Fin k) (Polynomial ℚ)) :
    polyPair ρ φ G 1 = MvPolynomial.eval (fun x : Fin n × Fin k => ρ x.1 x.2) (fib1 G) := by
  rw [polyPair_one ρ φ h1 G]
  have h : (evalAt 1 (fun x : Fin n × Fin k => ρ x.1 x.2)).comp cpoly
      = (MvPolynomial.eval (fun x : Fin n × Fin k => ρ x.1 x.2)).comp fib1 := by
    refine MvPolynomial.ringHom_ext (fun p => ?_) (fun x => ?_)
    · show evalAt 1 _ (cpoly (MvPolynomial.C p)) = MvPolynomial.eval _ (fib1 (MvPolynomial.C p))
      rw [cpoly_C, evalAt_C, Polynomial.eval_map, eval₂_one_eq]
      unfold fib1
      rw [MvPolynomial.map_C, MvPolynomial.eval_C]
      rfl
    · show evalAt 1 _ (cpoly (MvPolynomial.X x)) = MvPolynomial.eval _ (fib1 (MvPolynomial.X x))
      rw [cpoly_X, evalAt_X]
      unfold fib1
      rw [MvPolynomial.map_X, MvPolynomial.eval_X]
  exact RingHom.congr_fun h G

theorem fib1_monQ {n k D : ℕ} (x : TupIdx n k D) (κ : Fin (n + 1)) :
    fib1 (monQ x κ) = if κ = x.1.1 then MvPolynomial.monomial x.1.2 (1 : ℂ) else 0 := by
  by_cases h : κ = x.1.1
  · rw [if_pos h, h]
    show fib1 (tsingle x.1.1 (MvPolynomial.monomial x.1.2 (1 : Polynomial ℚ)) x.1.1) = _
    rw [tsingle_same]
    unfold fib1
    rw [MvPolynomial.map_monomial, map_one]
  · rw [if_neg h]
    show fib1 (tsingle x.1.1 (MvPolynomial.monomial x.1.2 (1 : Polynomial ℚ)) κ) = _
    rw [tsingle_ne _ _ h, map_zero]

/-- **Separation.** A complex combination of the monomial generators which all the basic pairings
kill at `z = 1` is zero. -/
theorem mono_sep {n k D : ℕ} (φ : ℂ → Matrix (Fin k) (Fin k) ℂ) (h1 : φ 1 = 1)
    (u : TupIdx n k D → ℂ)
    (h : ∀ (κ : Fin (n + 1)) (ρ : Fin n → Fin k → ℂ),
      ∑ x, polyPair ρ φ (monQ x κ) 1 * u x = 0) : u = 0 := by
  -- the polynomial ∑ u_x · (fibre of the component κ of monQ x) vanishes at every point
  have hΓ : ∀ κ : Fin (n + 1),
      ∑ x : TupIdx n k D, MvPolynomial.C (u x) * fib1 (monQ x κ) = 0 := by
    intro κ
    refine MvPolynomial.funext (fun v => ?_)
    rw [map_sum, map_zero]
    have h2 := h κ (fun i l => v (i, l))
    have e : ∀ x : TupIdx n k D,
        MvPolynomial.eval v (MvPolynomial.C (u x) * fib1 (monQ x κ))
          = polyPair (fun i l => v (i, l)) φ (monQ x κ) 1 * u x := by
      intro x
      have e1 : polyPair (fun i l => v (i, l)) φ (monQ x κ) 1
          = MvPolynomial.eval v (fib1 (monQ x κ)) :=
        polyPair_one_eq (fun i l => v (i, l)) φ h1 (monQ x κ)
      rw [e1, map_mul, MvPolynomial.eval_C, mul_comm]
    exact (Finset.sum_congr rfl (fun x _ => e x)).trans h2
  funext y
  have h3 : (∑ x : TupIdx n k D, MvPolynomial.C (u x) * fib1 (monQ x y.1.1)).coeff y.1.2
      = (0 : MvPolynomial (Fin n × Fin k) ℂ).coeff y.1.2 :=
    congrArg (fun G : MvPolynomial (Fin n × Fin k) ℂ => G.coeff y.1.2) (hΓ y.1.1)
  have hb : ∀ b ∈ (Finset.univ : Finset (TupIdx n k D)), b ≠ y →
      (MvPolynomial.C (u b) * fib1 (monQ b y.1.1)).coeff y.1.2 = 0 := by
    intro b _ hby
    rw [fib1_monQ]
    by_cases hκ : y.1.1 = b.1.1
    · have hne : ¬ b.1.2 = y.1.2 := by
        intro hd
        exact hby (Subtype.ext (Prod.ext hκ.symm hd))
      rw [if_pos hκ, MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial, if_neg hne]
    · rw [if_neg hκ, mul_zero]
      simp
  have hy : (MvPolynomial.C (u y) * fib1 (monQ y y.1.1)).coeff y.1.2 = u y := by
    rw [fib1_monQ, if_pos rfl, MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial,
      if_pos rfl, mul_one]
  have hsum : ∑ x : TupIdx n k D, (MvPolynomial.C (u x) * fib1 (monQ x y.1.1)).coeff y.1.2
      = (MvPolynomial.C (u y) * fib1 (monQ y y.1.1)).coeff y.1.2 :=
    Finset.sum_eq_single y hb (fun hn => (hn (Finset.mem_univ y)).elim)
  have h4 : u y = (0 : MvPolynomial (Fin n × Fin k) ℂ).coeff y.1.2 := by
    rw [MvPolynomial.coeff_sum, hsum, hy] at h3
    exact h3
  simpa using h4

end EFun

end
