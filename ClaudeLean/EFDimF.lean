-- An upper bound for dim F̄ in the concrete frame:   dim F̄ ≤ H(D).
--   * restricting a pairing on tuples to the tuples (0, …, G, …, 0) gives a pairing on single
--     polynomials; so the restriction res κ maps A(T) into AsS;
--   * for Y in the span of the Y_ρ:  Y(tsingle i.succ G)(1) = ∑_l ξ_l Y(tsingle 0 (t^(i)_l G))(1);
--     so the restriction to the component 0 is injective on F̄.
import Mathlib
import ClaudeLean.EFDimA

set_option linter.deprecated false

noncomputable section

namespace EFun

theorem polyPair_zero {n k : ℕ} (ρ : Fin n → Fin k → ℂ) (φ : ℂ → Matrix (Fin k) (Fin k) ℂ)
    (z : ℂ) : polyPair ρ φ (0 : MvPolynomial (Fin n × Fin k) (Polynomial ℚ)) z = 0 := by
  unfold polyPair
  rw [map_zero, map_zero]

theorem polyPair_X_mul_one {n k : ℕ} (ρ : Fin n → Fin k → ℂ)
    (φ : ℂ → Matrix (Fin k) (Fin k) ℂ) (h1 : φ 1 = 1) (i : Fin n) (l : Fin k)
    (G : MvPolynomial (Fin n × Fin k) (Polynomial ℚ)) :
    polyPair ρ φ (MvPolynomial.X (i, l) * G) 1 = ρ i l * polyPair ρ φ G 1 := by
  have h : polyPair ρ φ (MvPolynomial.X (i, l) * G) 1
      = (fun x : Fin n × Fin k => ρ x.1 x.2) (i, l)
        * evalAt 1 (fun x : Fin n × Fin k => ρ x.1 x.2) (cpoly G) := by
    rw [polyPair_one ρ φ h1, map_mul, cpoly_X, map_mul, evalAt_X]
  rw [polyPair_one ρ φ h1 G]
  exact h

/-- Unpacking membership in the image under `evalGen` (stated with all types explicit). -/
theorem exists_of_mem_map_evalGen {M : Type*} {s : ℕ} (Q : Fin s → M)
    (P : Submodule ℂ (M → ℂ → ℂ)) (x : Fin s → ℂ) (hx : x ∈ P.map (evalGen Q)) :
    ∃ R ∈ P, evalGen Q R = x :=
  Submodule.mem_map.mp hx

/-- A function on tuples, applied to the tuples with a single nonzero component `κ`. -/
def tsL {n k : ℕ} (κ : Fin (n + 1)) :
    (Tup n k → ℂ → ℂ) →ₗ[ℂ] (MvPolynomial (Fin n × Fin k) (Polynomial ℚ) → ℂ → ℂ) where
  toFun := fun R G z => R (tsingle κ G) z
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

namespace CData

variable {n k : ℕ} (A : CData n k) (D : ℕ) (hD : 2 ≤ D)

/-- `F̄` for the concrete frame, as a subspace of `ℂ^s`, `s = card (TupIdx n k D)`. -/
def FB : Submodule ℂ (Fin (Fintype.card (TupIdx n k D)) → ℂ) :=
  (A.frame D hD).Fbar

/-- The elements of `F` vanish at `1` on `T`. -/
theorem frame_hF :
    (A.frame D hD).F ≤ Rsp (A.frame D hD).basic ((A.frame D hD).T : Set (Tup n k)) := by
  intro Y hY
  have hY' : Y ∈ Submodule.span ℂ (Set.range A.Yρ) ⊓ vanishAt1 (A.Tset D) := hY
  obtain ⟨hY1, hY2⟩ := Submodule.mem_inf.mp hY'
  have hle : Submodule.span ℂ (Set.range A.Yρ) ≤ pairSpan (A.frame D hD).basic := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨ρ, rfl⟩
    exact A.Yρ_mem D hD ρ
  refine (mem_Rsp _ _ Y).mpr ⟨hle hY1, fun a ha => ?_⟩
  exact (mem_vanishAt1 _ Y).mp hY2 a ((A.mem_frame_T D hD a).mp ha)

/-- The restriction of a combination of basic pairings to a component is a combination of the
pairings on single polynomials. -/
theorem ts_mem (κ : Fin (n + 1)) {R : Tup n k → ℂ → ℂ}
    (hR : R ∈ pairSpan (A.frame D hD).basic) :
    (fun (G : MvPolynomial (Fin n × Fin k) (Polynomial ℚ)) (z : ℂ) => R (tsingle κ G) z)
      ∈ pairSpan (sBasic A.φ) := by
  have key : ∀ i : Fin (n + 1) × (Fin n → Fin k → ℂ),
      (fun (G : MvPolynomial (Fin n × Fin k) (Polynomial ℚ)) (z : ℂ) =>
        polyPair i.2 A.φ (tsingle κ G i.1) z) ∈ pairSpan (sBasic A.φ) := by
    rintro ⟨κ', ρ⟩
    show (fun (G : MvPolynomial (Fin n × Fin k) (Polynomial ℚ)) (z : ℂ) =>
        polyPair ρ A.φ (tsingle κ G κ') z) ∈ pairSpan (sBasic A.φ)
    by_cases h : κ' = κ
    · have e : (fun (G : MvPolynomial (Fin n × Fin k) (Polynomial ℚ)) (z : ℂ) =>
          polyPair ρ A.φ (tsingle κ G κ') z) = sBasic A.φ ρ := by
        funext G z
        show polyPair ρ A.φ (tsingle κ G κ') z = polyPair ρ A.φ G z
        rw [h, tsingle_same]
      have hs : sBasic A.φ ρ ∈ pairSpan (sBasic A.φ) :=
        Submodule.subset_span (Set.mem_range_self ρ)
      exact Eq.mpr (congrArg (fun R : MvPolynomial (Fin n × Fin k) (Polynomial ℚ) → ℂ → ℂ =>
        R ∈ pairSpan (sBasic A.φ)) e) hs
    · have e : (fun (G : MvPolynomial (Fin n × Fin k) (Polynomial ℚ)) (z : ℂ) =>
          polyPair ρ A.φ (tsingle κ G κ') z) = 0 := by
        funext G z
        show polyPair ρ A.φ (tsingle κ G κ') z = 0
        rw [tsingle_ne _ _ h, polyPair_zero]
      have hs : (0 : MvPolynomial (Fin n × Fin k) (Polynomial ℚ) → ℂ → ℂ)
          ∈ pairSpan (sBasic A.φ) := Submodule.zero_mem _
      exact Eq.mpr (congrArg (fun R : MvPolynomial (Fin n × Fin k) (Polynomial ℚ) → ℂ → ℂ =>
        R ∈ pairSpan (sBasic A.φ)) e) hs
  have hle : pairSpan (A.frame D hD).basic ≤ (pairSpan (sBasic A.φ)).comap (tsL κ) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact key i
  have h1 : tsL κ R ∈ pairSpan (sBasic A.φ) := hle hR
  exact h1

/-- A polynomial of the orbit set, placed in a component of the right degree, is in `T`. -/
theorem tsingle_mem_T (κ : Fin (n + 1)) {j : ℕ} (h : tdeg D κ = j)
    {G : MvPolynomial (Fin n × Fin k) (Polynomial ℚ)} (hG : G ∈ orbSet A.cC A.φ j) :
    tsingle κ G ∈ (A.frame D hD).T := by
  have hG' : G.IsHomogeneous j ∧ ∀ z ∈ Disc, polyPair A.cC A.φ G z = 0 := hG
  refine (A.mem_frame_T D hD _).mpr ?_
  have hW : tsingle κ G ∈ Wmod n k D := by
    rw [mem_Wmod]
    intro κ'
    by_cases hκ : κ' = κ
    · rw [hκ, tsingle_same, h]
      exact hG'.1
    · rw [tsingle_ne _ _ hκ]
      intro d hd
      exact (hd (by simp)).elim
  have hv : ∀ κ' : Fin (n + 1), ∀ z ∈ Disc, polyPair A.cC A.φ (tsingle κ G κ') z = 0 := by
    intro κ' z hz
    by_cases hκ : κ' = κ
    · rw [hκ, tsingle_same]
      exact hG'.2 z hz
    · rw [tsingle_ne _ _ hκ, polyPair_zero]
  exact ⟨hW, hv⟩

/-- The restriction to a component maps `A(T)` into `AsS`. -/
theorem res_mem (κ : Fin (n + 1)) {j : ℕ} (h : tdeg D κ = j)
    (x : Fin (Fintype.card (TupIdx n k D)) → ℂ) (hx : x ∈ A.AT D hD) :
    res κ h x ∈ AsS A.cC A.φ j := by
  have hx' : x ∈ (Rsp (A.frame D hD).basic ((A.frame D hD).T : Set (Tup n k))).map
      (evalGen (A.frame D hD).Q) := hx
  obtain ⟨R, hR, hRx⟩ := exists_of_mem_map_evalGen (A.frame D hD).Q
    (Rsp (A.frame D hD).basic ((A.frame D hD).T : Set (Tup n k))) x hx'
  have hR' := (mem_Rsp _ _ R).mp hR
  have hmem : (fun (G : MvPolynomial (Fin n × Fin k) (Polynomial ℚ)) (z : ℂ) =>
      R (tsingle κ G) z) ∈ pairSpan (sBasic A.φ) ⊓ vanishAt1 (orbSet A.cC A.φ j) := by
    refine Submodule.mem_inf.mpr ⟨A.ts_mem D hD κ hR'.1, ?_⟩
    refine (mem_vanishAt1 _ _).mpr (fun G hG => ?_)
    exact hR'.2 (tsingle κ G) (A.tsingle_mem_T D hD κ h hG)
  have he : evalGen (sQ n k j) (fun (G : MvPolynomial (Fin n × Fin k) (Polynomial ℚ)) (z : ℂ) =>
      R (tsingle κ G) z) = res κ h x := by
    funext b
    have hxb : x (inIdx κ h b)
        = R (monQ ((Fintype.equivFin (TupIdx n k D)).symm (inIdx κ h b))) 1 :=
      (congrFun hRx (inIdx κ h b)).symm
    show R (tsingle κ (sQ n k j b)) 1 = x (inIdx κ h b)
    rw [hxb, monQ_inIdx]
  rw [← he]
  exact Submodule.mem_map_of_mem hmem

/-! ### The pairings `Y_ρ` on tuples with a single component -/

theorem Yρ_tsingle_zero (ρ : Fin n → Fin k → ℂ)
    (H : MvPolynomial (Fin n × Fin k) (Polynomial ℚ)) (z : ℂ) :
    A.Yρ ρ (tsingle (0 : Fin (n + 1)) H) z = polyPair ρ A.φ H z := by
  show polyPair ρ A.φ (tsingle (0 : Fin (n + 1)) H 0) z
    + ∑ i : Fin n, (∑ l, ρ i l * A.ξ l) * polyPair ρ A.φ (tsingle (0 : Fin (n + 1)) H i.succ) z
      = polyPair ρ A.φ H z
  have e : ∑ i : Fin n,
      (∑ l, ρ i l * A.ξ l) * polyPair ρ A.φ (tsingle (0 : Fin (n + 1)) H i.succ) z = 0 :=
    Finset.sum_eq_zero (fun i _ => by
      rw [tsingle_ne _ _ (Fin.succ_ne_zero i), polyPair_zero, mul_zero])
  rw [e, add_zero, tsingle_same]

theorem Yρ_tsingle_succ (ρ : Fin n → Fin k → ℂ) (i : Fin n)
    (G : MvPolynomial (Fin n × Fin k) (Polynomial ℚ)) (z : ℂ) :
    A.Yρ ρ (tsingle i.succ G) z = (∑ l, ρ i l * A.ξ l) * polyPair ρ A.φ G z := by
  show polyPair ρ A.φ (tsingle i.succ G 0) z
    + ∑ i' : Fin n, (∑ l, ρ i' l * A.ξ l) * polyPair ρ A.φ (tsingle i.succ G i'.succ) z
      = (∑ l, ρ i l * A.ξ l) * polyPair ρ A.φ G z
  have e0 : polyPair ρ A.φ (tsingle i.succ G 0) z = 0 := by
    rw [tsingle_ne _ _ (Fin.succ_ne_zero i).symm, polyPair_zero]
  have e1 : ∑ i' : Fin n,
      (∑ l, ρ i' l * A.ξ l) * polyPair ρ A.φ (tsingle i.succ G i'.succ) z
        = (∑ l, ρ i l * A.ξ l) * polyPair ρ A.φ (tsingle i.succ G i.succ) z := by
    refine Finset.sum_eq_single i (fun i' _ hne => ?_) (fun hn => (hn (Finset.mem_univ i)).elim)
    show (∑ l, ρ i' l * A.ξ l) * polyPair ρ A.φ (tsingle i.succ G i'.succ) z = 0
    have hs : i'.succ ≠ i.succ := fun he => hne (Fin.succ_injective _ he)
    rw [tsingle_ne _ _ hs, polyPair_zero, mul_zero]
  rw [e0, e1, zero_add, tsingle_same]

/-- The functions `Y` with `Y(tsingle i.succ G)(1) = ∑_l ξ_l Y(tsingle 0 (t^(i)_l G))(1)`. -/
def starSub : Submodule ℂ (Tup n k → ℂ → ℂ) where
  carrier := {Y | ∀ (i : Fin n) (G : MvPolynomial (Fin n × Fin k) (Polynomial ℚ)),
    Y (tsingle i.succ G) 1
      = ∑ l, A.ξ l * Y (tsingle (0 : Fin (n + 1)) (MvPolynomial.X (i, l) * G)) 1}
  add_mem' := by
    intro Y1 Y2 h1 h2 i G
    have h1' : ∀ (i : Fin n) (G : MvPolynomial (Fin n × Fin k) (Polynomial ℚ)),
        Y1 (tsingle i.succ G) 1
          = ∑ l, A.ξ l * Y1 (tsingle (0 : Fin (n + 1)) (MvPolynomial.X (i, l) * G)) 1 := h1
    have h2' : ∀ (i : Fin n) (G : MvPolynomial (Fin n × Fin k) (Polynomial ℚ)),
        Y2 (tsingle i.succ G) 1
          = ∑ l, A.ξ l * Y2 (tsingle (0 : Fin (n + 1)) (MvPolynomial.X (i, l) * G)) 1 := h2
    show Y1 (tsingle i.succ G) 1 + Y2 (tsingle i.succ G) 1
      = ∑ l, A.ξ l * (Y1 (tsingle (0 : Fin (n + 1)) (MvPolynomial.X (i, l) * G)) 1
          + Y2 (tsingle (0 : Fin (n + 1)) (MvPolynomial.X (i, l) * G)) 1)
    rw [h1' i G, h2' i G, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun l _ => (mul_add _ _ _).symm)
  zero_mem' := by
    intro i G
    show (0 : ℂ) = ∑ l, A.ξ l * (0 : ℂ)
    exact (Finset.sum_eq_zero (fun l _ => mul_zero _)).symm
  smul_mem' := by
    intro a Y h i G
    have h' : ∀ (i : Fin n) (G : MvPolynomial (Fin n × Fin k) (Polynomial ℚ)),
        Y (tsingle i.succ G) 1
          = ∑ l, A.ξ l * Y (tsingle (0 : Fin (n + 1)) (MvPolynomial.X (i, l) * G)) 1 := h
    show a * Y (tsingle i.succ G) 1
      = ∑ l, A.ξ l * (a * Y (tsingle (0 : Fin (n + 1)) (MvPolynomial.X (i, l) * G)) 1)
    rw [h' i G, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun l _ => mul_left_comm _ _ _)

theorem Ysp_le_star : Submodule.span ℂ (Set.range A.Yρ) ≤ A.starSub := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨ρ, rfl⟩
  show ∀ (i : Fin n) (G : MvPolynomial (Fin n × Fin k) (Polynomial ℚ)),
    A.Yρ ρ (tsingle i.succ G) 1
      = ∑ l, A.ξ l * A.Yρ ρ (tsingle (0 : Fin (n + 1)) (MvPolynomial.X (i, l) * G)) 1
  intro i G
  have e : ∀ l, A.Yρ ρ (tsingle (0 : Fin (n + 1)) (MvPolynomial.X (i, l) * G)) 1
      = ρ i l * polyPair ρ A.φ G 1 := fun l => by
    rw [A.Yρ_tsingle_zero ρ _ 1, polyPair_X_mul_one ρ A.φ A.hφ1 i l G]
  have e2 : ∑ l, A.ξ l * A.Yρ ρ (tsingle (0 : Fin (n + 1)) (MvPolynomial.X (i, l) * G)) 1
      = ∑ l, ρ i l * A.ξ l * polyPair ρ A.φ G 1 :=
    Finset.sum_congr rfl (fun l _ => by rw [e l]; ring)
  show A.Yρ ρ (tsingle i.succ G) 1
    = ∑ l, A.ξ l * A.Yρ ρ (tsingle (0 : Fin (n + 1)) (MvPolynomial.X (i, l) * G)) 1
  rw [e2, A.Yρ_tsingle_succ ρ i G 1, Finset.sum_mul]

/-- **`dim F̄ ≤ H(D)`.** -/
theorem finrank_Fbar_le :
    Module.finrank ℂ (A.frame D hD).Fbar ≤ Hdeg A.cC A.φ D := by
  have hFA : A.FB D hD ≤ A.AT D hD := by
    show Submodule.map (evalGen (A.frame D hD).Q) (A.frame D hD).F
      ≤ Submodule.map (evalGen (A.frame D hD).Q)
          (Rsp (A.frame D hD).basic ((A.frame D hD).T : Set (Tup n k)))
    exact Submodule.map_mono (A.frame_hF D hD)
  -- the restriction to the component 0 is injective on F̄
  have hk : ∀ x ∈ A.FB D hD, res (0 : Fin (n + 1)) (tdeg_zero D n) x = 0 →
      x ∈ (⊥ : Submodule ℂ (Fin (Fintype.card (TupIdx n k D)) → ℂ)) := by
    intro x hx hres
    have hx' : x ∈ (A.frame D hD).F.map (evalGen (A.frame D hD).Q) := hx
    obtain ⟨Y, hY, hYx⟩ := exists_of_mem_map_evalGen (A.frame D hD).Q (A.frame D hD).F x hx'
    have hY' : Y ∈ Submodule.span ℂ (Set.range A.Yρ) ⊓ vanishAt1 (A.Tset D) := hY
    have hstar : ∀ (i : Fin n) (G : MvPolynomial (Fin n × Fin k) (Polynomial ℚ)),
        Y (tsingle i.succ G) 1
          = ∑ l, A.ξ l * Y (tsingle (0 : Fin (n + 1)) (MvPolynomial.X (i, l) * G)) 1 :=
      A.Ysp_le_star (Submodule.mem_inf.mp hY').1
    have hval : ∀ a : Fin (Fintype.card (TupIdx n k D)),
        x a = Y (monQ ((Fintype.equivFin (TupIdx n k D)).symm a)) 1 :=
      fun a => (congrFun hYx a).symm
    -- the values on the monomials of degree D in the component 0 vanish
    have hmon0 : ∀ d : (Fin n × Fin k) →₀ ℕ, Finsupp.degree d = D →
        Y (tsingle (0 : Fin (n + 1)) (MvPolynomial.monomial d (1 : Polynomial ℚ))) 1 = 0 := by
      intro d hd
      have he : (Fintype.equivFin (MonIdx n k D)).symm
          (Fintype.equivFin (MonIdx n k D) ⟨d, hd⟩) = ⟨d, hd⟩ := Equiv.symm_apply_apply _ _
      have hQ : sQ n k D (Fintype.equivFin (MonIdx n k D) ⟨d, hd⟩)
          = MvPolynomial.monomial d (1 : Polynomial ℚ) :=
        congrArg (fun d' : MonIdx n k D => MvPolynomial.monomial d'.1 (1 : Polynomial ℚ)) he
      have h3 : x (inIdx (0 : Fin (n + 1)) (tdeg_zero D n)
          (Fintype.equivFin (MonIdx n k D) ⟨d, hd⟩)) = 0 :=
        congrFun hres (Fintype.equivFin (MonIdx n k D) ⟨d, hd⟩)
      rw [hval, monQ_inIdx, hQ] at h3
      exact h3
    refine (Submodule.mem_bot ℂ).mpr ?_
    funext a
    show x a = 0
    have hgoal : ∀ y : TupIdx n k D, Y (monQ y) 1 = 0 := by
      rintro ⟨⟨κ, d⟩, hd⟩
      have hd' : Finsupp.degree d = tdeg D κ := hd
      show Y (tsingle κ (MvPolynomial.monomial d (1 : Polynomial ℚ))) 1 = 0
      rcases Fin.eq_zero_or_eq_succ κ with h | ⟨i, h⟩
      · subst h
        exact hmon0 d (hd'.trans (tdeg_zero D n))
      · subst h
        rw [hstar i (MvPolynomial.monomial d (1 : Polynomial ℚ))]
        refine Finset.sum_eq_zero (fun l _ => ?_)
        have e : (MvPolynomial.X (i, l) : MvPolynomial (Fin n × Fin k) (Polynomial ℚ))
            * MvPolynomial.monomial d (1 : Polynomial ℚ)
              = MvPolynomial.monomial (Finsupp.single (i, l) 1 + d) (1 : Polynomial ℚ) := by
          show MvPolynomial.monomial (Finsupp.single (i, l) 1) (1 : Polynomial ℚ)
            * MvPolynomial.monomial d (1 : Polynomial ℚ) = _
          rw [MvPolynomial.monomial_mul, mul_one]
        have hdeg : Finsupp.degree (Finsupp.single ((i, l) : Fin n × Fin k) 1 + d) = D := by
          rw [map_add, Finsupp.degree_single, hd', tdeg_succ D i]
          omega
        rw [e, hmon0 _ hdeg, mul_zero]
    rw [hval a]
    exact hgoal _
  have hz : ∀ x ∈ (⊥ : Submodule ℂ (Fin (Fintype.card (TupIdx n k D)) → ℂ)),
      res (0 : Fin (n + 1)) (tdeg_zero D n) x = 0 := by
    intro x hx
    rw [(Submodule.mem_bot ℂ).mp hx, map_zero]
  have hfr := finrank_eq_map_add (res (0 : Fin (n + 1)) (tdeg_zero D n)) (A.FB D hD) ⊥ hk
    bot_le hz
  have hsub : (A.FB D hD).map (res (0 : Fin (n + 1)) (tdeg_zero D n)) ≤ AsS A.cC A.φ D := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.mp hy
    rw [← hxy]
    exact A.res_mem D hD 0 (tdeg_zero D n) x (hFA hx)
  have hm := Submodule.finrank_mono hsub
  have hb : Module.finrank ℂ (⊥ : Submodule ℂ (Fin (Fintype.card (TupIdx n k D)) → ℂ)) = 0 :=
    finrank_bot ℂ _
  show Module.finrank ℂ (A.FB D hD) ≤ Hdeg A.cC A.φ D
  unfold Hdeg
  omega

end CData

end EFun

end
