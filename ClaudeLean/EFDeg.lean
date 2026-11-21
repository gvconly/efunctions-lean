-- Single-degree spaces.  For a degree j: the exponents of degree j (a finite type, at most (j+1)^(nk)
-- of them), the monomial generators sQ, the orbit set (homogeneous G of degree j with G(z; cφ(z)) ≡ 0),
-- the space AsS of the vectors of values at z = 1 on the monomials of the pairings G ↦ ∑ c_b G(z; ρ_b φ(z))
-- which vanish on the orbit set, and H(j) = dim AsS.   1 ≤ H(j) ≤ (j+1)^(nk); hence, for every ε > 0,
-- (1 − ε) H(D) ≤ H(D − 1) for some D ≥ 2.
import Mathlib
import ClaudeLean.EFConc2
import ClaudeLean.EFGrowth

set_option linter.deprecated false

noncomputable section

namespace EFun

/-- The exponents of degree `j`. -/
abbrev MonIdx (n k j : ℕ) : Type :=
  {d : (Fin n × Fin k) →₀ ℕ // Finsupp.degree d = j}

def monCode {n k j : ℕ} (d : MonIdx n k j) : (Fin n × Fin k) → Fin (j + 1) :=
  fun y => ⟨d.1 y, Nat.lt_succ_of_le ((le_deg d.1 y).trans (le_of_eq d.2))⟩

theorem monCode_injective {n k j : ℕ} :
    Function.Injective (monCode (n := n) (k := k) (j := j)) := by
  intro x y h
  have h2 : ∀ z, x.1 z = y.1 z := by
    intro z
    have h3 : monCode x z = monCode y z := congrFun h z
    exact congrArg Fin.val h3
  exact Subtype.ext (Finsupp.ext h2)

instance monIdx_finite (n k j : ℕ) : Finite (MonIdx n k j) :=
  Finite.of_injective monCode monCode_injective

instance monIdx_fintype (n k j : ℕ) : Fintype (MonIdx n k j) :=
  Fintype.ofFinite _

theorem card_monIdx_le (n k j : ℕ) : Fintype.card (MonIdx n k j) ≤ (j + 1) ^ (n * k) := by
  have h := Fintype.card_le_of_injective (monCode (n := n) (k := k) (j := j)) monCode_injective
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at h
  exact h

/-- The pairings `G ↦ G(z ; ρ φ(z))` on single polynomials. -/
def sBasic {n k : ℕ} (φ : ℂ → Matrix (Fin k) (Fin k) ℂ) (ρ : Fin n → Fin k → ℂ) :
    MvPolynomial (Fin n × Fin k) (Polynomial ℚ) → ℂ → ℂ :=
  fun G z => polyPair ρ φ G z

/-- The monomials of degree `j`, enumerated. -/
def sQ (n k j : ℕ) :
    Fin (Fintype.card (MonIdx n k j)) → MvPolynomial (Fin n × Fin k) (Polynomial ℚ) :=
  fun b => MvPolynomial.monomial ((Fintype.equivFin (MonIdx n k j)).symm b).1 1

/-- The orbit set in degree `j`. -/
def orbSet {n k : ℕ} (c : Fin n → Fin k → ℂ) (φ : ℂ → Matrix (Fin k) (Fin k) ℂ) (j : ℕ) :
    Set (MvPolynomial (Fin n × Fin k) (Polynomial ℚ)) :=
  {G | G.IsHomogeneous j ∧ ∀ z ∈ Disc, polyPair c φ G z = 0}

/-- The values at `z = 1` on the monomials of degree `j` of the pairings which vanish at `1` on the
orbit set. -/
def AsS {n k : ℕ} (c : Fin n → Fin k → ℂ) (φ : ℂ → Matrix (Fin k) (Fin k) ℂ) (j : ℕ) :
    Submodule ℂ (Fin (Fintype.card (MonIdx n k j)) → ℂ) :=
  (pairSpan (sBasic φ) ⊓ vanishAt1 (orbSet c φ j)).map (evalGen (sQ n k j))

/-- `H(j)`. -/
def Hdeg {n k : ℕ} (c : Fin n → Fin k → ℂ) (φ : ℂ → Matrix (Fin k) (Fin k) ℂ) (j : ℕ) : ℕ :=
  Module.finrank ℂ (AsS c φ j)

theorem Hdeg_le {n k : ℕ} (c : Fin n → Fin k → ℂ) (φ : ℂ → Matrix (Fin k) (Fin k) ℂ) (j : ℕ) :
    Hdeg c φ j ≤ (j + 1) ^ (n * k) := by
  have h1 : Module.finrank ℂ (AsS c φ j) ≤ Fintype.card (MonIdx n k j) :=
    (Submodule.finrank_le _).trans (by simp)
  exact h1.trans (card_monIdx_le n k j)

theorem one_le_Hdeg {n k : ℕ} (c : Fin n → Fin k → ℂ) (φ : ℂ → Matrix (Fin k) (Fin k) ℂ)
    (h1 : φ 1 = 1) (hc : ∃ i l, c i l ≠ 0) (j : ℕ) : 1 ≤ Hdeg c φ j := by
  obtain ⟨i, l, hil⟩ := hc
  -- the pairing at the point c is in the space
  have hmem : evalGen (sQ n k j) (sBasic φ c) ∈ AsS c φ j := by
    refine Submodule.mem_map_of_mem (Submodule.mem_inf.mpr
      ⟨Submodule.subset_span (Set.mem_range_self c), ?_⟩)
    refine (mem_vanishAt1 _ _).mpr (fun G hG => ?_)
    have hG' : G.IsHomogeneous j ∧ ∀ z ∈ Disc, polyPair c φ G z = 0 := hG
    exact hG'.2 1 one_mem_Disc
  -- its value on the monomial (t_{i,l})^j is c_{i,l}^j ≠ 0
  have hdeg : Finsupp.degree (Finsupp.single ((i, l) : Fin n × Fin k) j) = j :=
    Finsupp.degree_single (i, l) j
  have he : (Fintype.equivFin (MonIdx n k j)).symm
      (Fintype.equivFin (MonIdx n k j) ⟨Finsupp.single (i, l) j, hdeg⟩)
        = ⟨Finsupp.single (i, l) j, hdeg⟩ := Equiv.symm_apply_apply _ _
  have hQ : sQ n k j (Fintype.equivFin (MonIdx n k j) ⟨Finsupp.single (i, l) j, hdeg⟩)
      = MvPolynomial.monomial (Finsupp.single ((i, l) : Fin n × Fin k) j) (1 : Polynomial ℚ) :=
    congrArg (fun d : MonIdx n k j => MvPolynomial.monomial d.1 (1 : Polynomial ℚ)) he
  have hval' : polyPair c φ (MvPolynomial.monomial (Finsupp.single ((i, l) : Fin n × Fin k) j)
      (1 : Polynomial ℚ)) 1 = (fun x : Fin n × Fin k => c x.1 x.2) (i, l) ^ j := by
    rw [← MvPolynomial.X_pow_eq_monomial, polyPair_one c φ h1, map_pow, cpoly_X, map_pow, evalAt_X]
  have hne : evalGen (sQ n k j) (sBasic φ c) ≠ 0 := by
    intro h0
    have h2 : sBasic φ c (sQ n k j (Fintype.equivFin (MonIdx n k j)
        ⟨Finsupp.single (i, l) j, hdeg⟩)) 1 = 0 :=
      congrFun h0 (Fintype.equivFin (MonIdx n k j) ⟨Finsupp.single (i, l) j, hdeg⟩)
    rw [hQ] at h2
    have h3 : c i l ^ j = 0 := hval'.symm.trans h2
    exact pow_ne_zero j hil h3
  have hlt : (⊥ : Submodule ℂ (Fin (Fintype.card (MonIdx n k j)) → ℂ)) < AsS c φ j := by
    refine lt_of_le_of_ne bot_le (fun heq => ?_)
    have h4 : evalGen (sQ n k j) (sBasic φ c)
        ∈ (⊥ : Submodule ℂ (Fin (Fintype.card (MonIdx n k j)) → ℂ)) := by
      rw [heq]
      exact hmem
    exact hne ((Submodule.mem_bot ℂ).mp h4)
  have hf := Submodule.finrank_lt_finrank_of_lt hlt
  have hb : Module.finrank ℂ (⊥ : Submodule ℂ (Fin (Fintype.card (MonIdx n k j)) → ℂ)) = 0 :=
    finrank_bot ℂ _
  unfold Hdeg
  omega

/-- For every `ε > 0` there is `D ≥ 2` with `(1 − ε) H(D) ≤ H(D − 1)`. -/
theorem exists_good_degree {n k : ℕ} (c : Fin n → Fin k → ℂ)
    (φ : ℂ → Matrix (Fin k) (Fin k) ℂ) (h1 : φ 1 = 1) (hc : ∃ i l, c i l ≠ 0) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ D : ℕ, 2 ≤ D ∧ (1 - ε) * (Hdeg c φ D : ℝ) ≤ (Hdeg c φ (D - 1) : ℝ) :=
  exists_slow_growth (n * k) (fun j => Hdeg c φ j) (fun j => one_le_Hdeg c φ h1 hc j)
    (fun j => Hdeg_le c φ j) ε hε

end EFun

end
