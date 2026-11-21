-- The slope bound.   W itself is admissible, with r(W) = dim A(T) and e(W) = dim F̄; so the maximal
-- slope is at least dim A(T) / dim F̄.  In the concrete frame, dim A(T) ≥ H(D) + n H(D − 1) and
-- dim F̄ ≤ H(D); with a degree D such that (1 − ε) H(D) ≤ H(D − 1) this gives
--     r(N*) ≥ (1 + n (1 − ε)) e(N*).
import Mathlib
import ClaudeLean.EFDimF

set_option linter.deprecated false

noncomputable section

namespace EFun

namespace Frame

variable {M : Type} [AddCommGroup M] [Module (Polynomial ℚ) M] (X : Frame M)

/-- `W` as an admissible module: cut out by the empty set of pairings. -/
def Wtop : Submodule (Polynomial ℚ) M := X.Nof ∅ (Set.empty_subset _)

theorem mem_Wtop (a : M) : a ∈ X.Wtop ↔ a ∈ X.W := by
  have h : a ∈ X.Wtop
      ↔ a ∈ X.W ∧ ∀ R ∈ (∅ : Set (M → ℂ → ℂ)), ∀ z ∈ Disc, R a z = 0 := Iff.rfl
  rw [h]
  constructor
  · intro h1
    exact h1.1
  · intro h1
    exact ⟨h1, fun R hR => ((Set.mem_empty_iff_false R).mp hR).elim⟩

theorem Wtop_adm (hX : X.Ok) : X.IsAdm X.Wtop := by
  show (∃ (𝒬 : Set (M → ℂ → ℂ)) (h𝒬 : 𝒬 ⊆ Rsp X.basic (X.T : Set M)), X.Wtop = X.Nof 𝒬 h𝒬)
    ∧ ¬ X.Wtop ≤ X.T
  refine ⟨⟨∅, Set.empty_subset _, rfl⟩, fun hle => hX.hne ?_⟩
  intro a ha
  exact hle ((X.mem_Wtop a).mpr ha)

/-- A pairing which vanishes at `1` on `W` vanishes at `1` on the generators: `A(W) = 0`. -/
theorem Asp_Wtop : Asp X.basic X.Q (X.Wtop : Set M) = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr ?_
  intro x hx
  obtain ⟨R, hR, hRx⟩ := Submodule.mem_map.mp hx
  have hR' := (mem_Rsp X.basic (X.Wtop : Set M) R).mp hR
  rw [← hRx]
  funext a
  have hQW : X.Q a ∈ X.W := Submodule.subset_span (Set.mem_range_self a)
  have hQ : X.Q a ∈ X.Wtop := (X.mem_Wtop (X.Q a)).mpr hQW
  show R (X.Q a) 1 = 0
  exact hR'.2 (X.Q a) hQ

theorem rN_Wtop : X.rN X.Wtop = Module.finrank ℂ (Asp X.basic X.Q (X.T : Set M)) := by
  have h : Module.finrank ℂ (Asp X.basic X.Q (X.Wtop : Set M)) = 0 := by
    rw [X.Asp_Wtop]
    exact finrank_bot ℂ _
  show Module.finrank ℂ (Asp X.basic X.Q (X.T : Set M))
    - Module.finrank ℂ (Asp X.basic X.Q (X.Wtop : Set M))
      = Module.finrank ℂ (Asp X.basic X.Q (X.T : Set M))
  rw [h, Nat.sub_zero]

theorem eN_Wtop : X.eN X.Wtop = Module.finrank ℂ X.Fbar := by
  have h : Module.finrank ℂ
      (X.Fbar ⊓ Asp X.basic X.Q (X.Wtop : Set M) : Submodule ℂ (Fin X.s → ℂ)) = 0 := by
    rw [X.Asp_Wtop, inf_bot_eq]
    exact finrank_bot ℂ _
  show Module.finrank ℂ X.Fbar
    - Module.finrank ℂ
        (X.Fbar ⊓ Asp X.basic X.Q (X.Wtop : Set M) : Submodule ℂ (Fin X.s → ℂ))
      = Module.finrank ℂ X.Fbar
  rw [h, Nat.sub_zero]

/-- The maximal slope is at least the slope of `W`: `dim A(T) · e(N*) ≤ r(N*) · dim F̄`. -/
theorem slope_top (hX : X.Ok) {Ns : Submodule (Polynomial ℚ) M}
    (hmax : ∀ N', X.IsAdm N' → X.rN N' * X.eN Ns ≤ X.rN Ns * X.eN N') :
    Module.finrank ℂ (Asp X.basic X.Q (X.T : Set M)) * X.eN Ns
      ≤ X.rN Ns * Module.finrank ℂ X.Fbar := by
  have h := hmax X.Wtop (X.Wtop_adm hX)
  rw [X.rN_Wtop, X.eN_Wtop] at h
  exact h

end Frame

/-- The arithmetic of the slope bound. -/
theorem slope_arith_nat (n e r HD HD1 : ℕ) (ε : ℝ) (h4 : (HD + n * HD1) * e ≤ r * HD)
    (hgood : (1 - ε) * (HD : ℝ) ≤ (HD1 : ℝ)) (hH : 1 ≤ HD) :
    (1 + (n : ℝ) * (1 - ε)) * (e : ℝ) ≤ (r : ℝ) := by
  have h5 : ((HD : ℝ) + (n : ℝ) * (HD1 : ℝ)) * (e : ℝ) ≤ (r : ℝ) * (HD : ℝ) := by
    exact_mod_cast h4
  have hpos : (0 : ℝ) < (HD : ℝ) := by
    have h0 : 0 < HD := hH
    exact_mod_cast h0
  have hne : (0 : ℝ) ≤ (n : ℝ) * (e : ℝ) := by positivity
  have h6 : (n : ℝ) * (e : ℝ) * ((1 - ε) * (HD : ℝ)) ≤ (n : ℝ) * (e : ℝ) * (HD1 : ℝ) :=
    mul_le_mul_of_nonneg_left hgood hne
  have e1 : (1 + (n : ℝ) * (1 - ε)) * (e : ℝ) * (HD : ℝ)
      = (e : ℝ) * (HD : ℝ) + (n : ℝ) * (e : ℝ) * ((1 - ε) * (HD : ℝ)) := by ring
  have e2 : ((HD : ℝ) + (n : ℝ) * (HD1 : ℝ)) * (e : ℝ)
      = (e : ℝ) * (HD : ℝ) + (n : ℝ) * (e : ℝ) * (HD1 : ℝ) := by ring
  have h7 : (1 + (n : ℝ) * (1 - ε)) * (e : ℝ) * (HD : ℝ) ≤ (r : ℝ) * (HD : ℝ) := by
    rw [e1]
    rw [e2] at h5
    linarith
  exact le_of_mul_le_mul_right h7 hpos

namespace CData

variable {n k : ℕ} (A : CData n k) (D : ℕ) (hD : 2 ≤ D)

/-- **The slope bound**: if `(1 − ε) H(D) ≤ H(D − 1)`, then `r(N*) ≥ (1 + n (1 − ε)) e(N*)`. -/
theorem slope_bound (hX : (A.frame D hD).Ok) {Ns : Submodule (Polynomial ℚ) (Tup n k)}
    (hmax : ∀ N', (A.frame D hD).IsAdm N' →
      (A.frame D hD).rN N' * (A.frame D hD).eN Ns
        ≤ (A.frame D hD).rN Ns * (A.frame D hD).eN N')
    (ε : ℝ) (hgood : (1 - ε) * (Hdeg A.cC A.φ D : ℝ) ≤ (Hdeg A.cC A.φ (D - 1) : ℝ))
    (hH : 1 ≤ Hdeg A.cC A.φ D) :
    (1 + (n : ℝ) * (1 - ε)) * ((A.frame D hD).eN Ns : ℝ) ≤ ((A.frame D hD).rN Ns : ℝ) := by
  have h1 : Module.finrank ℂ (Asp (A.frame D hD).basic (A.frame D hD).Q
        ((A.frame D hD).T : Set (Tup n k))) * (A.frame D hD).eN Ns
      ≤ (A.frame D hD).rN Ns * Module.finrank ℂ (A.frame D hD).Fbar :=
    (A.frame D hD).slope_top hX hmax
  have h2 : Hdeg A.cC A.φ D + n * Hdeg A.cC A.φ (D - 1)
      ≤ Module.finrank ℂ (Asp (A.frame D hD).basic (A.frame D hD).Q
        ((A.frame D hD).T : Set (Tup n k))) := A.finrank_AT_ge D hD
  have h3 : Module.finrank ℂ (A.frame D hD).Fbar ≤ Hdeg A.cC A.φ D := A.finrank_Fbar_le D hD
  have h4 : (Hdeg A.cC A.φ D + n * Hdeg A.cC A.φ (D - 1)) * (A.frame D hD).eN Ns
      ≤ (A.frame D hD).rN Ns * Hdeg A.cC A.φ D :=
    (Nat.mul_le_mul_right _ h2).trans (h1.trans (Nat.mul_le_mul_left _ h3))
  exact slope_arith_nat n _ _ _ _ ε h4 hgood hH

end CData

namespace CData

variable {n k : ℕ} (A : CData n k)

/-- **The system with a large slope.**  For every `ε > 0` there are a degree `D ≥ 2`, the module
`N*`, and the system of rank `r` on `N*/T` with the zero estimate, such that
`r ≥ (1 + n (1 − ε)) e(N*)` (and `e(N*) ≥ 1`). -/
theorem system_slope (hθ : A.Indep) (hc : ∃ i l, A.c i l ≠ 0)
    (hφN : ∀ a b, ∃ κ : ℝ, NilssonGE (fun z => A.φ z a b) κ) (hM : MultiplicityInput)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (D : ℕ) (hD : 2 ≤ D) (Ns : Submodule (Polynomial ℚ) (Tup n k))
      (S : (A.frame D hD).Quo Ns) (c1 : ℕ),
      (A.frame D hD).IsAdm Ns ∧ (A.frame D hD).rN Ns = S.r ∧ S.D1 ∧ S.ZeroEst c1 ∧
      1 ≤ (A.frame D hD).eN Ns ∧
      (1 + (n : ℝ) * (1 - ε)) * ((A.frame D hD).eN Ns : ℝ) ≤ (S.r : ℝ) := by
  have hcC : ∃ i l, A.cC i l ≠ 0 := by
    obtain ⟨i, l, hil⟩ := hc
    refine ⟨i, l, fun h0 => hil ?_⟩
    have h1 : algebraMap ℚ ℂ (A.c i l) = 0 := h0
    exact (map_eq_zero (algebraMap ℚ ℂ)).mp h1
  obtain ⟨D, hD, hgood⟩ := exists_good_degree A.cC A.φ A.hφ1 hcC ε hε
  obtain ⟨Ns, S, c1, hN, hmax, hr, hD1, hZ⟩ := A.frame_system D hD hθ hc hφN hM
  have hX := A.frame_ok D hD hθ hc
  have hb := A.slope_bound D hD hX hmax ε hgood (one_le_Hdeg A.cC A.φ A.hφ1 hcC D)
  have hcast : (((A.frame D hD).rN Ns : ℕ) : ℝ) = ((S.r : ℕ) : ℝ) :=
    congrArg (fun m : ℕ => (m : ℝ)) hr
  exact ⟨D, hD, Ns, S, c1, hN, hr, hD1, hZ, (A.frame D hD).one_le_eN hX hN,
    hb.trans (le_of_eq hcast)⟩

end CData

end EFun

end
