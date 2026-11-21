-- The concrete frame: tuples of polynomials in t over ℚ[z], the operator Δ₀, the pairings
-- P ↦ P_κ(z; ρφ(z)), the monomial generators, the orbit module T (cut out by the pairings at the
-- rational point c), and the space F of the pairings Y_λ which vanish on T.
import Mathlib
import ClaudeLean.EFMono

noncomputable section

namespace EFun

/-- The data of the construction: the system `z^i0 f' = S0 f`, the matrix function `φ`
(`φ' = −φ S`, `φ(1) = 1`), the rational point `c`, and the vector `ξ = f(1)`. -/
structure CData (n k : ℕ) where
  S0 : Matrix (Fin k) (Fin k) (Polynomial ℚ)
  i0 : ℕ
  φ : ℂ → Matrix (Fin k) (Fin k) ℂ
  hφ1 : φ 1 = 1
  hφ : ∀ z ∈ Disc, ∀ a b, HasDerivAt (fun w => φ w a b)
    (-(φ z * sysMatrix (cmat S0) i0 z) a b) z
  c : Fin n → Fin k → ℚ
  ξ : Fin k → ℂ

namespace CData

variable {n k : ℕ} (A : CData n k)

/-- The point `c`, with complex coordinates. -/
def cC : Fin n → Fin k → ℂ := fun i l => algebraMap ℚ ℂ (A.c i l)

/-- The pairing `Y_ρ`: `P ↦ P_0(z; ρφ(z)) + ∑_i (ρ^(i)·ξ) P_i(z; ρφ(z))`. -/
def Yρ (ρ : Fin n → Fin k → ℂ) : Tup n k → ℂ → ℂ :=
  fun P z => polyPair ρ A.φ (P 0) z
    + ∑ i : Fin n, (∑ l, ρ i l * A.ξ l) * polyPair ρ A.φ (P i.succ) z

/-- The orbit module, as a set: the tuples of `W` all of whose components vanish along `c φ(z)`. -/
def Tset (D : ℕ) : Set (Tup n k) :=
  {P | P ∈ Wmod n k D ∧ ∀ κ : Fin (n + 1), ∀ z ∈ Disc, polyPair A.cC A.φ (P κ) z = 0}

/-- **The concrete frame.** -/
def frame (D : ℕ) (hD : 2 ≤ D) : Frame (Tup n k) where
  δ := bigDvec A.S0 A.i0
  i0 := A.i0
  ι := Fin (n + 1) × (Fin n → Fin k → ℂ)
  basic := fun i P z => polyPair i.2 A.φ (P i.1) z
  hb := fun i => isPairing_comp i.1 i.2 A.S0 A.i0 A.φ A.hφ
  s := Fintype.card (TupIdx n k D)
  Q := fun a => monQ ((Fintype.equivFin (TupIdx n k D)).symm a)
  hWδ := by
    intro a ha
    have h := span_monQ_fin n k D
    have ha' : a ∈ Wmod n k D := by
      rw [← h]
      exact ha
    have h2 := bigDvec_mem_Wmod hD A.S0 A.i0 a ha'
    rw [← h] at h2
    exact h2
  𝒬T := Set.range (fun κ : Fin (n + 1) => fun (P : Tup n k) (z : ℂ) =>
    polyPair A.cC A.φ (P κ) z)
  h𝒬T := by
    rintro _ ⟨κ, rfl⟩
    exact Submodule.subset_span ⟨(κ, A.cC), rfl⟩
  F := Submodule.span ℂ (Set.range A.Yρ) ⊓ vanishAt1 (A.Tset D)

theorem frame_W (D : ℕ) (hD : 2 ≤ D) : (A.frame D hD).W = Wmod n k D :=
  span_monQ_fin n k D

/-- The module `T` of the concrete frame is the orbit module. -/
theorem mem_frame_T (D : ℕ) (hD : 2 ≤ D) (P : Tup n k) :
    P ∈ (A.frame D hD).T ↔ P ∈ A.Tset D := by
  have hW := A.frame_W D hD
  constructor
  · intro h
    have h' := (mem_annSub (A.frame D hD).hb (A.frame D hD).W (A.frame D hD).𝒬T
      (A.frame D hD).h𝒬T P).mp h
    have h1 : P ∈ Wmod n k D := by
      rw [← hW]
      exact h'.1
    have h2 : ∀ κ : Fin (n + 1), ∀ z ∈ Disc, polyPair A.cC A.φ (P κ) z = 0 := fun κ z hz =>
      h'.2 (fun (P : Tup n k) (z : ℂ) => polyPair A.cC A.φ (P κ) z) ⟨κ, rfl⟩ z hz
    exact ⟨h1, h2⟩
  · intro h
    have hT : P ∈ Wmod n k D
        ∧ ∀ κ : Fin (n + 1), ∀ z ∈ Disc, polyPair A.cC A.φ (P κ) z = 0 := h
    have h1 : P ∈ (A.frame D hD).W := by
      rw [hW]
      exact hT.1
    refine (mem_annSub (A.frame D hD).hb (A.frame D hD).W (A.frame D hD).𝒬T
      (A.frame D hD).h𝒬T P).mpr ⟨h1, ?_⟩
    rintro _ ⟨κ, rfl⟩ z hz
    exact hT.2 κ z hz

/-- The concrete frame has enough pairings. -/
theorem frame_enough (D : ℕ) (hD : 2 ≤ D) : (A.frame D hD).Enough := by
  refine Frame.enough_of_sep _ (fun u hu => ?_)
  have hu' : (fun x : TupIdx n k D => u (Fintype.equivFin (TupIdx n k D) x)) = 0 := by
    refine mono_sep A.φ A.hφ1 _ (fun κ ρ => ?_)
    have h2 : ∑ a : Fin (Fintype.card (TupIdx n k D)),
        polyPair ρ A.φ (monQ ((Fintype.equivFin (TupIdx n k D)).symm a) κ) 1 * u a = 0 :=
      hu (κ, ρ)
    refine Eq.trans ?_ h2
    refine Eq.trans ?_ (Equiv.sum_comp (Fintype.equivFin (TupIdx n k D))
      (fun a => polyPair ρ A.φ (monQ ((Fintype.equivFin (TupIdx n k D)).symm a) κ) 1 * u a))
    refine Finset.sum_congr rfl (fun x _ => ?_)
    show polyPair ρ A.φ (monQ x κ) 1 * u (Fintype.equivFin (TupIdx n k D) x)
      = polyPair ρ A.φ (monQ ((Fintype.equivFin (TupIdx n k D)).symm
          (Fintype.equivFin (TupIdx n k D) x)) κ) 1 * u (Fintype.equivFin (TupIdx n k D) x)
    rw [Equiv.symm_apply_apply]
  have key : ∀ a' : Fin (Fintype.card (TupIdx n k D)), u a' = 0 := by
    intro a'
    have h3 : u (Fintype.equivFin (TupIdx n k D)
        ((Fintype.equivFin (TupIdx n k D)).symm a')) = 0 :=
      congrFun hu' ((Fintype.equivFin (TupIdx n k D)).symm a')
    have h4 : Fintype.equivFin (TupIdx n k D) ((Fintype.equivFin (TupIdx n k D)).symm a') = a' :=
      Equiv.apply_symm_apply (Fintype.equivFin (TupIdx n k D)) a'
    exact (congrArg u h4).symm.trans h3
  funext a
  exact key a

/-- (D1) holds for every system on an admissible module of the concrete frame. -/
theorem frame_d1 (D : ℕ) (hD : 2 ≤ D) {Ns : Submodule (Polynomial ℚ) (Tup n k)}
    (S : (A.frame D hD).Quo Ns) (hN : (A.frame D hD).IsAdm Ns) : S.D1 :=
  S.d1_of_enough (A.frame_enough D hD) hN

end CData

end EFun

end
