-- A lower bound for dim A(T) in the concrete frame:   H(D) + n H(D − 1) ≤ dim A(T).
--   res κ : ℂ^s → ℂ^{s_j}  restricts a vector of values on the monomial generators of W to the
--   generators with the monomial in the component κ.  A pairing Rs on single polynomials which
--   vanishes on the orbit set lifts to the pairing P ↦ Rs(P_κ) on tuples, which vanishes on T and
--   whose values are supported on the component κ.  The bound follows by a chain of subspaces
--   (kill the component 0, then the components 1, …, n one by one) and rank–nullity.
import Mathlib
import ClaudeLean.EFDeg

set_option linter.deprecated false

noncomputable section

namespace EFun

theorem tdeg_zero (D n : ℕ) : tdeg D (0 : Fin (n + 1)) = D := if_pos rfl

theorem tdeg_succ (D : ℕ) {n : ℕ} (i : Fin n) : tdeg D i.succ = D - 1 :=
  if_neg (Fin.succ_ne_zero i)

/-- The index of the generator of `W` with the `b`-th monomial of degree `j` in the component `κ`. -/
def inIdx {n k D : ℕ} (κ : Fin (n + 1)) {j : ℕ} (h : tdeg D κ = j)
    (b : Fin (Fintype.card (MonIdx n k j))) : Fin (Fintype.card (TupIdx n k D)) :=
  Fintype.equivFin (TupIdx n k D)
    ⟨(κ, ((Fintype.equivFin (MonIdx n k j)).symm b).1),
      ((Fintype.equivFin (MonIdx n k j)).symm b).2.trans h.symm⟩

theorem monQ_inIdx {n k D : ℕ} (κ : Fin (n + 1)) {j : ℕ} (h : tdeg D κ = j)
    (b : Fin (Fintype.card (MonIdx n k j))) :
    monQ ((Fintype.equivFin (TupIdx n k D)).symm (inIdx κ h b)) = tsingle κ (sQ n k j b) :=
  congrArg monQ (Equiv.symm_apply_apply (Fintype.equivFin (TupIdx n k D))
    (⟨(κ, ((Fintype.equivFin (MonIdx n k j)).symm b).1),
      ((Fintype.equivFin (MonIdx n k j)).symm b).2.trans h.symm⟩ : TupIdx n k D))

/-- Restriction of a vector on the generators of `W` to the component `κ`. -/
def res {n k D : ℕ} (κ : Fin (n + 1)) {j : ℕ} (h : tdeg D κ = j) :
    (Fin (Fintype.card (TupIdx n k D)) → ℂ) →ₗ[ℂ] (Fin (Fintype.card (MonIdx n k j)) → ℂ) where
  toFun := fun x b => x (inIdx κ h b)
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

/-- A function on single polynomials, applied to the component `κ` of a tuple. -/
def compL {n k : ℕ} (κ : Fin (n + 1)) :
    (MvPolynomial (Fin n × Fin k) (Polynomial ℚ) → ℂ → ℂ) →ₗ[ℂ] (Tup n k → ℂ → ℂ) where
  toFun := fun Rs P z => Rs (P κ) z
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

namespace CData

variable {n k : ℕ} (A : CData n k) (D : ℕ) (hD : 2 ≤ D)

/-- `A(T)` for the concrete frame, as a subspace of `ℂ^s`, `s = card (TupIdx n k D)`. -/
def AT : Submodule ℂ (Fin (Fintype.card (TupIdx n k D)) → ℂ) :=
  Asp (A.frame D hD).basic (A.frame D hD).Q ((A.frame D hD).T : Set (Tup n k))

/-- The lift of a pairing on single polynomials is a combination of the basic pairings. -/
theorem comp_mem (κ : Fin (n + 1)) {Rs : MvPolynomial (Fin n × Fin k) (Polynomial ℚ) → ℂ → ℂ}
    (hRs : Rs ∈ pairSpan (sBasic A.φ)) :
    (fun (P : Tup n k) (z : ℂ) => Rs (P κ) z) ∈ pairSpan (A.frame D hD).basic := by
  have hle : pairSpan (sBasic A.φ) ≤ (pairSpan (A.frame D hD).basic).comap (compL κ) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨ρ, rfl⟩
    show (fun (P : Tup n k) (z : ℂ) => polyPair ρ A.φ (P κ) z) ∈ pairSpan (A.frame D hD).basic
    exact Submodule.subset_span ⟨((κ, ρ) : Fin (n + 1) × (Fin n → Fin k → ℂ)), rfl⟩
  have h1 : compL κ Rs ∈ pairSpan (A.frame D hD).basic := hle hRs
  exact h1

/-- **Lifting.** A vector of `AsS` in degree `j = tdeg D κ` is the restriction to the component `κ`
of a vector of `A(T)` whose restrictions to the other components vanish. -/
theorem lift_mem (κ : Fin (n + 1)) {j : ℕ} (h : tdeg D κ = j)
    (y : Fin (Fintype.card (MonIdx n k j)) → ℂ) (hy : y ∈ AsS A.cC A.φ j) :
    ∃ x ∈ A.AT D hD, res κ h x = y ∧
      ∀ (κ' : Fin (n + 1)) {j' : ℕ} (h' : tdeg D κ' = j'), κ' ≠ κ → res κ' h' x = 0 := by
  obtain ⟨Rs, hRs, rfl⟩ := Submodule.mem_map.mp hy
  obtain ⟨hRs1, hRs2⟩ := Submodule.mem_inf.mp hRs
  have hP : IsPairing (bigD (n := n) A.S0 A.i0) A.i0 Rs :=
    isPairing_of_mem_span (fun ρ => isPairing_polyPair ρ A.S0 A.i0 A.φ A.hφ) hRs1
  have hR1 := A.comp_mem D hD κ hRs1
  have hR2 : ∀ P ∈ ((A.frame D hD).T : Set (Tup n k)), Rs (P κ) 1 = 0 := by
    intro P hP'
    have hPT : P ∈ Wmod n k D
        ∧ ∀ κ : Fin (n + 1), ∀ z ∈ Disc, polyPair A.cC A.φ (P κ) z = 0 :=
      (A.mem_frame_T D hD P).mp hP'
    have hh : (P κ).IsHomogeneous j := by
      rw [← h]
      exact (mem_Wmod P).mp hPT.1 κ
    have horb : P κ ∈ orbSet A.cC A.φ j := ⟨hh, hPT.2 κ⟩
    exact (mem_vanishAt1 _ Rs).mp hRs2 _ horb
  have hmem : evalGen (A.frame D hD).Q (fun (P : Tup n k) (z : ℂ) => Rs (P κ) z)
      ∈ Asp (A.frame D hD).basic (A.frame D hD).Q ((A.frame D hD).T : Set (Tup n k)) :=
    Submodule.mem_map_of_mem ((mem_Rsp _ _ _).mpr ⟨hR1, hR2⟩)
  refine ⟨evalGen (A.frame D hD).Q (fun (P : Tup n k) (z : ℂ) => Rs (P κ) z), hmem, ?_, ?_⟩
  · funext b
    show Rs (monQ ((Fintype.equivFin (TupIdx n k D)).symm (inIdx κ h b)) κ) 1
      = Rs (sQ n k j b) 1
    rw [monQ_inIdx, tsingle_same]
  · intro κ' j' h' hne
    funext b
    show Rs (monQ ((Fintype.equivFin (TupIdx n k D)).symm (inIdx κ' h' b)) κ) 1 = 0
    rw [monQ_inIdx, tsingle_ne _ _ (Ne.symm hne)]
    exact hP.zero 1

/-- The chain: the vectors of `A(T)` whose restrictions to the component `0` and to the components
`i.succ`, `i < m`, vanish. -/
def chainSub (m : ℕ) : Submodule ℂ (Fin (Fintype.card (TupIdx n k D)) → ℂ) where
  carrier := {x | x ∈ A.AT D hD ∧ res (0 : Fin (n + 1)) (tdeg_zero D n) x = 0
    ∧ ∀ i : Fin n, i.val < m → res i.succ (tdeg_succ D i) x = 0}
  add_mem' := by
    rintro x y ⟨hx1, hx2, hx3⟩ ⟨hy1, hy2, hy3⟩
    refine ⟨Submodule.add_mem _ hx1 hy1, ?_, fun i hi => ?_⟩
    · rw [map_add, hx2, hy2, add_zero]
    · rw [map_add, hx3 i hi, hy3 i hi, add_zero]
  zero_mem' := by
    refine ⟨Submodule.zero_mem _, ?_, fun i _ => ?_⟩
    · exact map_zero _
    · exact map_zero _
  smul_mem' := by
    rintro a x ⟨hx1, hx2, hx3⟩
    refine ⟨Submodule.smul_mem _ a hx1, ?_, fun i hi => ?_⟩
    · rw [map_smul, hx2, smul_zero]
    · rw [map_smul, hx3 i hi, smul_zero]

theorem mem_chainSub (m : ℕ) (x : Fin (Fintype.card (TupIdx n k D)) → ℂ) :
    x ∈ A.chainSub D hD m ↔ x ∈ A.AT D hD ∧ res (0 : Fin (n + 1)) (tdeg_zero D n) x = 0
      ∧ ∀ i : Fin n, i.val < m → res i.succ (tdeg_succ D i) x = 0 :=
  Iff.rfl

theorem chain_step (i : Fin n) :
    Hdeg A.cC A.φ (D - 1) + Module.finrank ℂ (A.chainSub D hD (i.val + 1))
      ≤ Module.finrank ℂ (A.chainSub D hD i.val) := by
  have hk : ∀ x ∈ A.chainSub D hD i.val, res i.succ (tdeg_succ D i) x = 0 →
      x ∈ A.chainSub D hD (i.val + 1) := by
    intro x hx hx0
    obtain ⟨hx1, hx2, hx3⟩ := (A.mem_chainSub D hD _ x).mp hx
    refine (A.mem_chainSub D hD _ x).mpr ⟨hx1, hx2, fun i' hi' => ?_⟩
    by_cases hlt : i'.val < i.val
    · exact hx3 i' hlt
    · have he : i' = i := Fin.ext (by omega)
      rw [he]
      exact hx0
  have hle : A.chainSub D hD (i.val + 1) ≤ A.chainSub D hD i.val := by
    intro x hx
    obtain ⟨hx1, hx2, hx3⟩ := (A.mem_chainSub D hD _ x).mp hx
    exact (A.mem_chainSub D hD _ x).mpr ⟨hx1, hx2, fun i' hi' => hx3 i' (by omega)⟩
  have hz : ∀ x ∈ A.chainSub D hD (i.val + 1), res i.succ (tdeg_succ D i) x = 0 := by
    intro x hx
    obtain ⟨_, _, hx3⟩ := (A.mem_chainSub D hD _ x).mp hx
    exact hx3 i (by omega)
  have hfr := finrank_eq_map_add (res i.succ (tdeg_succ D i)) (A.chainSub D hD i.val)
    (A.chainSub D hD (i.val + 1)) hk hle hz
  have hsub : AsS A.cC A.φ (D - 1)
      ≤ (A.chainSub D hD i.val).map (res i.succ (tdeg_succ D i)) := by
    intro y hy
    obtain ⟨x, hx, hxy, hx0⟩ := A.lift_mem D hD i.succ (tdeg_succ D i) y hy
    have hxm : x ∈ A.chainSub D hD i.val := by
      refine (A.mem_chainSub D hD _ x).mpr
        ⟨hx, hx0 0 (tdeg_zero D n) (Fin.succ_ne_zero i).symm, fun i' hi' => ?_⟩
      refine hx0 i'.succ (tdeg_succ D i') (fun he => ?_)
      have he' : i' = i := Fin.succ_injective _ he
      rw [he'] at hi'
      exact lt_irrefl _ hi'
    exact Submodule.mem_map.mpr ⟨x, hxm, hxy⟩
  have hm := Submodule.finrank_mono hsub
  unfold Hdeg
  omega

theorem chain_sum (m : ℕ) (hm : m ≤ n) :
    m * Hdeg A.cC A.φ (D - 1) + Module.finrank ℂ (A.chainSub D hD m)
      ≤ Module.finrank ℂ (A.chainSub D hD 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := ih (by omega)
    have h2 : Hdeg A.cC A.φ (D - 1) + Module.finrank ℂ (A.chainSub D hD (m + 1))
        ≤ Module.finrank ℂ (A.chainSub D hD m) := A.chain_step D hD ⟨m, by omega⟩
    have e : (m + 1) * Hdeg A.cC A.φ (D - 1)
        = m * Hdeg A.cC A.φ (D - 1) + Hdeg A.cC A.φ (D - 1) := by ring
    rw [e]
    omega

/-- **`H(D) + n H(D − 1) ≤ dim A(T)`.** -/
theorem finrank_AT_ge :
    Hdeg A.cC A.φ D + n * Hdeg A.cC A.φ (D - 1) ≤ Module.finrank ℂ (A.AT D hD) := by
  have hk : ∀ x ∈ A.AT D hD, res (0 : Fin (n + 1)) (tdeg_zero D n) x = 0 →
      x ∈ A.chainSub D hD 0 := fun x hx h0 =>
    (A.mem_chainSub D hD 0 x).mpr ⟨hx, h0, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  have hle : A.chainSub D hD 0 ≤ A.AT D hD := fun x hx => ((A.mem_chainSub D hD 0 x).mp hx).1
  have hz : ∀ x ∈ A.chainSub D hD 0, res (0 : Fin (n + 1)) (tdeg_zero D n) x = 0 :=
    fun x hx => ((A.mem_chainSub D hD 0 x).mp hx).2.1
  have hfr := finrank_eq_map_add (res (0 : Fin (n + 1)) (tdeg_zero D n)) (A.AT D hD)
    (A.chainSub D hD 0) hk hle hz
  have hsub : AsS A.cC A.φ D ≤ (A.AT D hD).map (res (0 : Fin (n + 1)) (tdeg_zero D n)) := by
    intro y hy
    obtain ⟨x, hx, hxy, _⟩ := A.lift_mem D hD 0 (tdeg_zero D n) y hy
    exact Submodule.mem_map.mpr ⟨x, hx, hxy⟩
  have hm := Submodule.finrank_mono hsub
  have hc := A.chain_sum D hD n (le_refl n)
  have hH : Hdeg A.cC A.φ D = Module.finrank ℂ (AsS A.cC A.φ D) := rfl
  rw [hH]
  omega

end CData

end EFun

end
