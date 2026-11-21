-- Finiteness: a submodule of polynomials (or tuples) of bounded degree in t is finitely generated
-- over ℚ[z].  The module W of tuples (P_0 of degree D ; P_1, …, P_n of degree D − 1) and its
-- stability under Δ₀.
import Mathlib
import ClaudeLean.EFBig

noncomputable section

namespace EFun

/-- Over a Noetherian module mapped onto (at least) `N`, the submodule `N` is finitely generated. -/
theorem fg_of_le_range {R M M' : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup M']
    [Module R M'] [IsNoetherian R M'] (f : M' →ₗ[R] M) (N : Submodule R M)
    (h : N ≤ LinearMap.range f) : N.FG := by
  have h1 : (N.comap f).FG := IsNoetherian.noetherian (N.comap f)
  have h2 := h1.map f
  rw [Submodule.map_comap_eq, inf_eq_right.mpr h] at h2
  exact h2

theorem homog_le_restrict {σ : Type*} (j : ℕ) :
    MvPolynomial.homogeneousSubmodule σ (Polynomial ℚ) j
      ≤ MvPolynomial.restrictTotalDegree σ (Polynomial ℚ) j := by
  intro p hp
  rw [MvPolynomial.mem_restrictTotalDegree]
  exact ((MvPolynomial.mem_homogeneousSubmodule j p).mp hp).totalDegree_le

/-- A submodule of homogeneous polynomials of degree `j` in `t` is finitely generated. -/
theorem fg_of_le_homogeneous {σ : Type*} [Fintype σ] (j : ℕ)
    (N : Submodule (Polynomial ℚ) (MvPolynomial σ (Polynomial ℚ)))
    (hN : N ≤ MvPolynomial.homogeneousSubmodule σ (Polynomial ℚ) j) : N.FG := by
  have h1 : IsNoetherian (Polynomial ℚ)
      (MvPolynomial.restrictTotalDegree σ (Polynomial ℚ) j) := inferInstance
  exact (isNoetherian_submodule.mp h1) N (hN.trans (homog_le_restrict j))

/-- The degree in `t` of the component `κ` of a tuple: `D` for `κ = 0`, `D − 1` otherwise. -/
def tdeg (D : ℕ) {n : ℕ} (κ : Fin (n + 1)) : ℕ := if κ = 0 then D else D - 1

theorem one_le_tdeg {D : ℕ} (hD : 2 ≤ D) {n : ℕ} (κ : Fin (n + 1)) : 1 ≤ tdeg D κ := by
  unfold tdeg
  split_ifs <;> omega

/-- The module `W`: tuples with `P_0` homogeneous of degree `D` and `P_i` of degree `D − 1`. -/
def Wmod (n k D : ℕ) : Submodule (Polynomial ℚ) (Tup n k) :=
  Submodule.pi Set.univ
    (fun κ => MvPolynomial.homogeneousSubmodule (Fin n × Fin k) (Polynomial ℚ) (tdeg D κ))

theorem mem_Wmod {n k D : ℕ} (P : Tup n k) :
    P ∈ Wmod n k D ↔ ∀ κ, (P κ).IsHomogeneous (tdeg D κ) := by
  unfold Wmod
  rw [Submodule.mem_pi]
  constructor
  · intro h κ
    exact (MvPolynomial.mem_homogeneousSubmodule _ _).mp (h κ (Set.mem_univ κ))
  · intro h κ _
    exact (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (h κ)

/-- `W` is stable under `Δ₀` (for `D ≥ 2`). -/
theorem bigDvec_mem_Wmod {n k D : ℕ} (hD : 2 ≤ D) (S0 : Matrix (Fin k) (Fin k) (Polynomial ℚ))
    (i0 : ℕ) (P : Tup n k) (hP : P ∈ Wmod n k D) : bigDvec S0 i0 P ∈ Wmod n k D := by
  rw [mem_Wmod] at hP ⊢
  intro κ
  exact bigD_isHomogeneous S0 i0 (one_le_tdeg hD κ) (hP κ)

/-- Every submodule of `W` is finitely generated. -/
theorem fg_of_le_Wmod {n k D : ℕ} (N : Submodule (Polynomial ℚ) (Tup n k))
    (hN : N ≤ Wmod n k D) : N.FG := by
  refine fg_of_le_range
    (M' := ∀ κ : Fin (n + 1),
      MvPolynomial.restrictTotalDegree (Fin n × Fin k) (Polynomial ℚ) (tdeg D κ))
    (LinearMap.pi (fun κ =>
      (MvPolynomial.restrictTotalDegree (Fin n × Fin k) (Polynomial ℚ) (tdeg D κ)).subtype.comp
        (LinearMap.proj κ))) N ?_
  intro P hP
  have h := (mem_Wmod P).mp (hN hP)
  have hm : ∀ κ, P κ ∈ MvPolynomial.restrictTotalDegree (Fin n × Fin k) (Polynomial ℚ)
      (tdeg D κ) :=
    fun κ => homog_le_restrict _ ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr (h κ))
  exact LinearMap.mem_range.mpr ⟨fun κ => ⟨P κ, hm κ⟩, rfl⟩

end EFun

end
