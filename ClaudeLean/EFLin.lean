-- Linear algebra on K^s with the dot product (K a field): linear forms are dot products, separation of a
-- vector from a subspace, the orthogonal of a set, double orthogonality, and existence of "dual" vectors.
import Mathlib

noncomputable section

namespace EFun

/-- A linear form on `K^s` is a dot product. -/
theorem lin_repr {K : Type*} [Field K] {s : ℕ} (f : (Fin s → K) →ₗ[K] K) :
    ∃ x : Fin s → K, ∀ w : Fin s → K, f w = ∑ a, w a * x a := by
  refine ⟨fun a => f (Pi.single a 1), fun w => ?_⟩
  have hw : w = ∑ a, w a • (Pi.single a (1 : K) : Fin s → K) := by
    funext b
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 : f w = f (∑ a, w a • (Pi.single a (1 : K) : Fin s → K)) := congrArg (fun t => f t) hw
  rw [h1, map_sum]
  exact Finset.sum_congr rfl (fun a _ => LinearMap.map_smul f (w a) _)

/-- A vector outside a subspace is separated from it by a dot product. -/
theorem exists_dot_sep {K : Type*} [Field K] {s : ℕ} (P : Submodule K (Fin s → K))
    {y : Fin s → K} (hy : y ∉ P) :
    ∃ x : Fin s → K, (∀ w ∈ P, ∑ a, w a * x a = 0) ∧ ∑ a, y a * x a ≠ 0 := by
  have hsep : ∃ f : (Fin s → K) →ₗ[K] K, f y ≠ 0 ∧ ∀ w ∈ P, f w = 0 := by
    obtain ⟨f, hfy, hfP⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hy inferInstance
    refine ⟨f, hfy, fun w hw => ?_⟩
    have h1 : f w ∈ P.map f := Submodule.mem_map_of_mem hw
    rw [hfP] at h1
    exact (Submodule.mem_bot K).mp h1
  obtain ⟨f, hfy, hfP⟩ := hsep
  obtain ⟨x, hx⟩ := lin_repr f
  refine ⟨x, fun w hw => ?_, ?_⟩
  · rw [← hx w]
    exact hfP w hw
  · rw [← hx y]
    exact hfy

/-- The vectors orthogonal (for the dot product) to a set. -/
def perpSub {K : Type*} [Field K] {s : ℕ} (P : Set (Fin s → K)) : Submodule K (Fin s → K) where
  carrier := {x | ∀ w ∈ P, ∑ a, w a * x a = 0}
  add_mem' := by
    intro x y hx hy w hw
    have hx' : ∀ w ∈ P, ∑ a, w a * x a = 0 := hx
    have hy' : ∀ w ∈ P, ∑ a, w a * y a = 0 := hy
    show ∑ a, w a * (x a + y a) = 0
    have e : ∑ a, w a * (x a + y a) = ∑ a, w a * x a + ∑ a, w a * y a := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun a _ => mul_add _ _ _)
    rw [e, hx' w hw, hy' w hw, add_zero]
  zero_mem' := by
    intro w _
    show ∑ a, w a * (0 : K) = 0
    exact Finset.sum_eq_zero (fun a _ => mul_zero _)
  smul_mem' := by
    intro c x hx w hw
    have hx' : ∀ w ∈ P, ∑ a, w a * x a = 0 := hx
    show ∑ a, w a * (c * x a) = 0
    have e : ∑ a, w a * (c * x a) = c * ∑ a, w a * x a := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun a _ => mul_left_comm _ _ _)
    rw [e, hx' w hw, mul_zero]

theorem mem_perpSub {K : Type*} [Field K] {s : ℕ} (P : Set (Fin s → K)) (x : Fin s → K) :
    x ∈ perpSub P ↔ ∀ w ∈ P, ∑ a, w a * x a = 0 :=
  Iff.rfl

/-- Double orthogonality: a vector orthogonal to the orthogonal of a subspace is in the subspace. -/
theorem mem_of_perp_perp {K : Type*} [Field K] {s : ℕ} (P : Submodule K (Fin s → K))
    (y : Fin s → K)
    (h : ∀ x : Fin s → K, (∀ w ∈ P, ∑ a, w a * x a = 0) → ∑ a, y a * x a = 0) : y ∈ P := by
  by_contra hy
  obtain ⟨x, hx1, hx2⟩ := exists_dot_sep P hy
  exact hx2 (h x hx1)

/-- If `e_1, …, e_r ∈ K^s` are linearly independent modulo a subspace `P`, then every vector of `K^r`
is the vector of the dot products `(e_i · x)_i` for some `x` orthogonal to `P`. -/
theorem dual_surj {K : Type*} [Field K] {s r : ℕ} (P : Submodule K (Fin s → K))
    (e : Fin r → Fin s → K)
    (hind : ∀ v : Fin r → K, (fun a => ∑ i, v i * e i a) ∈ P → v = 0) (γ : Fin r → K) :
    ∃ x : Fin s → K, (∀ w ∈ P, ∑ a, w a * x a = 0) ∧ ∀ i, ∑ a, e i a * x a = γ i := by
  by_contra hcon
  have hγ : γ ∉ (perpSub (P : Set (Fin s → K))).map (Matrix.mulVecLin (Matrix.of e)) := by
    intro hmem
    obtain ⟨x, hx, hxγ⟩ := Submodule.mem_map.mp hmem
    have hx' : ∀ w ∈ P, ∑ a, w a * x a = 0 := fun w hw => (mem_perpSub _ x).mp hx w hw
    have hx2 : ∀ i, ∑ a, e i a * x a = γ i := fun i => congrFun hxγ i
    exact hcon ⟨x, hx', hx2⟩
  obtain ⟨v, hv1, hv2⟩ := exists_dot_sep _ hγ
  have hmemP : (fun a => ∑ i, v i * e i a) ∈ P := by
    refine mem_of_perp_perp P _ (fun x hx => ?_)
    have hxp : x ∈ perpSub (P : Set (Fin s → K)) := (mem_perpSub _ x).mpr (fun w hw => hx w hw)
    have hE : Matrix.mulVecLin (Matrix.of e) x
        ∈ (perpSub (P : Set (Fin s → K))).map (Matrix.mulVecLin (Matrix.of e)) :=
      Submodule.mem_map_of_mem hxp
    have h1 : ∑ i, (∑ a, e i a * x a) * v i = 0 := hv1 _ hE
    have e1 : ∑ a, (∑ i, v i * e i a) * x a = ∑ i, (∑ a, e i a * x a) * v i :=
      calc ∑ a, (∑ i, v i * e i a) * x a
          = ∑ a, ∑ i, e i a * x a * v i := Finset.sum_congr rfl (fun a _ => by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl (fun i _ => by ring))
        _ = ∑ i, ∑ a, e i a * x a * v i := Finset.sum_comm
        _ = ∑ i, (∑ a, e i a * x a) * v i := Finset.sum_congr rfl (fun i _ => by
              rw [Finset.sum_mul])
    show ∑ a, (∑ i, v i * e i a) * x a = 0
    rw [e1]
    exact h1
  have hv0 := hind v hmemP
  apply hv2
  rw [hv0]
  exact Finset.sum_eq_zero (fun i _ => by simp)

end EFun

end
