-- A basis of N modulo T over ℚ[z], for submodules T ≤ N with N finitely generated and T saturated
-- in N (the quotient N/T is finite and torsion-free over a principal ideal domain, hence free).
import Mathlib

noncomputable section

namespace EFun

theorem exists_basis_mod {M : Type*} [AddCommGroup M] [Module (Polynomial ℚ) M]
    (T N : Submodule (Polynomial ℚ) M) (hfg : N.FG)
    (hsat : ∀ (p : Polynomial ℚ) (a : M), p ≠ 0 → a ∈ N → p • a ∈ T → a ∈ T) :
    ∃ (r : ℕ) (C : Fin r → M), (∀ i, C i ∈ N) ∧
      (∀ a ∈ N, ∃ p : Fin r → Polynomial ℚ, a - ∑ i, p i • C i ∈ T) ∧
      (∀ p : Fin r → Polynomial ℚ, ∑ i, p i • C i ∈ T → p = 0) := by
  classical
  let T' : Submodule (Polynomial ℚ) N := T.comap N.subtype
  have hfin : Module.Finite (Polynomial ℚ) N := Module.Finite.of_fg hfg
  have hfinQ : Module.Finite (Polynomial ℚ) (N ⧸ T') := Module.Finite.quotient (Polynomial ℚ) T'
  have hker : ∀ x : N, T'.mkQ x = 0 ↔ x ∈ T' := by
    intro x
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
  have htf : Module.IsTorsionFree (Polynomial ℚ) (N ⧸ T') := by
    refine ⟨fun r hr => ?_⟩
    have hr0 : r ≠ 0 := hr.ne_zero
    intro x y hxy
    have hxy' : r • x = r • y := hxy
    have h1 : r • (x - y) = 0 := by
      rw [smul_sub, hxy', sub_self]
    obtain ⟨a, ha⟩ := Submodule.mkQ_surjective T' (x - y)
    have h2 : T'.mkQ (r • a) = 0 := by
      rw [map_smul, ha, h1]
    have h3 : r • a ∈ T' := (hker (r • a)).mp h2
    have h4 : r • (a : M) ∈ T := h3
    have h5 : (a : M) ∈ T := hsat r a hr0 a.2 h4
    have h5' : a ∈ T' := h5
    have h6 : T'.mkQ a = 0 := (hker a).mpr h5'
    have h7 : x - y = 0 := ha.symm.trans h6
    exact sub_eq_zero.mp h7
  have hfree : Module.Free (Polynomial ℚ) (N ⧸ T') := Module.free_of_finite_type_torsion_free'
  let b := Module.finBasis (Polynomial ℚ) (N ⧸ T')
  choose c hc using fun i => Submodule.mkQ_surjective T' (b i)
  refine ⟨Module.finrank (Polynomial ℚ) (N ⧸ T'), fun i => ((c i : N) : M), fun i => (c i).2,
    ?_, ?_⟩
  · intro a ha
    obtain ⟨P, hP⟩ : ∃ P : Fin (Module.finrank (Polynomial ℚ) (N ⧸ T')) → Polynomial ℚ,
        ∑ i, P i • b i = T'.mkQ ⟨a, ha⟩ :=
      ⟨fun i => b.repr (T'.mkQ ⟨a, ha⟩) i, b.sum_repr _⟩
    refine ⟨P, ?_⟩
    have h23 : ∑ i, T'.mkQ (P i • c i) = ∑ i, P i • b i :=
      Finset.sum_congr rfl (fun i _ => by rw [map_smul, hc i])
    have h1 : T'.mkQ (⟨a, ha⟩ - ∑ i, P i • c i) = 0 := by
      rw [map_sub, map_sum, h23, hP, sub_self]
    have h3 : (⟨a, ha⟩ - ∑ i, P i • c i : N) ∈ T' := (hker _).mp h1
    have h4 : N.subtype (⟨a, ha⟩ - ∑ i, P i • c i) ∈ T := h3
    have h5 : N.subtype (⟨a, ha⟩ - ∑ i, P i • c i) = a - ∑ i, P i • ((c i : N) : M) := by
      rw [map_sub, map_sum]
      rfl
    rw [h5] at h4
    exact h4
  · intro p hp
    have h5 : N.subtype (∑ i, p i • c i) = ∑ i, p i • ((c i : N) : M) := by
      rw [map_sum]
      rfl
    have h1 : (∑ i, p i • c i : N) ∈ T' := by
      show N.subtype (∑ i, p i • c i) ∈ T
      rw [h5]
      exact hp
    have h2 : T'.mkQ (∑ i, p i • c i) = 0 := (hker _).mpr h1
    rw [map_sum] at h2
    have h23 : ∑ i, T'.mkQ (p i • c i) = ∑ i, p i • b i :=
      Finset.sum_congr rfl (fun i _ => by rw [map_smul, hc i])
    have h3 : ∑ i, p i • b i = 0 := h23.symm.trans h2
    funext i
    exact (Fintype.linearIndependent_iff.mp b.linearIndependent) p h3 i

end EFun

end
