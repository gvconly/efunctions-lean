-- Stage 1: the new step (paper, Lemma 3.7(ii) and hypotheses).
import Mathlib
open Module

namespace ExpAlpha

theorem sup_of_max_slope {L : Type*} [Lattice L] (dim r : L → ℕ) (μ : ℚ) (hμ : 0 ≤ μ)
    (hmod : ∀ a b, dim (a ⊔ b) + dim (a ⊓ b) = dim a + dim b)
    (hsub : ∀ a b, r (a ⊔ b) + r (a ⊓ b) ≤ r a + r b)
    (hle : ∀ a, (dim a : ℚ) ≤ μ * r a)
    {a b : L} (ha : (dim a : ℚ) = μ * r a) (hb : (dim b : ℚ) = μ * r b) :
    (dim (a ⊔ b) : ℚ) = μ * r (a ⊔ b) := by
  have h1 : (dim (a ⊔ b) : ℚ) + dim (a ⊓ b) = dim a + dim b := by
    exact_mod_cast hmod a b
  have h2 : (r (a ⊔ b) : ℚ) + r (a ⊓ b) ≤ r a + r b := by
    exact_mod_cast hsub a b
  have h3 := hle (a ⊓ b)
  have h4 := hle (a ⊔ b)
  have h5 : μ * ((r (a ⊔ b) : ℚ) + r (a ⊓ b)) ≤ μ * ((r a : ℚ) + r b) :=
    mul_le_mul_of_nonneg_left h2 hμ
  rw [mul_add, mul_add] at h5
  apply le_antisymm h4
  linarith

/-- `dim` is modular on subspaces. -/
theorem finrank_modular {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (S S' : Submodule K M) :
    finrank K ↥(S ⊔ S') + finrank K ↥(S ⊓ S') = finrank K S + finrank K S' :=
  Submodule.finrank_sup_add_finrank_inf_eq S S'

/-- `dim C(·)` is submodular on subspaces. -/
theorem finrank_map_submodular {K M E : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup E] [Module K E] [FiniteDimensional K M] [FiniteDimensional K E]
    (C : M →ₗ[K] E) (S S' : Submodule K M) :
    finrank K ↥((S ⊔ S').map C) + finrank K ↥((S ⊓ S').map C)
      ≤ finrank K ↥(S.map C) + finrank K ↥(S'.map C) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (S.map C) (S'.map C)
  have hle : (S ⊓ S').map C ≤ S.map C ⊓ S'.map C :=
    le_inf (Submodule.map_mono inf_le_left) (Submodule.map_mono inf_le_right)
  have h' := Submodule.finrank_mono hle
  rw [Submodule.map_sup]
  omega

end ExpAlpha
