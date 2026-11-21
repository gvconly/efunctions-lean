-- The final choice of the parameter, for integer forms: the statement `ExpAlpha.measure_endgame`
-- (verified for the ring of integers of a number field) read for the field ℚ.
import Mathlib
import ClaudeLean.Endgame
import ClaudeLean.EFDefs

set_option linter.deprecated false

open NumberField

noncomputable section

namespace EFun

theorem endgame_int {n : ℕ} (hn : 2 ≤ n) (θ : Fin n → ℂ) (i0 : Fin n) (hθ0 : θ i0 ≠ 0)
    (δ ε : ℝ) (hδ : 0 < δ) (hδn : (n : ℝ) * δ < 1)
    (hE : (1 + δ) * (1 + δ) * ((n : ℝ) - 1) ≤ ((n : ℝ) - 1 + ε) * (1 - (n : ℝ) * δ))
    (H1 : ℕ)
    (hpk : ∀ H : ℕ, H1 ≤ H → ∃ (T : ℕ) (q : Fin T → Fin n → ℤ),
      (∀ u : Fin n → ℚ, (∀ m, ∑ i, u i * ((q m i : ℤ) : ℚ) = 0) → u = 0) ∧
      (∀ m i, |((q m i : ℤ) : ℝ)| ≤ ((H : ℝ) ^ H) ^ (1 + δ)) ∧
      (∀ m, ‖∑ i, ((q m i : ℤ) : ℂ) * θ i‖ ≤ ((H : ℝ) ^ H) ^ (-((n : ℝ) - 1 - 2 * δ)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Fin n → ℤ, x ≠ 0 → ∀ X : ℝ, 1 ≤ X → (∀ i, |(x i : ℝ)| ≤ X) →
      C * X ^ (-((n : ℝ) - 1 + ε)) ≤ ‖∑ i, (x i : ℂ) * θ i‖ := by
  refine ExpAlpha.measure_endgame (K := ℚ) hn θ i0 hθ0 δ ε hδ hδn hE H1 (fun H hH => ?_)
  obtain ⟨T, q, h1, h2, h3⟩ := hpk H hH
  have hφ : ∀ m i, algebraMap (𝓞 ℚ) ℚ ((q m i : ℤ) : 𝓞 ℚ) = ((q m i : ℤ) : ℚ) :=
    fun m i => map_intCast (algebraMap (𝓞 ℚ) ℚ) (q m i)
  refine ⟨T, fun m i => ((q m i : ℤ) : 𝓞 ℚ), ?_, ?_, ?_⟩
  · intro u hu
    refine h1 u (fun m => ?_)
    have e : ∑ i, u i * algebraMap (𝓞 ℚ) ℚ ((q m i : ℤ) : 𝓞 ℚ)
        = ∑ i, u i * ((q m i : ℤ) : ℚ) :=
      Finset.sum_congr rfl (fun i _ => by rw [hφ m i])
    exact e.symm.trans (hu m)
  · intro m i
    have e0 : house (((q m i : ℤ) : ℚ)) = |((q m i : ℤ) : ℝ)| :=
      (house_intCast (K := ℚ) (q m i)).trans (by simp)
    exact (le_of_eq ((congrArg house (hφ m i)).trans e0)).trans (h2 m i)
  · intro τ m
    have e : ∑ i, τ (algebraMap (𝓞 ℚ) ℚ ((q m i : ℤ) : 𝓞 ℚ)) * θ i
        = ∑ i, ((q m i : ℤ) : ℂ) * θ i :=
      Finset.sum_congr rfl (fun i _ => by rw [hφ m i, map_intCast])
    exact (le_of_eq (congrArg (fun t : ℂ => ‖t‖) e)).trans (h3 m)

end EFun

end
