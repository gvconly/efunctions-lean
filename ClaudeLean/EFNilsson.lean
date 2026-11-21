-- The disc |z - 1| < 1 and the Nilsson class at 0 for functions on it.
-- Definitions only.
import Mathlib
import ClaudeLean.EFDefs

noncomputable section

namespace EFun

/-- The disc `|z - 1| < 1`. It contains the point `1` and, near `0`, every sector `|arg z| ≤ a < π/2`. -/
def Disc : Set ℂ := Metric.ball (1 : ℂ) 1

/-- One term `z^e (log z)^j h(z)` (principal branches). -/
structure NilssonTerm where
  e : ℂ
  j : ℕ
  h : ℂ → ℂ

/-- The value of a term at a point. -/
def NilssonTerm.eval (t : NilssonTerm) (z : ℂ) : ℂ :=
  z ^ t.e * Complex.log z ^ t.j * t.h z

/-- `g` is in the Nilsson class at `0` with generalized order at least `κ`: near `0`, inside the
disc, `g` is a finite sum of terms `z^e (log z)^j h(z)` with `h` analytic at `0` and `Re e ≥ κ`.
(A factor `z^k`, `k ∈ ℤ`, of `h` can be moved into `z^e`; so this covers `h` meromorphic at `0`, and
`Re e ≥ κ` is the condition `Re e + ord_0 h ≥ κ`.) -/
def NilssonGE (g : ℂ → ℂ) (κ : ℝ) : Prop :=
  ∃ (k : ℕ) (t : Fin k → NilssonTerm),
    (∀ i, AnalyticAt ℂ (t i).h 0) ∧ (∀ i, κ ≤ (t i).e.re) ∧
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, z ∈ Disc → ‖z‖ < r → g z = ∑ i, (t i).eval z

theorem NilssonGE.mono {g : ℂ → ℂ} {κ κ' : ℝ} (h : NilssonGE g κ) (hκ : κ' ≤ κ) :
    NilssonGE g κ' := by
  obtain ⟨k, t, ha, he, hr⟩ := h
  exact ⟨k, t, ha, fun i => le_trans hκ (he i), hr⟩

end EFun

end
