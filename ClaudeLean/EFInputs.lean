-- The two classical inputs of the proof, as propositions (NOT axioms), and the goal.
--   SystemInput        = Lemma 2.1 of the note (André; Beukers / Fischler–Rivoal Prop. 2;
--                        Cauchy and Frobenius for linear differential systems).
--   MultiplicityInput  = Theorem A (Fischler–Rivoal, arXiv:1811.08758, Section 5), in the case used.
-- Nothing is proved here.
import Mathlib
import ClaudeLean.EFNilsson

noncomputable section

namespace EFun
open Polynomial

/-- The matrix `A(z) = z^(-i0) A0(z)` of a system with Laurent polynomial coefficients. -/
def sysMatrix {q : ℕ} (A0 : Matrix (Fin q) (Fin q) (Polynomial ℂ)) (i0 : ℕ) (z : ℂ) :
    Matrix (Fin q) (Fin q) ℂ :=
  (z ^ i0)⁻¹ • A0.map (Polynomial.eval z)

/-- `Y` is a solution of `Y' = A Y` on the disc. -/
def SolvesOn {q : ℕ} (A0 : Matrix (Fin q) (Fin q) (Polynomial ℂ)) (i0 : ℕ)
    (Y : ℂ → Fin q → ℂ) : Prop :=
  ∀ z ∈ Disc, ∀ i : Fin q,
    HasDerivAt (fun w => Y w i) ((sysMatrix A0 i0 z).mulVec (Y z) i) z

/-- `0` is an ordinary point or a regular singularity, in the form in which it is used:
every solution on the disc has components in the Nilsson class at `0`. -/
def RegularAtZero {q : ℕ} (A0 : Matrix (Fin q) (Fin q) (Polynomial ℂ)) (i0 : ℕ) : Prop :=
  ∀ Y : ℂ → Fin q → ℂ, SolvesOn A0 i0 Y → ∀ i : Fin q, ∃ κ : ℝ, NilssonGE (fun z => Y z i) κ

/-- The remainder `R(Y) = ∑ P_i y_i`. -/
def remainder {q : ℕ} (P : Fin q → Polynomial ℂ) (Y : ℂ → Fin q → ℂ) (z : ℂ) : ℂ :=
  ∑ i, (P i).eval z * Y z i

/-- The space of the values at `1` of the solutions with identically zero remainder. -/
def zeroRemainderSpace {q : ℕ} (A0 : Matrix (Fin q) (Fin q) (Polynomial ℂ)) (i0 : ℕ)
    (P : Fin q → Polynomial ℂ) : Submodule ℂ (Fin q → ℂ) :=
  Submodule.span ℂ {v | ∃ Y : ℂ → Fin q → ℂ,
    SolvesOn A0 i0 Y ∧ Y 1 = v ∧ ∀ z ∈ Disc, remainder P Y z = 0}

/-- `ϱ`: the dimension of the space of solutions with zero remainder. -/
def rho {q : ℕ} (A0 : Matrix (Fin q) (Fin q) (Polynomial ℂ)) (i0 : ℕ)
    (P : Fin q → Polynomial ℂ) : ℕ :=
  Module.finrank ℂ (zeroRemainderSpace A0 i0 P)

/-- One step of the recursion for the derivatives of the remainder. If `R(Y)^(k) = z^(-s) ∑ Q_i y_i`
then `R(Y)^(k+1) = z^(-s-i0) ∑ Q'_i y_i` with `Q' = z^i0 (dQ/dz) - s z^(i0-1) Q + ᵗA0 Q`. -/
def iterStep {q : ℕ} (A0 : Matrix (Fin q) (Fin q) (Polynomial ℂ)) (i0 s : ℕ)
    (Q : Fin q → Polynomial ℂ) : Fin q → Polynomial ℂ :=
  fun i => X ^ i0 * derivative (Q i) - C (s : ℂ) * X ^ (i0 - 1) * Q i + ∑ l, A0 l i * Q l

/-- `iter A0 i0 P k = z^(k i0) (d/dz + ᵗA)^k P`, a vector of polynomials. -/
def iter {q : ℕ} (A0 : Matrix (Fin q) (Fin q) (Polynomial ℂ)) (i0 : ℕ)
    (P : Fin q → Polynomial ℂ) : ℕ → Fin q → Polynomial ℂ
  | 0 => P
  | k + 1 => iterStep A0 i0 (k * i0) (iter A0 i0 P k)

/-- The rank of the matrix `((d/dz + ᵗA)^k P)_i (α)`, `0 ≤ k < K0`, `i < q`, for `α ≠ 0`
(the rows are multiplied by the nonzero numbers `α^(k i0)`, which does not change the rank). -/
def rankAt {q : ℕ} (A0 : Matrix (Fin q) (Fin q) (Polynomial ℂ)) (i0 : ℕ)
    (P : Fin q → Polynomial ℂ) (α : ℂ) (K0 : ℕ) : ℕ :=
  (Matrix.of fun (k : Fin K0) (i : Fin q) => (iter A0 i0 P k i).eval α).rank

/-- **Input (A2): the multiplicity estimate** (Theorem A; Fischler–Rivoal, arXiv:1811.08758, §5.2,
Theorem 3 and the statement preceding it), for a system `Y' = A Y` with `A ∈ M_q(ℂ[z, 1/z])` for which
`0` is at worst a regular singularity, vanishing conditions at `0` only, and the rank at a point
`α ≠ 0`. `c1` depends only on the system. -/
def MultiplicityInput : Prop :=
  ∀ (q : ℕ) (A0 : Matrix (Fin q) (Fin q) (Polynomial ℂ)) (i0 : ℕ), RegularAtZero A0 i0 →
    ∃ c1 : ℕ, ∀ (N : ℕ) (P : Fin q → Polynomial ℂ), (∀ i, (P i).natDegree ≤ N) →
      ∀ (J : ℕ) (Y : Fin J → ℂ → Fin q → ℂ) (κ : Fin J → ℝ),
        (∀ j, SolvesOn A0 i0 (Y j)) →
        LinearIndependent ℂ (fun (j : Fin J) => fun (z : Disc) => remainder P (Y j) (z : ℂ)) →
        (∀ j, NilssonGE (remainder P (Y j)) (κ j)) →
        ∀ τ : ℤ,
          ((N : ℝ) + 1) * ((q : ℝ) - (rho A0 i0 P : ℝ)) - (τ : ℝ) ≤ ∑ j, κ j →
          (-(c1 : ℤ) ≤ τ) ∧
          (0 ≤ τ → τ ≤ (N : ℤ) - (c1 : ℤ) → ∀ α : ℂ, α ≠ 0 →
            q ≤ rankAt A0 i0 P α (τ + (c1 : ℤ) - 1).toNat + rho A0 i0 P)

/-- A power series with rational coefficients, read with complex coefficients. -/
def cmap (g : PowerSeries ℚ) : PowerSeries ℂ := PowerSeries.map (algebraMap ℚ ℂ) g

/-- **Input (A1): the differential system** (Lemma 2.1 of the note). For E-functions `g_1, …, g_n`
with rational coefficients such that `1, g_1(1), …, g_n(1)` are linearly independent over `ℚ` there are
E-functions `f_0 = 1, f_1, …, f_m`, linearly independent over `ℂ(z)`, with `z^i0 f' = S0 f`,
`S0` a matrix of polynomials over `ℚ`; rational vectors `c^(i)` with `g_i(1) = c^(i) · f(1)`; and a
matrix function `φ` on the disc with `φ' = -φ S`, `φ(1) = 1`, whose entries are in the Nilsson class
at `0` (that is: `0` is at worst a regular singularity of `Y' = S Y`). -/
def SystemInput : Prop :=
  ∀ (n : ℕ) (g : Fin n → PowerSeries ℚ), (∀ i, IsEFunction (g i)) → ValuesIndependent g →
    ∃ (m : ℕ) (f : Fin (m + 1) → PowerSeries ℚ)
      (S0 : Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial ℚ)) (i0 : ℕ)
      (c : Fin n → Fin (m + 1) → ℚ)
      (φ : ℂ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ),
      f 0 = 1 ∧ (∀ l, IsEFunction (f l)) ∧
      (∀ p : Fin (m + 1) → Polynomial ℂ,
        ∑ l, (p l : PowerSeries ℂ) * cmap (f l) = 0 → p = 0) ∧
      (∀ l, (PowerSeries.X : PowerSeries ℚ) ^ i0 * pderiv (f l)
        = ∑ j, (S0 l j : PowerSeries ℚ) * f j) ∧
      (∀ i, val1 (g i) = ∑ l, (c i l : ℝ) * val1 (f l)) ∧
      φ 1 = 1 ∧
      (∀ z ∈ Disc, ∀ a b, HasDerivAt (fun w => φ w a b)
        (-(φ z * sysMatrix (S0.map (Polynomial.map (algebraMap ℚ ℂ))) i0 z) a b) z) ∧
      (∀ a b, ∃ κ : ℝ, NilssonGE (fun z => φ z a b) κ)

/-- **The goal of the project**: Theorem 1 of the note for every `n`, from the two inputs. -/
def MainGoal : Prop := SystemInput → MultiplicityInput → ∀ n : ℕ, Measure n

end EFun

end
