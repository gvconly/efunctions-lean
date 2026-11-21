-- From the input (A1) (the differential system) to the data of the construction:
--   * linear independence of 1, g_1(1), …, g_n(1) over ℚ with rational (not only integer) coefficients;
--   * the structure `SData` (the data `CData` together with the E-functions f_l and their properties);
--   * `exists_sdata`: for n ≥ 1 the input (A1) gives such data with 1, θ_1, …, θ_n independent over ℚ,
--     θ_i = g_i(1), and c ≠ 0.
import Mathlib
import ClaudeLean.EFConc2

set_option linter.deprecated false

noncomputable section

namespace EFun

/-- `1, g_1(1), …, g_n(1)` are linearly independent over `ℚ`: rational coefficients. -/
theorem valuesIndependent_rat {n : ℕ} {g : Fin n → PowerSeries ℚ} (hInd : ValuesIndependent g)
    (q : Fin (n + 1) → ℚ)
    (hq : (q 0 : ℝ) + ∑ i : Fin n, (q i.succ : ℝ) * val1 (g i) = 0) : q = 0 := by
  -- a common denominator
  have hden : ∀ κ : Fin (n + 1),
      (((q κ).num * ((∏ κ' ∈ Finset.univ.erase κ, (q κ').den : ℕ) : ℤ) : ℤ) : ℚ)
        = q κ * ((∏ κ', (q κ').den : ℕ) : ℚ) := by
    intro κ
    have e : (∏ κ', (q κ').den : ℕ)
        = (q κ).den * ∏ κ' ∈ Finset.univ.erase κ, (q κ').den :=
      (Finset.mul_prod_erase Finset.univ (fun κ' => (q κ').den) (Finset.mem_univ κ)).symm
    have e2 : ((∏ κ', (q κ').den : ℕ) : ℚ)
        = ((q κ).den : ℚ) * ((∏ κ' ∈ Finset.univ.erase κ, (q κ').den : ℕ) : ℚ) := by
      rw [e, Nat.cast_mul]
    rw [Int.cast_mul, Int.cast_natCast, e2, ← mul_assoc, Rat.mul_den_eq_num]
  have hd0 : 0 < ∏ κ', (q κ').den := Finset.prod_pos (fun κ' _ => (q κ').den_pos)
  obtain ⟨d, hd, hdd⟩ : ∃ d : ℕ, 0 < d ∧ d = ∏ κ', (q κ').den := ⟨_, hd0, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Fin (n + 1) → ℤ, ∀ κ, ((h κ : ℤ) : ℚ) = q κ * (d : ℚ) :=
    ⟨fun κ => (q κ).num * ((∏ κ' ∈ Finset.univ.erase κ, (q κ').den : ℕ) : ℤ),
      fun κ => by rw [hdd]; exact hden κ⟩
  have hreal : ∀ κ, ((h κ : ℤ) : ℝ) = (q κ : ℝ) * (d : ℝ) := by
    intro κ
    have h1 : (((h κ : ℤ) : ℚ) : ℝ) = ((q κ * (d : ℚ) : ℚ) : ℝ) :=
      congrArg (fun x : ℚ => (x : ℝ)) (hh κ)
    exact_mod_cast h1
  have hsum : ((h 0 : ℤ) : ℝ) + ∑ i : Fin n, ((h i.succ : ℤ) : ℝ) * val1 (g i)
      = (d : ℝ) * ((q 0 : ℝ) + ∑ i : Fin n, (q i.succ : ℝ) * val1 (g i)) := by
    rw [mul_add, Finset.mul_sum, hreal 0]
    exact congrArg₂ (fun a b : ℝ => a + b) (mul_comm _ _)
      (Finset.sum_congr rfl (fun i _ => by rw [hreal i.succ]; ring))
  rw [hq, mul_zero] at hsum
  have h0 := hInd h hsum
  funext κ
  have h2 : ((h κ : ℤ) : ℚ) = 0 := by simp [h0]
  have h1 : q κ * (d : ℚ) = 0 := (hh κ).symm.trans h2
  have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hd)
  exact (mul_eq_zero.mp h1).resolve_right hdq

/-- The data of the construction together with the E-functions. -/
structure SData (n m : ℕ) where
  A : CData n (m + 1)
  f : Fin (m + 1) → PowerSeries ℚ
  hf0 : f 0 = 1
  hf : ∀ l, IsEFunction (f l)
  hfind : ∀ p : Fin (m + 1) → Polynomial ℂ,
    ∑ l, (p l : PowerSeries ℂ) * cmap (f l) = 0 → p = 0
  hS : ∀ l, (PowerSeries.X : PowerSeries ℚ) ^ A.i0 * pderiv (f l)
    = ∑ j, (A.S0 l j : PowerSeries ℚ) * f j
  hξ : ∀ l, A.ξ l = fvec f 1 l
  hφN : ∀ a b, ∃ κ : ℝ, NilssonGE (fun z => A.φ z a b) κ

/-- **From the input (A1) to the data of the construction** (`n ≥ 1`). -/
theorem exists_sdata (hSys : SystemInput) {n : ℕ} (hn : 1 ≤ n) (g : Fin n → PowerSeries ℚ)
    (hg : ∀ i, IsEFunction (g i)) (hInd : ValuesIndependent g) :
    ∃ (m : ℕ) (B : SData n m), B.A.Indep ∧ (∃ i l, B.A.c i l ≠ 0) ∧
      ∀ i, B.A.θ i.succ = ((val1 (g i) : ℝ) : ℂ) := by
  obtain ⟨m, f, S0, i0, c, φ, hf0, hf, hfind, hODE, hval, hφ1, hφ, hφN⟩ := hSys n g hg hInd
  -- the values θ_i
  have hθ : ∀ i : Fin n, ∑ l, algebraMap ℚ ℂ (c i l) * fvec f 1 l = ((val1 (g i) : ℝ) : ℂ) := by
    intro i
    rw [hval i, Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [Complex.ofReal_mul, fvec_one, Complex.ofReal_ratCast, eq_ratCast (algebraMap ℚ ℂ) (c i l)]
  refine ⟨m, ⟨⟨S0, i0, φ, hφ1, hφ, c, fun l => fvec f 1 l⟩, f, hf0, hf, hfind, hODE,
    fun l => rfl, hφN⟩, ?_, ?_, fun i => hθ i⟩
  · -- independence over ℚ
    intro q hq
    have hq2 : algebraMap ℚ ℂ (q 0)
        + ∑ i : Fin n, (∑ l, algebraMap ℚ ℂ (c i l) * fvec f 1 l) * algebraMap ℚ ℂ (q i.succ)
          = 0 := by
      have e := Fin.sum_univ_succ (fun κ : Fin (n + 1) =>
        (CData.θ (⟨S0, i0, φ, hφ1, hφ, c, fun l => fvec f 1 l⟩ : CData n (m + 1))) κ
          * algebraMap ℚ ℂ (q κ))
      have e' : (0 : ℂ) = 1 * algebraMap ℚ ℂ (q 0)
          + ∑ i : Fin n, (∑ l, algebraMap ℚ ℂ (c i l) * fvec f 1 l) * algebraMap ℚ ℂ (q i.succ) :=
        hq.symm.trans e
      rw [one_mul] at e'
      exact e'.symm
    have h1 : (((q 0 : ℝ) + ∑ i : Fin n, (q i.succ : ℝ) * val1 (g i) : ℝ) : ℂ) = 0 := by
      refine Eq.trans ?_ hq2
      rw [Complex.ofReal_add, Complex.ofReal_sum]
      refine congrArg₂ (fun a b : ℂ => a + b) ?_ ?_
      · rw [Complex.ofReal_ratCast, eq_ratCast (algebraMap ℚ ℂ) (q 0)]
      · refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Complex.ofReal_mul, Complex.ofReal_ratCast, hθ i,
          eq_ratCast (algebraMap ℚ ℂ) (q i.succ), mul_comm]
    have hq' : (q 0 : ℝ) + ∑ i : Fin n, (q i.succ : ℝ) * val1 (g i) = 0 := by
      exact_mod_cast h1
    exact valuesIndependent_rat hInd q hq'
  · -- c ≠ 0
    by_contra hcon
    have hc0 : ∀ i l, c i l = 0 := by
      intro i l
      by_contra h
      exact hcon ⟨i, l, h⟩
    have hv : ∀ i, val1 (g i) = 0 := by
      intro i
      rw [hval i]
      exact Finset.sum_eq_zero (fun l _ => by rw [hc0 i l]; simp)
    have hsum : (((fun κ : Fin (n + 1) => if κ = 0 then (0 : ℤ) else 1) 0 : ℤ) : ℝ)
        + ∑ i : Fin n, (((fun κ : Fin (n + 1) => if κ = 0 then (0 : ℤ) else 1) i.succ : ℤ) : ℝ)
            * val1 (g i) = 0 := by
      have e : ∑ i : Fin n,
          (((fun κ : Fin (n + 1) => if κ = 0 then (0 : ℤ) else 1) i.succ : ℤ) : ℝ) * val1 (g i)
            = 0 :=
        Finset.sum_eq_zero (fun i _ => by rw [hv i, mul_zero])
      rw [e]
      simp
    have h0 := hInd (fun κ : Fin (n + 1) => if κ = 0 then (0 : ℤ) else 1) hsum
    have h1 := congrFun h0 (Fin.succ (⟨0, hn⟩ : Fin n))
    have h2 : (if (Fin.succ (⟨0, hn⟩ : Fin n)) = 0 then (0 : ℤ) else 1) = 0 := h1
    rw [if_neg (Fin.succ_ne_zero _)] at h2
    exact one_ne_zero h2

end EFun

end
