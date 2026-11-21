-- The recursion `iter` over ℚ, and its integrality.
--   iterQ : the same recursion on vectors of polynomials with rational coefficients;
--           iter (cmat A0) i0 (cvec P) k = cvec (iterQ A0 i0 P k);
--   intPoly : the subring ℤ[X] of ℚ[X];
--   if d·P_i ∈ ℤ[X] and dB·(A0)_{l,i} ∈ ℤ[X] then d·dB^k·(iterQ k)_i ∈ ℤ[X];
--   common denominators of finitely many polynomials / rational numbers.
import Mathlib
import ClaudeLean.EFIter

set_option linter.deprecated false

noncomputable section

namespace EFun
open Polynomial

def iterStepQ {q : ℕ} (A0 : Matrix (Fin q) (Fin q) (Polynomial ℚ)) (i0 s : ℕ)
    (Q : Fin q → Polynomial ℚ) : Fin q → Polynomial ℚ :=
  fun i => stepD A0 i0 Q i - C (s : ℚ) * X ^ (i0 - 1) * Q i

def iterQ {q : ℕ} (A0 : Matrix (Fin q) (Fin q) (Polynomial ℚ)) (i0 : ℕ)
    (P : Fin q → Polynomial ℚ) : ℕ → Fin q → Polynomial ℚ
  | 0 => P
  | k + 1 => iterStepQ A0 i0 (k * i0) (iterQ A0 i0 P k)

theorem iterStep_cvec {q : ℕ} (A0 : Matrix (Fin q) (Fin q) (Polynomial ℚ)) (i0 s : ℕ)
    (Q : Fin q → Polynomial ℚ) :
    iterStep (cmat A0) i0 s (cvec Q) = cvec (iterStepQ A0 i0 s Q) := by
  funext i
  have hs : algebraMap ℚ ℂ (s : ℚ) = (s : ℂ) := map_natCast (algebraMap ℚ ℂ) s
  rw [iterStep_eq, stepD_cvec]
  show (stepD A0 i0 Q i).map (algebraMap ℚ ℂ)
      - C (s : ℂ) * X ^ (i0 - 1) * (Q i).map (algebraMap ℚ ℂ)
    = (stepD A0 i0 Q i - C (s : ℚ) * X ^ (i0 - 1) * Q i).map (algebraMap ℚ ℂ)
  rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, hs]

theorem iter_cvec {q : ℕ} (A0 : Matrix (Fin q) (Fin q) (Polynomial ℚ)) (i0 : ℕ)
    (P : Fin q → Polynomial ℚ) (k : ℕ) :
    iter (cmat A0) i0 (cvec P) k = cvec (iterQ A0 i0 P k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show iterStep (cmat A0) i0 (k * i0) (iter (cmat A0) i0 (cvec P) k)
      = cvec (iterStepQ A0 i0 (k * i0) (iterQ A0 i0 P k))
    rw [ih, iterStep_cvec]

theorem eval_one_iter {q : ℕ} (A0 : Matrix (Fin q) (Fin q) (Polynomial ℚ)) (i0 : ℕ)
    (P : Fin q → Polynomial ℚ) (k : ℕ) (i : Fin q) :
    (iter (cmat A0) i0 (cvec P) k i).eval 1
      = algebraMap ℚ ℂ ((iterQ A0 i0 P k i).eval 1) := by
  rw [iter_cvec]
  exact Polynomial.eval_one_map (algebraMap ℚ ℂ) (iterQ A0 i0 P k i)

/-! ### Polynomials with integer coefficients -/

/-- `ℤ[X]` inside `ℚ[X]`. -/
def intPoly : Subring (Polynomial ℚ) := (Polynomial.mapRingHom (Int.castRingHom ℚ)).range

theorem mem_intPoly {p : Polynomial ℚ} :
    p ∈ intPoly ↔ ∃ a : Polynomial ℤ, a.map (Int.castRingHom ℚ) = p := by
  constructor
  · intro h
    have h' : p ∈ (Polynomial.mapRingHom (Int.castRingHom ℚ)).range := h
    obtain ⟨a, ha⟩ := RingHom.mem_range.mp h'
    exact ⟨a, (congrFun (Polynomial.coe_mapRingHom (Int.castRingHom ℚ)) a).symm.trans ha⟩
  · rintro ⟨a, ha⟩
    have h' : p ∈ (Polynomial.mapRingHom (Int.castRingHom ℚ)).range :=
      RingHom.mem_range.mpr
        ⟨a, (congrFun (Polynomial.coe_mapRingHom (Int.castRingHom ℚ)) a).trans ha⟩
    exact h'

theorem intPoly_X : (X : Polynomial ℚ) ∈ intPoly :=
  mem_intPoly.mpr ⟨X, Polynomial.map_X _⟩

theorem intPoly_C_int (m : ℤ) : C ((m : ℤ) : ℚ) ∈ intPoly :=
  mem_intPoly.mpr ⟨C m, (Polynomial.map_C (Int.castRingHom ℚ)).trans
    (congrArg C (eq_intCast (Int.castRingHom ℚ) m))⟩

theorem intPoly_C_nat (n : ℕ) : C ((n : ℕ) : ℚ) ∈ intPoly := by
  have h := intPoly_C_int (n : ℤ)
  rw [Int.cast_natCast] at h
  exact h

theorem intPoly_derivative {p : Polynomial ℚ} (h : p ∈ intPoly) : derivative p ∈ intPoly := by
  obtain ⟨a, rfl⟩ := mem_intPoly.mp h
  exact mem_intPoly.mpr ⟨derivative a, (Polynomial.derivative_map a (Int.castRingHom ℚ)).symm⟩

theorem intPoly_eval_one {p : Polynomial ℚ} (h : p ∈ intPoly) : ∃ m : ℤ, p.eval 1 = (m : ℚ) := by
  obtain ⟨a, rfl⟩ := mem_intPoly.mp h
  exact ⟨a.eval 1, (Polynomial.eval_one_map (Int.castRingHom ℚ) a).trans
    (eq_intCast (Int.castRingHom ℚ) _)⟩

/-- One step of the recursion multiplies the denominator by `dB`. -/
theorem intPoly_iterStepQ {q : ℕ} (A0 : Matrix (Fin q) (Fin q) (Polynomial ℚ)) (i0 s d dB : ℕ)
    (Q : Fin q → Polynomial ℚ) (hQ : ∀ i, C (d : ℚ) * Q i ∈ intPoly)
    (hA : ∀ l i, C (dB : ℚ) * A0 l i ∈ intPoly) (i : Fin q) :
    C ((d * dB : ℕ) : ℚ) * iterStepQ A0 i0 s Q i ∈ intPoly := by
  have hc : C ((d * dB : ℕ) : ℚ) = C (d : ℚ) * C (dB : ℚ) := by
    rw [Nat.cast_mul, C_mul]
  have hs : ∑ l, (C (dB : ℚ) * A0 l i) * (C (d : ℚ) * Q l)
      = C (d : ℚ) * C (dB : ℚ) * ∑ l, A0 l i * Q l := by
    have h1 : ∑ l, (C (dB : ℚ) * A0 l i) * (C (d : ℚ) * Q l)
        = ∑ l, C (d : ℚ) * C (dB : ℚ) * (A0 l i * Q l) :=
      Finset.sum_congr rfl (fun l _ => by ring)
    exact h1.trans (Finset.mul_sum _ _ _).symm
  have e : C ((d * dB : ℕ) : ℚ) * iterStepQ A0 i0 s Q i
      = C (dB : ℚ) * (X ^ i0 * derivative (C (d : ℚ) * Q i))
        - C (dB : ℚ) * (C (s : ℚ) * X ^ (i0 - 1) * (C (d : ℚ) * Q i))
        + ∑ l, (C (dB : ℚ) * A0 l i) * (C (d : ℚ) * Q l) := by
    rw [hc, hs, derivative_C_mul]
    unfold iterStepQ stepD
    ring
  have m1 : C (dB : ℚ) * (X ^ i0 * derivative (C (d : ℚ) * Q i)) ∈ intPoly :=
    mul_mem (intPoly_C_nat dB) (mul_mem (pow_mem intPoly_X i0) (intPoly_derivative (hQ i)))
  have m2 : C (dB : ℚ) * (C (s : ℚ) * X ^ (i0 - 1) * (C (d : ℚ) * Q i)) ∈ intPoly :=
    mul_mem (intPoly_C_nat dB)
      (mul_mem (mul_mem (intPoly_C_nat s) (pow_mem intPoly_X (i0 - 1))) (hQ i))
  have m3 : ∑ l, (C (dB : ℚ) * A0 l i) * (C (d : ℚ) * Q l) ∈ intPoly :=
    sum_mem (fun l _ => mul_mem (hA l i) (hQ l))
  rw [e]
  exact add_mem (sub_mem m1 m2) m3

theorem intPoly_iterQ {q : ℕ} (A0 : Matrix (Fin q) (Fin q) (Polynomial ℚ)) (i0 d dB : ℕ)
    (P : Fin q → Polynomial ℚ) (hP : ∀ i, C (d : ℚ) * P i ∈ intPoly)
    (hA : ∀ l i, C (dB : ℚ) * A0 l i ∈ intPoly) (k : ℕ) :
    ∀ i, C ((d * dB ^ k : ℕ) : ℚ) * iterQ A0 i0 P k i ∈ intPoly := by
  induction k with
  | zero =>
    intro i
    have e : d * dB ^ 0 = d := by ring
    rw [e]
    exact hP i
  | succ k ih =>
    intro i
    have e : d * dB ^ (k + 1) = d * dB ^ k * dB := by ring
    rw [e]
    exact intPoly_iterStepQ A0 i0 (k * i0) (d * dB ^ k) dB (iterQ A0 i0 P k) ih hA i

/-- The values at `1` of the recursion, with the denominator `d·dB^k`. -/
theorem iterQ_eval_one_int {q : ℕ} (A0 : Matrix (Fin q) (Fin q) (Polynomial ℚ)) (i0 d dB : ℕ)
    (P : Fin q → Polynomial ℚ) (hP : ∀ i, C (d : ℚ) * P i ∈ intPoly)
    (hA : ∀ l i, C (dB : ℚ) * A0 l i ∈ intPoly) (k : ℕ) (i : Fin q) :
    ∃ m : ℤ, ((d * dB ^ k : ℕ) : ℚ) * (iterQ A0 i0 P k i).eval 1 = (m : ℚ) := by
  obtain ⟨m, hm⟩ := intPoly_eval_one (intPoly_iterQ A0 i0 d dB P hP hA k i)
  rw [eval_mul, eval_C] at hm
  exact ⟨m, hm⟩

/-! ### Common denominators -/

/-- `p` has a denominator. -/
def HasDen (p : Polynomial ℚ) : Prop := ∃ d : ℕ, 0 < d ∧ C (d : ℚ) * p ∈ intPoly

theorem hasDen_all (p : Polynomial ℚ) : HasDen p := by
  refine Polynomial.induction_on (motive := HasDen) p ?_ ?_ ?_
  · intro a
    show ∃ d : ℕ, 0 < d ∧ C (d : ℚ) * C a ∈ intPoly
    refine ⟨a.den, a.den_pos, ?_⟩
    have e : C ((a.den : ℕ) : ℚ) * C a = C ((a.num : ℤ) : ℚ) := by
      rw [← C_mul, mul_comm ((a.den : ℕ) : ℚ) a, Rat.mul_den_eq_num]
    rw [e]
    exact intPoly_C_int a.num
  · intro p q hp hq
    have hp1 : ∃ d : ℕ, 0 < d ∧ C (d : ℚ) * p ∈ intPoly := hp
    have hq1 : ∃ d : ℕ, 0 < d ∧ C (d : ℚ) * q ∈ intPoly := hq
    obtain ⟨d1, h1, hp'⟩ := hp1
    obtain ⟨d2, h2, hq'⟩ := hq1
    show ∃ d : ℕ, 0 < d ∧ C (d : ℚ) * (p + q) ∈ intPoly
    refine ⟨d1 * d2, Nat.mul_pos h1 h2, ?_⟩
    have e : C ((d1 * d2 : ℕ) : ℚ) * (p + q)
        = C (d2 : ℚ) * (C (d1 : ℚ) * p) + C (d1 : ℚ) * (C (d2 : ℚ) * q) := by
      rw [Nat.cast_mul, C_mul]
      ring
    rw [e]
    exact add_mem (mul_mem (intPoly_C_nat d2) hp') (mul_mem (intPoly_C_nat d1) hq')
  · intro n a ih
    have ih1 : ∃ d : ℕ, 0 < d ∧ C (d : ℚ) * (C a * X ^ n) ∈ intPoly := ih
    obtain ⟨d, h1, h'⟩ := ih1
    show ∃ d : ℕ, 0 < d ∧ C (d : ℚ) * (C a * X ^ (n + 1)) ∈ intPoly
    refine ⟨d, h1, ?_⟩
    have e : C (d : ℚ) * (C a * X ^ (n + 1)) = (C (d : ℚ) * (C a * X ^ n)) * X := by
      ring
    rw [e]
    exact mul_mem h' intPoly_X

theorem exists_common_den {ι : Type*} [Fintype ι] (p : ι → Polynomial ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∀ x, C (d : ℚ) * p x ∈ intPoly := by
  classical
  have h : ∀ x, ∃ d : ℕ, 0 < d ∧ C (d : ℚ) * p x ∈ intPoly := fun x => hasDen_all (p x)
  choose dx hpos hmem using h
  refine ⟨∏ y, dx y, Finset.prod_pos (fun y _ => hpos y), fun x => ?_⟩
  have e1 : dx x * ∏ y ∈ Finset.univ.erase x, dx y = ∏ y, dx y :=
    Finset.mul_prod_erase Finset.univ dx (Finset.mem_univ x)
  have e : C ((∏ y, dx y : ℕ) : ℚ) * p x
      = C ((∏ y ∈ Finset.univ.erase x, dx y : ℕ) : ℚ) * (C (dx x : ℚ) * p x) := by
    rw [← e1, Nat.cast_mul, C_mul]
    ring
  rw [e]
  exact mul_mem (intPoly_C_nat _) (hmem x)

theorem exists_common_den_rat {ι : Type*} [Fintype ι] (a : ι → ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∀ x, ∃ m : ℤ, (d : ℚ) * a x = (m : ℚ) := by
  classical
  refine ⟨∏ y, (a y).den, Finset.prod_pos (fun y _ => (a y).den_pos), fun x => ?_⟩
  have e1 : (a x).den * ∏ y ∈ Finset.univ.erase x, (a y).den = ∏ y, (a y).den :=
    Finset.mul_prod_erase Finset.univ (fun y => (a y).den) (Finset.mem_univ x)
  have hd : ((∏ y, (a y).den : ℕ) : ℚ)
      = ((∏ y ∈ Finset.univ.erase x, (a y).den : ℕ) : ℚ) * (((a x).den : ℕ) : ℚ) := by
    rw [← e1, Nat.cast_mul]
    exact mul_comm _ _
  refine ⟨((∏ y ∈ Finset.univ.erase x, (a y).den : ℕ) : ℤ) * (a x).num, ?_⟩
  rw [hd, mul_assoc, mul_comm (((a x).den : ℕ) : ℚ) (a x), Rat.mul_den_eq_num, Int.cast_mul,
    Int.cast_natCast]

end EFun

end
