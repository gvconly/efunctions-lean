-- From the measure of linear independence (Theorem 1) to irrationality measures.
-- No matrices and no number fields here.
--  Part 1 (linear algebra over ℤ, by hand).  For real numbers γ_1..γ_m there are indices s_1..s_n
--     with 1, γ_{s_1}, .., γ_{s_n} linearly independent over ℚ (IndepR) and every γ_k a rational
--     combination of them (RepR)                                                  : exists_rep
--  Part 2.  The measure without the hypothesis of independence: if the γ_k are values at 1 of
--     E-functions then  |a_0 + ∑ a_k γ_k| ≥ κ H^(-n-ε)  for all integer vectors a for which the
--     form does not vanish                                                        : measure_dep
--  Part 3.  A real irrational root λ of a monic polynomial of degree d whose coefficients are
--     values at 1 of E-functions satisfies |λ - p/q| ≥ C q^(-d(n+1)-ε), n ≤ d     : root_measure
import Mathlib
import ClaudeLean.EFMain

set_option linter.deprecated false

noncomputable section

namespace EFun

/-! ### Part 1: a maximal independent subfamily -/

/-- `x` followed by `f`. -/
def fcons {β : Type} {n : ℕ} (x : β) (f : Fin n → β) : Fin (n + 1) → β :=
  fun κ => Fin.cases x f κ

theorem fcons_zero {β : Type} {n : ℕ} (x : β) (f : Fin n → β) : fcons x f 0 = x := rfl

theorem fcons_succ {β : Type} {n : ℕ} (x : β) (f : Fin n → β) (i : Fin n) :
    fcons x f i.succ = f i := rfl

/-- `1, v_1, …, v_n` are linearly independent over `ℚ` (stated with integer coefficients). -/
def IndepR {n : ℕ} (v : Fin n → ℝ) : Prop :=
  ∀ h : Fin (n + 1) → ℤ, (h 0 : ℝ) + ∑ i : Fin n, (h i.succ : ℝ) * v i = 0 → h = 0

/-- A nonzero integer multiple of `x` is an integer combination of `1, v_1, …, v_n`. -/
def RepR {n : ℕ} (v : Fin n → ℝ) (x : ℝ) : Prop :=
  ∃ (e : ℤ) (r : Fin (n + 1) → ℤ), e ≠ 0 ∧
    (e : ℝ) * x = (r 0 : ℝ) + ∑ i : Fin n, (r i.succ : ℝ) * v i

theorem indepR_zero (v : Fin 0 → ℝ) : IndepR v := by
  intro h hh
  rw [Fin.sum_univ_zero, add_zero] at hh
  have h0 : h 0 = 0 := by exact_mod_cast hh
  funext i
  have hi : i = 0 := Fin.fin_one_eq_zero i
  rw [hi]
  exact h0

theorem repR_one {n : ℕ} (v : Fin n → ℝ) : RepR v 1 := by
  refine ⟨1, fcons 1 (fun _ => 0), one_ne_zero, ?_⟩
  show ((1 : ℤ) : ℝ) * 1 = ((1 : ℤ) : ℝ) + ∑ i : Fin n, ((0 : ℤ) : ℝ) * v i
  simp

theorem repR_head {n : ℕ} (w : Fin (n + 1) → ℝ) : RepR w (w 0) := by
  refine ⟨1, fcons 0 (fcons 1 (fun _ => 0)), one_ne_zero, ?_⟩
  rw [Fin.sum_univ_succ]
  show ((1 : ℤ) : ℝ) * w 0
    = ((0 : ℤ) : ℝ) + (((1 : ℤ) : ℝ) * w 0 + ∑ i : Fin n, ((0 : ℤ) : ℝ) * w i.succ)
  simp

theorem repR_tail {n : ℕ} (w : Fin (n + 1) → ℝ) (v : Fin n → ℝ) (hv : ∀ i, w i.succ = v i)
    {y : ℝ} (h : RepR v y) : RepR w y := by
  obtain ⟨e, r, he, hr⟩ := h
  refine ⟨e, fcons (r 0) (fcons 0 (fun i => r i.succ)), he, ?_⟩
  rw [Fin.sum_univ_succ]
  show (e : ℝ) * y
    = (r 0 : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ∑ i : Fin n, (r i.succ : ℝ) * w i.succ)
  rw [Int.cast_zero, zero_mul, zero_add, hr]
  simp only [hv]

/-- If `1, w_1, …, w_n` are independent and `1, w_0, w_1, …, w_n` are not, then `w_0` is a
rational combination of `1, w_1, …, w_n`. -/
theorem rep_of_not_indep {n : ℕ} (w : Fin (n + 1) → ℝ) (v : Fin n → ℝ)
    (hv : ∀ i, w i.succ = v i) (hI : IndepR v) (hA : ¬ IndepR w) : RepR v (w 0) := by
  by_contra hcon
  apply hA
  intro h hrel
  rw [Fin.sum_univ_succ] at hrel
  have hsum : ∑ i : Fin n, ((h i.succ.succ : ℤ) : ℝ) * w i.succ
      = ∑ i : Fin n, ((h i.succ.succ : ℤ) : ℝ) * v i :=
    Finset.sum_congr rfl (fun i _ => by rw [hv i])
  rw [hsum] at hrel
  by_cases h1 : h (Fin.succ 0) = 0
  · have hrel' : ((fcons (h 0) (fun i : Fin n => h i.succ.succ) 0 : ℤ) : ℝ)
        + ∑ i : Fin n, ((fcons (h 0) (fun i : Fin n => h i.succ.succ) i.succ : ℤ) : ℝ) * v i
        = 0 := by
      show ((h 0 : ℤ) : ℝ) + ∑ i : Fin n, ((h i.succ.succ : ℤ) : ℝ) * v i = 0
      rw [h1, Int.cast_zero, zero_mul, zero_add] at hrel
      exact hrel
    have h0 := hI _ hrel'
    funext l
    induction l using Fin.cases with
    | zero => exact congrFun h0 0
    | succ l' =>
      induction l' using Fin.cases with
      | zero => exact h1
      | succ l'' => exact congrFun h0 l''.succ
  · exfalso
    apply hcon
    refine ⟨-h (Fin.succ 0), fcons (h 0) (fun i : Fin n => h i.succ.succ),
      neg_ne_zero.mpr h1, ?_⟩
    show ((-h (Fin.succ 0) : ℤ) : ℝ) * w 0
      = ((h 0 : ℤ) : ℝ) + ∑ i : Fin n, ((h i.succ.succ : ℤ) : ℝ) * v i
    rw [Int.cast_neg]
    linarith

/-- **A maximal independent subfamily.** -/
theorem exists_rep : ∀ (m : ℕ) (γ : Fin m → ℝ), ∃ (n : ℕ) (s : Fin n → Fin m), n ≤ m ∧
    IndepR (fun i => γ (s i)) ∧ ∀ k, RepR (fun i => γ (s i)) (γ k) := by
  intro m
  induction m with
  | zero =>
    intro γ
    exact ⟨0, fun i => i.elim0, le_refl 0, indepR_zero _, fun k => k.elim0⟩
  | succ m ih =>
    intro γ
    obtain ⟨n, s, hn, hI, hR⟩ := ih (fun k => γ k.castSucc)
    obtain ⟨s', hs0, hss⟩ : ∃ s' : Fin (n + 1) → Fin (m + 1),
        s' 0 = Fin.last m ∧ ∀ i, s' i.succ = (s i).castSucc :=
      ⟨fcons (Fin.last m) (fun i => (s i).castSucc), rfl, fun i => rfl⟩
    have hv : ∀ i : Fin n, (fun i : Fin (n + 1) => γ (s' i)) i.succ
        = (fun i : Fin n => γ (s i).castSucc) i := fun i => congrArg γ (hss i)
    by_cases hA : IndepR (fun i : Fin (n + 1) => γ (s' i))
    · refine ⟨n + 1, s', Nat.succ_le_succ hn, hA, fun k => ?_⟩
      induction k using Fin.lastCases with
      | last =>
        have h : RepR (fun i : Fin (n + 1) => γ (s' i)) (γ (s' 0)) :=
          repR_head (fun i : Fin (n + 1) => γ (s' i))
        rw [hs0] at h
        exact h
      | cast k' =>
        exact repR_tail (fun i : Fin (n + 1) => γ (s' i)) (fun i : Fin n => γ (s i).castSucc)
          hv (hR k')
    · refine ⟨n, fun i => (s i).castSucc, Nat.le_succ_of_le hn, hI, fun k => ?_⟩
      induction k using Fin.lastCases with
      | last =>
        have h : RepR (fun i : Fin n => γ (s i).castSucc) (γ (s' 0)) :=
          rep_of_not_indep (fun i : Fin (n + 1) => γ (s' i))
            (fun i : Fin n => γ (s i).castSucc) hv hI hA
        rw [hs0] at h
        exact h
      | cast k' => exact hR k'

/-! ### Part 2: the measure without the hypothesis of independence -/

/-- A common denominator for finitely many representations. -/
theorem common_rep {J : Type} [Fintype J] {n : ℕ} (v : Fin n → ℝ) (γ : J → ℝ)
    (hR : ∀ o, RepR v (γ o)) :
    ∃ (E : ℤ) (ρ : J → Fin (n + 1) → ℤ), E ≠ 0 ∧
      ∀ o, (E : ℝ) * γ o = (ρ o 0 : ℝ) + ∑ i : Fin n, (ρ o i.succ : ℝ) * v i := by
  classical
  have hR' : ∀ o, ∃ (e : ℤ) (r : Fin (n + 1) → ℤ), e ≠ 0 ∧
      (e : ℝ) * γ o = (r 0 : ℝ) + ∑ i : Fin n, (r i.succ : ℝ) * v i := hR
  choose e r he hr using hR'
  refine ⟨∏ o, e o, fun o l => (∏ o' ∈ Finset.univ.erase o, e o') * r o l,
    Finset.prod_ne_zero_iff.mpr (fun o _ => he o), fun o => ?_⟩
  have key : ∀ Ek : ℤ, ((e o * Ek : ℤ) : ℝ) * γ o
      = ((Ek * r o 0 : ℤ) : ℝ) + ∑ i : Fin n, ((Ek * r o i.succ : ℤ) : ℝ) * v i := by
    intro Ek
    have e3 : ∑ i : Fin n, ((Ek * r o i.succ : ℤ) : ℝ) * v i
        = (Ek : ℝ) * ∑ i : Fin n, (r o i.succ : ℝ) * v i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Int.cast_mul, mul_assoc]
    have e4 : ((e o * Ek : ℤ) : ℝ) * γ o = (Ek : ℝ) * ((e o : ℝ) * γ o) := by
      rw [Int.cast_mul]
      ring
    rw [e3, e4, hr o, Int.cast_mul, mul_add]
  have e1 : (∏ o', e o') = e o * ∏ o' ∈ Finset.univ.erase o, e o' :=
    (Finset.mul_prod_erase Finset.univ e (Finset.mem_univ o)).symm
  rw [e1]
  exact key _

theorem height_le {n : ℕ} (h : Fin n → ℤ) (X : ℝ) (hX : 1 ≤ X)
    (hh : ∀ i, |((h i : ℤ) : ℝ)| ≤ X) : height h ≤ X := by
  unfold height
  refine max_le hX ?_
  have hsup : (Finset.univ.sup fun i => (h i).natAbs) ≤ ⌊X⌋₊ := by
    refine Finset.sup_le (fun i _ => ?_)
    refine Nat.le_floor ?_
    rw [← abs_intCast_eq]
    exact hh i
  exact (Nat.cast_le.mpr hsup).trans (Nat.floor_le (by linarith))

theorem abs_le_height {n : ℕ} (h : Fin n → ℤ) (i : Fin n) : |((h i : ℤ) : ℝ)| ≤ height h := by
  have hsup : (((h i).natAbs : ℕ) : ℝ)
      ≤ ((Finset.univ.sup fun i => (h i).natAbs : ℕ) : ℝ) := by
    exact_mod_cast Finset.le_sup (f := fun i => (h i).natAbs) (Finset.mem_univ i)
  exact (le_of_eq (abs_intCast_eq (h i))).trans (hsup.trans (le_max_right _ _))

theorem rpow_anti {x y w : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hw : 0 ≤ w) :
    y ^ (-w) ≤ x ^ (-w) := by
  rw [Real.rpow_neg hx.le, Real.rpow_neg (hx.le.trans hxy), inv_eq_one_div, inv_eq_one_div]
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hx w) (Real.rpow_le_rpow hx.le hxy hw)

/-- Lower bounds for integer combinations of numbers which are rational combinations of
`1, v_1, …, v_n`, from a measure of linear independence of `1, v_1, …, v_n`. -/
theorem form_lower {J : Type} [Fintype J] {n : ℕ} (v : Fin n → ℝ) (γ : J → ℝ)
    (hR : ∀ o, RepR v (γ o)) (w κ0 : ℝ) (hw : 0 ≤ w) (hκ0 : 0 < κ0)
    (hmeas : ∀ H : Fin (n + 1) → ℤ, H ≠ 0 →
      κ0 * height H ^ (-w) ≤ |(H 0 : ℝ) + ∑ i : Fin n, (H i.succ : ℝ) * v i|) :
    ∃ κ1 : ℝ, 0 < κ1 ∧ ∀ (a : J → ℤ) (A : ℝ), 1 ≤ A → (∀ o, |((a o : ℤ) : ℝ)| ≤ A) →
      ∑ o, (a o : ℝ) * γ o ≠ 0 → κ1 * A ^ (-w) ≤ |∑ o, (a o : ℝ) * γ o| := by
  classical
  obtain ⟨E, ρ, hE, hρ⟩ := common_rep v γ hR
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ∑ l : Fin (n + 1), ∑ o, |((ρ o l : ℤ) : ℝ)| := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hB]
    exact Finset.sum_nonneg (fun l _ => Finset.sum_nonneg (fun o _ => abs_nonneg _))
  have hEpos : 0 < |(E : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hE)
  have hB1pos : 0 < B + 1 := by linarith
  refine ⟨κ0 * (B + 1) ^ (-w) / |(E : ℝ)|,
    div_pos (mul_pos hκ0 (Real.rpow_pos_of_pos hB1pos _)) hEpos, ?_⟩
  intro a A hA ha hne
  have hA0 : 0 ≤ A := by linarith
  obtain ⟨H, hH⟩ : ∃ H : Fin (n + 1) → ℤ, ∀ l, H l = ∑ o, a o * ρ o l :=
    ⟨fun l => ∑ o, a o * ρ o l, fun l => rfl⟩
  have hcast : ∀ l, ((H l : ℤ) : ℝ) = ∑ o, (a o : ℝ) * (ρ o l : ℝ) := by
    intro l
    rw [hH l, Int.cast_sum]
    exact Finset.sum_congr rfl (fun o _ => Int.cast_mul _ _)
  have hid : ((H 0 : ℤ) : ℝ) + ∑ i : Fin n, ((H i.succ : ℤ) : ℝ) * v i
      = (E : ℝ) * ∑ o, (a o : ℝ) * γ o := by
    have t0 : ∀ i : Fin n, ((H i.succ : ℤ) : ℝ) * v i
        = ∑ o, (a o : ℝ) * ((ρ o i.succ : ℝ) * v i) := by
      intro i
      rw [hcast, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun o _ => mul_assoc _ _ _)
    have t1 : ∑ i : Fin n, ((H i.succ : ℤ) : ℝ) * v i
        = ∑ o, (a o : ℝ) * ∑ i : Fin n, (ρ o i.succ : ℝ) * v i := by
      calc ∑ i : Fin n, ((H i.succ : ℤ) : ℝ) * v i
          = ∑ i : Fin n, ∑ o, (a o : ℝ) * ((ρ o i.succ : ℝ) * v i) :=
            Finset.sum_congr rfl (fun i _ => t0 i)
        _ = ∑ o, ∑ i : Fin n, (a o : ℝ) * ((ρ o i.succ : ℝ) * v i) := Finset.sum_comm
        _ = ∑ o, (a o : ℝ) * ∑ i : Fin n, (ρ o i.succ : ℝ) * v i :=
            Finset.sum_congr rfl (fun o _ => by rw [Finset.mul_sum])
    have t2 : (E : ℝ) * ∑ o, (a o : ℝ) * γ o
        = ∑ o, (a o : ℝ) * (ρ o 0 : ℝ)
          + ∑ o, (a o : ℝ) * ∑ i : Fin n, (ρ o i.succ : ℝ) * v i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun o _ => ?_)
      rw [← mul_add, ← hρ o]
      ring
    rw [hcast 0, t1, t2]
  have hHne : H ≠ 0 := by
    intro h0
    apply hne
    have h1 : (E : ℝ) * ∑ o, (a o : ℝ) * γ o = 0 := by
      rw [← hid, h0]
      simp
    exact (mul_eq_zero.mp h1).resolve_left (Int.cast_ne_zero.mpr hE)
  have hHb : ∀ l, |((H l : ℤ) : ℝ)| ≤ (B + 1) * A := by
    intro l
    rw [hcast l]
    have h1 : |∑ o, (a o : ℝ) * (ρ o l : ℝ)| ≤ ∑ o, |(a o : ℝ) * (ρ o l : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ o, |(a o : ℝ) * (ρ o l : ℝ)| ≤ ∑ o, A * |((ρ o l : ℤ) : ℝ)| := by
      refine Finset.sum_le_sum (fun o _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (ha o) (abs_nonneg _)
    have h3 : ∑ o, A * |((ρ o l : ℤ) : ℝ)| = A * ∑ o, |((ρ o l : ℤ) : ℝ)| := by
      rw [Finset.mul_sum]
    have h4 : ∑ o, |((ρ o l : ℤ) : ℝ)| ≤ B := by
      rw [hB]
      exact Finset.single_le_sum (f := fun l' : Fin (n + 1) => ∑ o, |((ρ o l' : ℤ) : ℝ)|)
        (fun l' _ => Finset.sum_nonneg (fun o _ => abs_nonneg _)) (Finset.mem_univ l)
    have h5 : A * ∑ o, |((ρ o l : ℤ) : ℝ)| ≤ A * B := mul_le_mul_of_nonneg_left h4 hA0
    have h6 : A * B ≤ (B + 1) * A := by
      rw [add_mul, one_mul, mul_comm A B]
      linarith
    exact h1.trans (h2.trans ((le_of_eq h3).trans (h5.trans h6)))
  have hX1 : 1 ≤ (B + 1) * A := by
    have h := mul_le_mul (show (1 : ℝ) ≤ B + 1 by linarith) hA zero_le_one hB1pos.le
    linarith
  have hht : height H ≤ (B + 1) * A := height_le H _ hX1 hHb
  have hh1 : 0 < height H := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h7 : ((B + 1) * A) ^ (-w) ≤ height H ^ (-w) := rpow_anti hh1 hht hw
  have h8 : ((B + 1) * A) ^ (-w) = (B + 1) ^ (-w) * A ^ (-w) :=
    Real.mul_rpow hB1pos.le hA0
  have h9 := hmeas H hHne
  rw [hid, abs_mul] at h9
  have h10 : κ0 * ((B + 1) ^ (-w) * A ^ (-w)) ≤ |(E : ℝ)| * |∑ o, (a o : ℝ) * γ o| := by
    rw [← h8]
    exact (mul_le_mul_of_nonneg_left h7 hκ0.le).trans h9
  rw [div_mul_eq_mul_div, div_le_iff₀ hEpos]
  calc κ0 * (B + 1) ^ (-w) * A ^ (-w) = κ0 * ((B + 1) ^ (-w) * A ^ (-w)) := mul_assoc _ _ _
    _ ≤ |(E : ℝ)| * |∑ o, (a o : ℝ) * γ o| := h10
    _ = |∑ o, (a o : ℝ) * γ o| * |(E : ℝ)| := mul_comm _ _

/-- **The measure without the hypothesis of independence.**  For E-functions `c_1, …, c_m` there
are `n ≤ m` and indices `s_1, …, s_n` such that `1, c_{s_1}(1), …, c_{s_n}(1)` is a basis over `ℚ`
of the span of `1, c_1(1), …, c_m(1)`, and every integer combination of `1, c_1(1), …, c_m(1)` which
does not vanish is at least `κ H^(-n-ε)`. -/
theorem measure_dep (hM : ∀ n, Measure n) {m : ℕ} (c : Fin m → PowerSeries ℚ)
    (hc : ∀ k, IsEFunction (c k)) :
    ∃ (n : ℕ) (s : Fin n → Fin m), n ≤ m ∧ IndepR (fun i => val1 (c (s i))) ∧
      (∀ k, RepR (fun i => val1 (c (s i))) (val1 (c k))) ∧
      ∀ ε : ℝ, 0 < ε → ∃ κ : ℝ, 0 < κ ∧ ∀ a : Fin (m + 1) → ℤ,
        (a 0 : ℝ) + ∑ k : Fin m, (a k.succ : ℝ) * val1 (c k) ≠ 0 →
        κ * height a ^ (-((n : ℝ) + ε))
          ≤ |(a 0 : ℝ) + ∑ k : Fin m, (a k.succ : ℝ) * val1 (c k)| := by
  obtain ⟨n, s, hn, hI, hR⟩ := exists_rep m (fun k => val1 (c k))
  refine ⟨n, s, hn, hI, hR, fun ε hε => ?_⟩
  obtain ⟨κ0, hκ0, hmeas⟩ := hM n (fun i => c (s i)) (fun i => hc (s i)) hI ε hε
  have hmeas' : ∀ H : Fin (n + 1) → ℤ, H ≠ 0 → κ0 * height H ^ (-((n : ℝ) + ε))
      ≤ |(H 0 : ℝ) + ∑ i : Fin n, (H i.succ : ℝ) * val1 (c (s i))| := by
    intro H hH
    have h := hmeas H hH
    have e : -(n : ℝ) - ε = -((n : ℝ) + ε) := by ring
    rw [e] at h
    exact h
  have hRall : ∀ o : Fin (m + 1),
      RepR (fun i => val1 (c (s i))) (fcons 1 (fun k => val1 (c k)) o) := by
    intro o
    induction o using Fin.cases with
    | zero => exact repR_one _
    | succ k => exact hR k
  have hw0 : 0 ≤ (n : ℝ) + ε := by
    have h := Nat.cast_nonneg (α := ℝ) n
    linarith
  obtain ⟨κ1, hκ1, hlow⟩ := form_lower (fun i => val1 (c (s i)))
    (fcons 1 (fun k => val1 (c k))) hRall ((n : ℝ) + ε) κ0 hw0 hκ0 hmeas'
  refine ⟨κ1, hκ1, fun a hne => ?_⟩
  have hsum : ∑ o : Fin (m + 1), (a o : ℝ) * fcons 1 (fun k => val1 (c k)) o
      = (a 0 : ℝ) + ∑ k : Fin m, (a k.succ : ℝ) * val1 (c k) := by
    rw [Fin.sum_univ_succ]
    show (a 0 : ℝ) * 1 + ∑ k : Fin m, (a k.succ : ℝ) * val1 (c k) = _
    rw [mul_one]
  have h := hlow a (height a) (le_max_left _ _) (abs_le_height a) (by rw [hsum]; exact hne)
  rw [hsum] at h
  exact h

/-! ### Part 3: rational approximations to a root -/

theorem scale_pow (p q : ℝ) (hq : q ≠ 0) (d k : ℕ) (hk : k ≤ d) :
    q ^ d * (p / q) ^ k = p ^ k * q ^ (d - k) := by
  have h0 : q ^ d = q ^ k * q ^ (d - k) := by rw [← pow_add, Nat.add_sub_of_le hk]
  have h1 : (p / q) ^ k * q ^ k = p ^ k := by rw [← mul_pow, div_mul_cancel₀ _ hq]
  calc q ^ d * (p / q) ^ k = (p / q) ^ k * q ^ k * q ^ (d - k) := by
        rw [h0]
        ring
    _ = p ^ k * q ^ (d - k) := by rw [h1]

/-- `q^d χ(p/q) = p^d + ∑_{k<d} p^k q^(d-k) χ_k` for a monic polynomial of degree `d`. -/
theorem form_eq_eval (χ : Polynomial ℝ) (d : ℕ) (hmon : χ.Monic) (hdeg : χ.natDegree = d)
    (p q : ℝ) (hq : q ≠ 0) :
    p ^ d + ∑ k : Fin d, (p ^ (k : ℕ) * q ^ (d - (k : ℕ))) * χ.coeff (k : ℕ)
      = q ^ d * χ.eval (p / q) := by
  have hlead : χ.coeff d = 1 := by
    rw [← hdeg]
    exact hmon.coeff_natDegree
  have h1 : χ.eval (p / q) = ∑ k ∈ Finset.range (d + 1), χ.coeff k * (p / q) ^ k := by
    rw [Polynomial.eval_eq_sum_range, hdeg]
  have h2 : ∑ k ∈ Finset.range (d + 1), χ.coeff k * (p / q) ^ k
      = ∑ k ∈ Finset.range d, χ.coeff k * (p / q) ^ k + (p / q) ^ d := by
    rw [Finset.sum_range_succ, hlead, one_mul]
  have h3 : q ^ d * (p / q) ^ d = p ^ d := by
    rw [scale_pow p q hq d d (le_refl d), Nat.sub_self, pow_zero, mul_one]
  have h4 : q ^ d * ∑ k ∈ Finset.range d, χ.coeff k * (p / q) ^ k
      = ∑ k ∈ Finset.range d, (p ^ k * q ^ (d - k)) * χ.coeff k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hkd : k ≤ d := (Finset.mem_range.mp hk).le
    rw [← scale_pow p q hq d k hkd]
    ring
  have h5 : ∑ k ∈ Finset.range d, (p ^ k * q ^ (d - k)) * χ.coeff k
      = ∑ k : Fin d, (p ^ (k : ℕ) * q ^ (d - (k : ℕ))) * χ.coeff (k : ℕ) :=
    Finset.sum_range (fun k => (p ^ k * q ^ (d - k)) * χ.coeff k)
  rw [h1, h2, mul_add, h3, h4, h5]
  exact add_comm _ _

/-- A polynomial is bounded on `[x0 - 1, x0 + 1]`. -/
theorem poly_bounded (P : Polynomial ℝ) (x0 : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, |x0 - x| ≤ 1 → |P.eval x| ≤ B := by
  have hnn : 0 ≤ ∑ k ∈ Finset.range (P.natDegree + 1), |P.coeff k| * (|x0| + 1) ^ k :=
    Finset.sum_nonneg (fun k _ => mul_nonneg (abs_nonneg _)
      (pow_nonneg (by linarith [abs_nonneg x0]) k))
  refine ⟨∑ k ∈ Finset.range (P.natDegree + 1), |P.coeff k| * (|x0| + 1) ^ k + 1,
    by linarith, fun x hx => ?_⟩
  have hx' : |x| ≤ |x0| + 1 := by
    have h1 : |x0 + (x - x0)| ≤ |x0| + |x - x0| := abs_add_le _ _
    have e : x0 + (x - x0) = x := by ring
    rw [e] at h1
    rw [abs_sub_comm] at hx
    linarith
  rw [Polynomial.eval_eq_sum_range]
  have h2 : |∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * x ^ k|
      ≤ ∑ k ∈ Finset.range (P.natDegree + 1), |P.coeff k * x ^ k| :=
    Finset.abs_sum_le_sum_abs _ _
  have h3 : ∑ k ∈ Finset.range (P.natDegree + 1), |P.coeff k * x ^ k|
      ≤ ∑ k ∈ Finset.range (P.natDegree + 1), |P.coeff k| * (|x0| + 1) ^ k := by
    refine Finset.sum_le_sum (fun k _ => ?_)
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx' k) (abs_nonneg _)
  linarith

/-- The points of a finite set different from `x` stay away from `x`. -/
theorem exists_gap (S : Finset ℝ) (x : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ ρ ∈ S, ρ ≠ x → η ≤ |x - ρ| := by
  classical
  refine Finset.induction_on S ⟨1, one_pos, fun ρ hρ => by simp at hρ⟩ ?_
  intro a S _ ih
  obtain ⟨η, hη, h⟩ := ih
  by_cases ha : a = x
  · refine ⟨η, hη, fun ρ hρ hne => ?_⟩
    rcases Finset.mem_insert.mp hρ with h1 | h1
    · exact absurd (h1.trans ha) hne
    · exact h ρ h1 hne
  · have hpos : 0 < |x - a| := abs_pos.mpr (sub_ne_zero.mpr (fun h => ha h.symm))
    refine ⟨min η |x - a|, lt_min hη hpos, fun ρ hρ hne => ?_⟩
    rcases Finset.mem_insert.mp hρ with h1 | h1
    · rw [h1]
      exact min_le_right _ _
    · exact (min_le_left _ _).trans (h ρ h1 hne)

theorem final_arith {κ M Z R T B Q : ℝ} (hQ : 0 < Q) (hR : 0 < R)
    (hmain : κ * (M * Z) ≤ Q * (T * B)) (hkey : Z * R = Q) : κ * M ≤ T * R * B := by
  have h1 : κ * (M * Z) * R ≤ Q * (T * B) * R := mul_le_mul_of_nonneg_right hmain hR.le
  have h2 : κ * (M * Z) * R = Q * (κ * M) := by
    rw [← hkey]
    ring
  have h3 : Q * (T * B) * R = Q * (T * R * B) := by ring
  rw [h2, h3] at h1
  exact real_le_of_mul Q _ _ hQ h1

set_option maxHeartbeats 1000000 in
/-- **Irrationality measure of a root.**  Let `χ` be a monic real polynomial of degree `d ≥ 1` whose
coefficients `χ_0, …, χ_{d-1}` are values at `1` of E-functions `c_k`, and `lam` an irrational real
root of `χ`.  Then `|lam - p/q| ≥ C q^(-d(n+1)-ε)`, where `n + 1 ≤ d + 1` is the dimension over `ℚ`
of the span of `1, χ_0, …, χ_{d-1}`. -/
theorem root_measure (hM : ∀ n, Measure n) {d : ℕ} (hd : 1 ≤ d) (χ : Polynomial ℝ)
    (hmon : χ.Monic) (hdeg : χ.natDegree = d) (c : Fin d → PowerSeries ℚ)
    (hc : ∀ k, IsEFunction (c k)) (hχ : ∀ k : Fin d, χ.coeff (k : ℕ) = val1 (c k))
    (lam : ℝ) (hroot : χ.eval lam = 0) (hirr : Irrational lam) :
    ∃ (n : ℕ) (s : Fin n → Fin d), n ≤ d ∧ IndepR (fun i => val1 (c (s i))) ∧
      (∀ k, RepR (fun i => val1 (c (s i))) (val1 (c k))) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (p : ℤ) (q : ℕ), 0 < q →
        C / (q : ℝ) ^ (((d * (n + 1) : ℕ) : ℝ) + ε) ≤ |lam - (p : ℝ) / (q : ℝ)| := by
  classical
  obtain ⟨n, s, hn, hI, hR, hlow⟩ := measure_dep hM c hc
  refine ⟨n, s, hn, hI, hR, fun ε hε => ?_⟩
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ, ε' = ε / (d : ℝ) := ⟨_, rfl⟩
  have hε'pos : 0 < ε' := by
    rw [hε']
    exact div_pos hε hdR
  have hε'd : ε' * (d : ℝ) = ε := by
    rw [hε']
    exact div_mul_cancel₀ _ hdR.ne'
  obtain ⟨κ, hκ, hκlow⟩ := hlow ε' hε'pos
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (n : ℝ) + ε' := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by
    have h := Nat.cast_nonneg (α := ℝ) n
    rw [hw]
    linarith
  rw [← hw] at hκlow
  -- the factorization of χ and the bound for the cofactor
  obtain ⟨χ1, hχ1⟩ : ∃ χ1 : Polynomial ℝ, χ = (Polynomial.X - Polynomial.C lam) * χ1 :=
    Polynomial.dvd_iff_isRoot.mpr hroot
  obtain ⟨B, hB, hBb⟩ := poly_bounded χ1 lam
  have hχ0 : χ ≠ 0 := hmon.ne_zero
  obtain ⟨η, hη, hgap⟩ := exists_gap χ.roots.toFinset lam
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = |lam| + 1 := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by
    rw [hL]
    linarith [abs_nonneg lam]
  have hL0 : 0 ≤ L := by linarith
  have hLd : 0 < L ^ d := pow_pos (by linarith) d
  obtain ⟨C3, hC3⟩ : ∃ C3 : ℝ, C3 = κ * (L ^ d) ^ (-w) / B := ⟨_, rfl⟩
  have hC3pos : 0 < C3 := by
    rw [hC3]
    exact div_pos (mul_pos hκ (Real.rpow_pos_of_pos hLd _)) hB
  refine ⟨min 1 (min η C3), lt_min one_pos (lt_min hη hC3pos), fun p q hq => ?_⟩
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le one_pos hqR
  have hq0 : (q : ℝ) ≠ 0 := hqpos.ne'
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (p : ℝ) / (q : ℝ) := ⟨_, rfl⟩
  obtain ⟨Ex, hEx⟩ : ∃ Ex : ℝ, Ex = ((d * (n + 1) : ℕ) : ℝ) + ε := ⟨_, rfl⟩
  rw [← hx, ← hEx]
  have hEx0 : 0 ≤ Ex := by
    have h := Nat.cast_nonneg (α := ℝ) (d * (n + 1))
    rw [hEx]
    linarith
  have hqE : 1 ≤ (q : ℝ) ^ Ex := Real.one_le_rpow hqR hEx0
  have hqEpos : 0 < (q : ℝ) ^ Ex := lt_of_lt_of_le one_pos hqE
  rw [div_le_iff₀ hqEpos]
  have hT : ∀ t : ℝ, t ≤ |lam - x| → t ≤ |lam - x| * (q : ℝ) ^ Ex := fun t ht =>
    ht.trans (le_mul_of_one_le_right (abs_nonneg _) hqE)
  have hne : lam ≠ x := by
    have h2 := (irrational_iff_ne_rational lam).mp hirr p (q : ℤ) (by exact_mod_cast hq.ne')
    rw [Int.cast_natCast, ← hx] at h2
    exact h2
  by_cases hfar : 1 < |lam - x|
  · exact hT _ ((min_le_left _ _).trans hfar.le)
  have hnear : |lam - x| ≤ 1 := not_lt.mp hfar
  by_cases hχx : χ.eval x = 0
  · have hmem : x ∈ χ.roots.toFinset :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hχ0).mpr hχx)
    exact hT _ (((min_le_right _ _).trans (min_le_left _ _)).trans
      (hgap x hmem (fun h => hne h.symm)))
  -- the main case
  refine ((min_le_right _ _).trans (min_le_right _ _)).trans ?_
  obtain ⟨a, ha0, hasc⟩ : ∃ a : Fin (d + 1) → ℤ, a 0 = p ^ d ∧
      ∀ k : Fin d, a k.succ = p ^ (k : ℕ) * (q : ℤ) ^ (d - (k : ℕ)) :=
    ⟨fcons (p ^ d) (fun k : Fin d => p ^ (k : ℕ) * (q : ℤ) ^ (d - (k : ℕ))), rfl, fun k => rfl⟩
  have hform : ((a 0 : ℤ) : ℝ) + ∑ k : Fin d, ((a k.succ : ℤ) : ℝ) * val1 (c k)
      = (q : ℝ) ^ d * χ.eval x := by
    rw [hx, ← form_eq_eval χ d hmon hdeg (p : ℝ) (q : ℝ) hq0, ha0, Int.cast_pow]
    refine congrArg (fun t => (p : ℝ) ^ d + t) (Finset.sum_congr rfl (fun k _ => ?_))
    rw [hasc k, hχ k, Int.cast_mul, Int.cast_pow, Int.cast_pow, Int.cast_natCast]
  have hΛne : ((a 0 : ℤ) : ℝ) + ∑ k : Fin d, ((a k.succ : ℤ) : ℝ) * val1 (c k) ≠ 0 := by
    rw [hform]
    exact mul_ne_zero (pow_ne_zero d hq0) hχx
  have h1 := hκlow a hΛne
  rw [hform, abs_mul, abs_of_pos (pow_pos hqpos d)] at h1
  -- |χ(x)| ≤ |lam - x| B
  have he : χ.eval x = (x - lam) * χ1.eval x := by
    rw [hχ1, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hχb : |χ.eval x| ≤ |lam - x| * B := by
    rw [he, abs_mul, abs_sub_comm x lam]
    exact mul_le_mul_of_nonneg_left (hBb x hnear) (abs_nonneg _)
  -- the height of a
  have hxL : |x| ≤ L := by
    have h2 : |lam + (x - lam)| ≤ |lam| + |x - lam| := abs_add_le _ _
    have e : lam + (x - lam) = x := by ring
    rw [e, abs_sub_comm x lam] at h2
    rw [hL]
    linarith
  have hpx : (p : ℝ) = x * (q : ℝ) := by
    rw [hx, div_mul_cancel₀ _ hq0]
  have hp : |(p : ℝ)| ≤ L * (q : ℝ) := by
    rw [hpx, abs_mul, abs_of_pos hqpos]
    exact mul_le_mul_of_nonneg_right hxL hqpos.le
  have hLq0 : 0 ≤ L * (q : ℝ) := mul_nonneg hL0 hqpos.le
  have hqLq : (q : ℝ) ≤ L * (q : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hL1 hqpos.le
    rw [one_mul] at h
    exact h
  have hLq1 : 1 ≤ L * (q : ℝ) := hqR.trans hqLq
  have hY1 : 1 ≤ (L * (q : ℝ)) ^ d := one_le_pow₀ hLq1
  have hab : ∀ o : Fin (d + 1), |((a o : ℤ) : ℝ)| ≤ (L * (q : ℝ)) ^ d := by
    intro o
    induction o using Fin.cases with
    | zero =>
      rw [ha0, Int.cast_pow, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hp d
    | succ k =>
      have hkd : (k : ℕ) ≤ d := k.2.le
      rw [hasc k, Int.cast_mul, Int.cast_pow, Int.cast_pow, Int.cast_natCast, abs_mul, abs_pow,
        abs_pow, abs_of_pos hqpos]
      have g1 : |(p : ℝ)| ^ (k : ℕ) ≤ (L * (q : ℝ)) ^ (k : ℕ) :=
        pow_le_pow_left₀ (abs_nonneg _) hp _
      have g2 : (q : ℝ) ^ (d - (k : ℕ)) ≤ (L * (q : ℝ)) ^ (d - (k : ℕ)) :=
        pow_le_pow_left₀ hqpos.le hqLq _
      have g3 : (L * (q : ℝ)) ^ (k : ℕ) * (L * (q : ℝ)) ^ (d - (k : ℕ)) = (L * (q : ℝ)) ^ d := by
        rw [← pow_add, Nat.add_sub_of_le hkd]
      exact (mul_le_mul g1 g2 (pow_nonneg hqpos.le _) (pow_nonneg hLq0 _)).trans (le_of_eq g3)
  have hht : height a ≤ (L * (q : ℝ)) ^ d := height_le a _ hY1 hab
  have hh1 : 0 < height a := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h7 : ((L * (q : ℝ)) ^ d) ^ (-w) ≤ height a ^ (-w) := rpow_anti hh1 hht hw0
  have hY : ((L * (q : ℝ)) ^ d) ^ (-w) = (L ^ d) ^ (-w) * ((q : ℝ) ^ d) ^ (-w) := by
    rw [mul_pow, Real.mul_rpow hLd.le (pow_nonneg hqpos.le d)]
  have hmain : κ * ((L ^ d) ^ (-w) * ((q : ℝ) ^ d) ^ (-w))
      ≤ (q : ℝ) ^ d * (|lam - x| * B) := by
    rw [← hY]
    exact (mul_le_mul_of_nonneg_left h7 hκ.le).trans
      (h1.trans (mul_le_mul_of_nonneg_left hχb (pow_nonneg hqpos.le d)))
  -- the exponents
  have hkey : ((q : ℝ) ^ d) ^ (-w) * (q : ℝ) ^ Ex = (q : ℝ) ^ d := by
    have e1 : ((q : ℝ) ^ d) ^ (-w) = (q : ℝ) ^ ((d : ℝ) * (-w)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hqpos.le]
    have e2 : (d : ℝ) * (-w) + Ex = (d : ℝ) := by
      rw [hw, hEx]
      push_cast
      linarith
    rw [e1, ← Real.rpow_add hqpos, e2, Real.rpow_natCast]
  have hfin := final_arith (pow_pos hqpos d) hqEpos hmain hkey
  rw [hC3, div_le_iff₀ hB]
  exact hfin

end EFun

end
