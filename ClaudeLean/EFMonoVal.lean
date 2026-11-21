-- Polynomials in values of E-functions, part 1: monomials.
-- The E-functions form a ring (file EFERing) and Theorem 2 (`measure_dep`, file EFDed) needs no
-- hypothesis of independence; so Theorem 2 applies to any finite family of monomials in E-functions.
--   mono_measure       : for E-functions g_1..g_m and exponent vectors e_1..e_M, with
--                        μ_k = ∏_i g_i(1)^(e_k i):  |a_0 + ∑ a_k μ_k| ≥ κ H^(-n-ε)  whenever the form
--                        does not vanish; here 1, μ_{s_1}, .., μ_{s_n} are linearly independent over ℚ
--                        and every μ_k is a rational combination of them;
--   finrank_span_real  : the integer n as a dimension: if 1, v_1, .., v_n are independent (IndepR),
--                        every element of a set W of real numbers is a rational combination of them
--                        (RepR) and they lie in the ℚ-span of W, then this span has dimension n + 1;
--   bound_transfer     : from the height of the vector of coefficients to any bound H ≥ 1 for the
--                        coefficients.
import Mathlib
import ClaudeLean.EFERing
import ClaudeLean.EFDed

set_option linter.deprecated false

noncomputable section

namespace EFun

/-! ### Monomials in E-functions -/

/-- The E-functions `g_i` as elements of the ring of E-functions. -/
def toE {m : ℕ} (g : Fin m → PowerSeries ℚ) (hg : ∀ i, IsEFunction (g i)) : Fin m → efSubring :=
  fun i => ⟨g i, mem_efSubring.mpr (hg i)⟩

/-- The monomial `∏ G_i^(e i)` in the ring of E-functions. -/
def monoS {m : ℕ} (G : Fin m → efSubring) (e : Fin m → ℕ) : efSubring :=
  ∏ i, G i ^ e i

theorem ev1_monoS {m : ℕ} (G : Fin m → efSubring) (e : Fin m → ℕ) :
    ev1 (monoS G e) = ∏ i, ev1 (G i) ^ e i := by
  unfold monoS
  rw [map_prod]
  exact Finset.prod_congr rfl (fun i _ => map_pow ev1 (G i) (e i))

/-- The power series `∏ g_i^(e i)`. -/
def monoF {m : ℕ} (g : Fin m → PowerSeries ℚ) (hg : ∀ i, IsEFunction (g i)) (e : Fin m → ℕ) :
    PowerSeries ℚ :=
  (monoS (toE g hg) e).1

theorem isEFunction_monoF {m : ℕ} (g : Fin m → PowerSeries ℚ) (hg : ∀ i, IsEFunction (g i))
    (e : Fin m → ℕ) : IsEFunction (monoF g hg e) :=
  mem_efSubring.mp (monoS (toE g hg) e).2

/-- The real number `∏ g_i(1)^(e i)`. -/
def monoV {m : ℕ} (g : Fin m → PowerSeries ℚ) (e : Fin m → ℕ) : ℝ :=
  ∏ i, val1 (g i) ^ e i

theorem val1_monoF {m : ℕ} (g : Fin m → PowerSeries ℚ) (hg : ∀ i, IsEFunction (g i))
    (e : Fin m → ℕ) : val1 (monoF g hg e) = monoV g e :=
  ev1_monoS (toE g hg) e

/-! ### Theorem 2 for a family of numbers given as values of E-functions -/

/-- `measure_dep`, stated for real numbers `w_k` which are the values at `1` of E-functions. -/
theorem measure_dep_val (hM : ∀ n, Measure n) {m : ℕ} (c : Fin m → PowerSeries ℚ)
    (hc : ∀ k, IsEFunction (c k)) (w : Fin m → ℝ) (hw : ∀ k, val1 (c k) = w k) :
    ∃ (n : ℕ) (s : Fin n → Fin m), n ≤ m ∧ IndepR (fun i => w (s i)) ∧
      (∀ k, RepR (fun i => w (s i)) (w k)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ κ : ℝ, 0 < κ ∧ ∀ a : Fin (m + 1) → ℤ,
        (a 0 : ℝ) + ∑ k : Fin m, (a k.succ : ℝ) * w k ≠ 0 →
        κ * height a ^ (-((n : ℝ) + ε))
          ≤ |(a 0 : ℝ) + ∑ k : Fin m, (a k.succ : ℝ) * w k| := by
  have h : (fun k => val1 (c k)) = w := funext hw
  subst h
  exact measure_dep hM c hc

/-- **Linear forms in monomials.**  Let `g_1, …, g_m ∈ ℚ[[z]]` be E-functions and `e_1, …, e_M`
exponent vectors; put `μ_k = ∏_i g_i(1)^(e_k i)`.  There are indices `s_1, …, s_n`, `n ≤ M`, such that
`1, μ_{s_1}, …, μ_{s_n}` are linearly independent over `ℚ`, every `μ_k` is a rational combination of
them, and for every `ε > 0` there is `κ > 0` with `|a_0 + ∑ a_k μ_k| ≥ κ H^(-n-ε)` for all integer
vectors `a` for which the form does not vanish. -/
theorem mono_measure (hM : ∀ n, Measure n) {m M : ℕ} (g : Fin m → PowerSeries ℚ)
    (hg : ∀ i, IsEFunction (g i)) (e : Fin M → Fin m → ℕ) :
    ∃ (n : ℕ) (s : Fin n → Fin M), n ≤ M ∧ IndepR (fun i => monoV g (e (s i))) ∧
      (∀ k, RepR (fun i => monoV g (e (s i))) (monoV g (e k))) ∧
      ∀ ε : ℝ, 0 < ε → ∃ κ : ℝ, 0 < κ ∧ ∀ a : Fin (M + 1) → ℤ,
        (a 0 : ℝ) + ∑ k : Fin M, (a k.succ : ℝ) * monoV g (e k) ≠ 0 →
        κ * height a ^ (-((n : ℝ) + ε))
          ≤ |(a 0 : ℝ) + ∑ k : Fin M, (a k.succ : ℝ) * monoV g (e k)| :=
  measure_dep_val hM (fun k => monoF g hg (e k)) (fun k => isEFunction_monoF g hg (e k))
    (fun k => monoV g (e k)) (fun k => val1_monoF g hg (e k))

/-! ### The integer `n` as a dimension (real numbers) -/

theorem repR_of_eq {n : ℕ} {v : Fin n → ℝ} {x y : ℝ} (h : x = y) (hx : RepR v x) : RepR v y := by
  subst h
  exact hx

/-- The real numbers `1, v_1, …, v_n`. -/
def consR {n : ℕ} (v : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  fcons (1 : ℝ) v

theorem consR_zero {n : ℕ} (v : Fin n → ℝ) : consR v 0 = 1 := rfl

theorem consR_succ {n : ℕ} (v : Fin n → ℝ) (i : Fin n) : consR v i.succ = v i := rfl

/-- Multiplication by a rational number, as a scalar and as a real number. -/
theorem rat_smul_eqR (c : ℚ) (x : ℝ) : c • x = ((c : ℚ) : ℝ) * x := by
  rw [Algebra.smul_def, eq_ratCast (algebraMap ℚ ℝ) c]

/-- From `IndepR`: the real numbers `1, v_1, …, v_n` are linearly independent over `ℚ`. -/
theorem linIndepR_of_indepR {n : ℕ} (v : Fin n → ℝ) (hI : IndepR v) :
    LinearIndependent ℚ (consR v) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  obtain ⟨D, hD, hz'⟩ := exists_common_den_rat g
  choose z hz using hz'
  have hzR : ∀ l, (z l : ℝ) = (D : ℝ) * ((g l : ℚ) : ℝ) := by
    intro l
    have h := congrArg (fun q : ℚ => (q : ℝ)) (hz l)
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h.symm
  have hg' : ∑ l, ((g l : ℚ) : ℝ) * consR v l = 0 :=
    (Finset.sum_congr rfl (fun l _ => (rat_smul_eqR (g l) (consR v l)).symm)).trans hg
  have hsumR : ∑ l, (z l : ℝ) * consR v l = 0 := by
    have e : ∑ l, (z l : ℝ) * consR v l = (D : ℝ) * ∑ l, ((g l : ℚ) : ℝ) * consR v l := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [hzR l, mul_assoc]
    rw [e, hg', mul_zero]
  rw [Fin.sum_univ_succ] at hsumR
  have hreal : ((z 0 : ℤ) : ℝ) + ∑ i : Fin n, ((z i.succ : ℤ) : ℝ) * v i = 0 := by
    have h : ((z 0 : ℤ) : ℝ) * 1 + ∑ i : Fin n, ((z i.succ : ℤ) : ℝ) * v i = 0 := hsumR
    rw [mul_one] at h
    exact h
  have h0 := hI z hreal
  intro l
  have h1 := hz l
  rw [h0] at h1
  have h2 : (D : ℚ) * g l = 0 := by
    rw [h1]
    simp
  exact (mul_eq_zero.mp h2).resolve_left (by exact_mod_cast hD.ne')

/-- **The dimension.**  If `1, v_1, …, v_n` are linearly independent over `ℚ`, every element of `W`
is a rational combination of them, and they lie in the `ℚ`-span of `W`, then this span has dimension
`n + 1`. -/
theorem finrank_span_real {n : ℕ} (v : Fin n → ℝ) (hI : IndepR v) (W : Set ℝ)
    (h1 : ∀ x ∈ W, RepR v x) (h2 : ∀ l, consR v l ∈ Submodule.span ℚ W) :
    Module.finrank ℚ (Submodule.span ℚ W) = n + 1 := by
  have hli := linIndepR_of_indepR v hI
  have hspan : Submodule.span ℚ W = Submodule.span ℚ (Set.range (consR v)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro x hx
      obtain ⟨e, r, he, hr⟩ := h1 x hx
      have heR : (e : ℝ) ≠ 0 := Int.cast_ne_zero.mpr he
      have hr' : (e : ℝ) * x = ∑ l, (r l : ℝ) * consR v l := by
        rw [Fin.sum_univ_succ]
        show (e : ℝ) * x = (r 0 : ℝ) * 1 + ∑ i : Fin n, (r i.succ : ℝ) * v i
        rw [mul_one]
        exact hr
      have e1 : ∀ l, (((r l : ℤ) : ℚ) / ((e : ℤ) : ℚ)) • consR v l
          = (r l : ℝ) * consR v l / (e : ℝ) := by
        intro l
        rw [rat_smul_eqR, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, div_mul_eq_mul_div]
      have hw : x = ∑ l, (((r l : ℤ) : ℚ) / ((e : ℤ) : ℚ)) • consR v l := by
        calc x = (e : ℝ) * x / (e : ℝ) := (eq_div_iff heR).mpr (mul_comm _ _)
          _ = (∑ l, (r l : ℝ) * consR v l) / (e : ℝ) := by rw [hr']
          _ = ∑ l, (r l : ℝ) * consR v l / (e : ℝ) := by rw [Finset.sum_div]
          _ = ∑ l, (((r l : ℤ) : ℚ) / ((e : ℤ) : ℚ)) • consR v l :=
              Finset.sum_congr rfl (fun l _ => (e1 l).symm)
      have hmem : (∑ l, (((r l : ℤ) : ℚ) / ((e : ℤ) : ℚ)) • consR v l)
          ∈ Submodule.span ℚ (Set.range (consR v)) :=
        Submodule.sum_mem _ (fun l _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self l)))
      show x ∈ Submodule.span ℚ (Set.range (consR v))
      rw [hw]
      exact hmem
    · rw [Submodule.span_le]
      rintro x ⟨l, rfl⟩
      exact h2 l
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]

/-! ### From the height of the coefficient vector to a bound for the coefficients -/

/-- If `x = y`, the lower bound `κ·height(a)^(-w) ≤ |x|` holds whenever `x ≠ 0`, and all `|a_l| ≤ H`,
`H ≥ 1`, then `κ·H^(-w) ≤ |y|` whenever `y ≠ 0`. -/
theorem bound_transfer {N : ℕ} (a : Fin N → ℤ) (H κ w : ℝ) {x y : ℝ} (hκ : 0 < κ) (hw : 0 ≤ w)
    (hH : 1 ≤ H) (ha : ∀ l, |((a l : ℤ) : ℝ)| ≤ H) (hxy : x = y)
    (hx : x ≠ 0 → κ * height a ^ (-w) ≤ |x|) (hy : y ≠ 0) : κ * H ^ (-w) ≤ |y| := by
  subst hxy
  have hh : height a ≤ H := height_le a H hH ha
  have hh0 : 0 < height a := lt_of_lt_of_le one_pos (le_max_left _ _)
  exact (mul_le_mul_of_nonneg_left (rpow_anti hh0 hh hw) hκ.le).trans (hx hy)

end EFun

end
