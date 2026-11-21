-- The integer n of `measure_dep` / `root_measure` as a dimension.
--   IndepR v : 1, v_1, …, v_n are linearly independent over ℚ (integer coefficients);
--   linIndep_of_indepR  : then the complex numbers 1, v_1, …, v_n are ℚ-linearly independent
--                         (in the sense of Mathlib);
--   finrank_span_of_rep : if every w_k is, up to a nonzero integer factor, an integer combination of
--                         1, v_1, …, v_n, and 1, v_1, …, v_n lie in the ℚ-span of the w_k, then this
--                         span has dimension n + 1.
import Mathlib
import ClaudeLean.EFDed

set_option linter.deprecated false

noncomputable section

namespace EFun

/-- The complex numbers `1, v_1, …, v_n`. -/
def consC {n : ℕ} (v : Fin n → ℝ) : Fin (n + 1) → ℂ :=
  fcons (1 : ℂ) (fun i => ((v i : ℝ) : ℂ))

theorem consC_zero {n : ℕ} (v : Fin n → ℝ) : consC v 0 = 1 := rfl

theorem consC_succ {n : ℕ} (v : Fin n → ℝ) (i : Fin n) : consC v i.succ = ((v i : ℝ) : ℂ) := rfl

/-- Multiplication by a rational number, as a scalar and as a complex number. -/
theorem rat_smul_eq (c : ℚ) (x : ℂ) : c • x = ((c : ℚ) : ℂ) * x := by
  rw [Algebra.smul_def, eq_ratCast (algebraMap ℚ ℂ) c]

/-- From `IndepR`: the complex numbers `1, v_1, …, v_n` are linearly independent over `ℚ`. -/
theorem linIndep_of_indepR {n : ℕ} (v : Fin n → ℝ) (hI : IndepR v) :
    LinearIndependent ℚ (consC v) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  obtain ⟨D, hD, hz'⟩ := exists_common_den_rat g
  choose z hz using hz'
  have hzC : ∀ l, (z l : ℂ) = (D : ℂ) * ((g l : ℚ) : ℂ) := by
    intro l
    have h := congrArg (fun q : ℚ => (q : ℂ)) (hz l)
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h.symm
  have hg' : ∑ l, ((g l : ℚ) : ℂ) * consC v l = 0 :=
    (Finset.sum_congr rfl (fun l _ => (rat_smul_eq (g l) (consC v l)).symm)).trans hg
  have hsumC : ∑ l, (z l : ℂ) * consC v l = 0 := by
    have e : ∑ l, (z l : ℂ) * consC v l = (D : ℂ) * ∑ l, ((g l : ℚ) : ℂ) * consC v l := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [hzC l, mul_assoc]
    rw [e, hg', mul_zero]
  rw [Fin.sum_univ_succ] at hsumC
  have hc : ((((z 0 : ℤ) : ℝ) + ∑ i : Fin n, ((z i.succ : ℤ) : ℝ) * v i : ℝ) : ℂ)
      = (z 0 : ℂ) * consC v 0 + ∑ i : Fin n, (z i.succ : ℂ) * consC v i.succ := by
    show _ = (z 0 : ℂ) * 1 + ∑ i : Fin n, (z i.succ : ℂ) * ((v i : ℝ) : ℂ)
    rw [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_intCast, mul_one]
    exact congrArg (fun t => (z 0 : ℂ) + t) (Finset.sum_congr rfl (fun i _ => by
      rw [Complex.ofReal_mul, Complex.ofReal_intCast]))
  have hreal : ((z 0 : ℤ) : ℝ) + ∑ i : Fin n, ((z i.succ : ℤ) : ℝ) * v i = 0 := by
    apply Complex.ofReal_injective
    rw [hc, hsumC, Complex.ofReal_zero]
  have h0 := hI z hreal
  intro l
  have h1 := hz l
  rw [h0] at h1
  have h2 : (D : ℚ) * g l = 0 := by
    rw [h1]
    simp
  exact (mul_eq_zero.mp h2).resolve_left (by exact_mod_cast hD.ne')

/-- **The dimension.** -/
theorem finrank_span_of_rep {n m : ℕ} (v : Fin n → ℝ) (hI : IndepR v) (w : Fin m → ℂ)
    (h1 : ∀ k, ∃ (e : ℤ) (r : Fin (n + 1) → ℤ), e ≠ 0 ∧
      (e : ℂ) * w k = ∑ l, (r l : ℂ) * consC v l)
    (h2 : ∀ l, consC v l ∈ Submodule.span ℚ (Set.range w)) :
    Module.finrank ℚ (Submodule.span ℚ (Set.range w)) = n + 1 := by
  have hli := linIndep_of_indepR v hI
  have hspan : Submodule.span ℚ (Set.range w) = Submodule.span ℚ (Set.range (consC v)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro x ⟨k, rfl⟩
      obtain ⟨e, r, he, hr⟩ := h1 k
      have heC : (e : ℂ) ≠ 0 := Int.cast_ne_zero.mpr he
      have e1 : ∀ l, (((r l : ℤ) : ℚ) / ((e : ℤ) : ℚ)) • consC v l
          = (r l : ℂ) * consC v l / (e : ℂ) := by
        intro l
        rw [rat_smul_eq, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, div_mul_eq_mul_div]
      have hw : w k = ∑ l, (((r l : ℤ) : ℚ) / ((e : ℤ) : ℚ)) • consC v l := by
        calc w k = (e : ℂ) * w k / (e : ℂ) := (eq_div_iff heC).mpr (mul_comm _ _)
          _ = (∑ l, (r l : ℂ) * consC v l) / (e : ℂ) := by rw [hr]
          _ = ∑ l, (r l : ℂ) * consC v l / (e : ℂ) := by rw [Finset.sum_div]
          _ = ∑ l, (((r l : ℤ) : ℚ) / ((e : ℤ) : ℚ)) • consC v l :=
              Finset.sum_congr rfl (fun l _ => (e1 l).symm)
      rw [hw]
      exact Submodule.sum_mem _ (fun l _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self l)))
    · rw [Submodule.span_le]
      rintro x ⟨l, rfl⟩
      exact h2 l
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]

end EFun

end
