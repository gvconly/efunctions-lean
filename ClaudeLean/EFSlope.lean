-- A selection lemma: among objects with a "numerator" r and a "denominator" e ≥ 1 (both bounded),
-- there is one of maximal slope r/e and, among those of maximal slope, of minimal r.
import Mathlib

namespace EFun

theorem exists_max_slope_min {α : Type*} [Nonempty α] (r e : α → ℕ) (Br Be : ℕ)
    (hr : ∀ a, r a ≤ Br) (he : ∀ a, e a ≤ Be) (he1 : ∀ a, 1 ≤ e a) :
    ∃ a0 : α, (∀ a, r a * e a0 ≤ r a0 * e a) ∧
      (∀ a, r a * e a0 = r a0 * e a → r a0 ≤ r a) := by
  classical
  let s : Finset (ℕ × ℕ) :=
    ((Finset.range (Br + 1)) ×ˢ (Finset.range (Be + 1))).filter
      (fun p => ∃ a, r a = p.1 ∧ e a = p.2)
  have hmem : ∀ a, (r a, e a) ∈ s := fun a =>
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hr a)),
        Finset.mem_range.mpr (Nat.lt_succ_of_le (he a))⟩, a, rfl, rfl⟩
  have hwit : ∀ p ∈ s, ∃ a, r a = p.1 ∧ e a = p.2 := fun p hp => (Finset.mem_filter.mp hp).2
  have hne : s.Nonempty := ⟨_, hmem (Classical.arbitrary α)⟩
  obtain ⟨p, hp, hmax⟩ := s.exists_max_image (fun q => (q.1 : ℚ) / (q.2 : ℚ)) hne
  obtain ⟨ap, _, hap2⟩ := hwit p hp
  have hp2pos : 0 < p.2 := by
    rw [← hap2]
    exact he1 ap
  -- cross-multiplied form of maximality
  have hcross : ∀ a, r a * p.2 ≤ p.1 * e a := by
    intro a
    have h := hmax (r a, e a) (hmem a)
    have h1 : (0 : ℚ) < (e a : ℚ) := by exact_mod_cast he1 a
    have h2 : (0 : ℚ) < (p.2 : ℚ) := by exact_mod_cast hp2pos
    have h1' : (e a : ℚ) ≠ 0 := ne_of_gt h1
    have h2' : (p.2 : ℚ) ≠ 0 := ne_of_gt h2
    have h4 : (r a : ℚ) / (e a : ℚ) ≤ (p.1 : ℚ) / (p.2 : ℚ) := h
    have h3 : (r a : ℚ) * (p.2 : ℚ) ≤ (p.1 : ℚ) * (e a : ℚ) := by
      calc (r a : ℚ) * (p.2 : ℚ) = (r a : ℚ) / (e a : ℚ) * ((e a : ℚ) * (p.2 : ℚ)) := by
            rw [← mul_assoc, div_mul_cancel₀ _ h1']
        _ ≤ (p.1 : ℚ) / (p.2 : ℚ) * ((e a : ℚ) * (p.2 : ℚ)) :=
            mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = (p.1 : ℚ) * (e a : ℚ) := by
            rw [mul_comm (e a : ℚ) (p.2 : ℚ), ← mul_assoc, div_mul_cancel₀ _ h2']
    exact_mod_cast h3
  -- among the pairs of maximal slope, minimal first coordinate
  let s2 : Finset (ℕ × ℕ) := s.filter (fun q => q.1 * p.2 = p.1 * q.2)
  have hp_s2 : p ∈ s2 := Finset.mem_filter.mpr ⟨hp, rfl⟩
  obtain ⟨p0, hp0, hmin⟩ := s2.exists_min_image (fun q => q.1) ⟨p, hp_s2⟩
  have hp0s : p0 ∈ s := (Finset.mem_filter.mp hp0).1
  have hp0eq : p0.1 * p.2 = p.1 * p0.2 := (Finset.mem_filter.mp hp0).2
  obtain ⟨a0, ha01, ha02⟩ := hwit p0 hp0s
  have hp02pos : 0 < p0.2 := by
    rw [← ha02]
    exact he1 a0
  refine ⟨a0, ?_, ?_⟩
  · intro a
    rw [ha01, ha02]
    have h := hcross a
    -- r a * p0.2 * p.2 ≤ p0.1 * e a * p.2
    have h2 : r a * p0.2 * p.2 ≤ p0.1 * e a * p.2 := by
      calc r a * p0.2 * p.2 = (r a * p.2) * p0.2 := by ring
        _ ≤ (p.1 * e a) * p0.2 := Nat.mul_le_mul_right _ h
        _ = (p.1 * p0.2) * e a := by ring
        _ = (p0.1 * p.2) * e a := by rw [hp0eq]
        _ = p0.1 * e a * p.2 := by ring
    exact Nat.le_of_mul_le_mul_right h2 hp2pos
  · intro a ha
    rw [ha01, ha02] at ha
    rw [ha01]
    -- (r a, e a) has the maximal slope
    have h3 : r a * p.2 = p.1 * e a := by
      have h4 : (r a * p.2) * p0.2 = (p.1 * e a) * p0.2 := by
        calc (r a * p.2) * p0.2 = (r a * p0.2) * p.2 := by ring
          _ = (p0.1 * e a) * p.2 := by rw [ha]
          _ = (p0.1 * p.2) * e a := by ring
          _ = (p.1 * p0.2) * e a := by rw [hp0eq]
          _ = (p.1 * e a) * p0.2 := by ring
      exact Nat.eq_of_mul_eq_mul_right hp02pos h4
    have hmem2 : (r a, e a) ∈ s2 := Finset.mem_filter.mpr ⟨hmem a, h3⟩
    exact hmin (r a, e a) hmem2

end EFun
