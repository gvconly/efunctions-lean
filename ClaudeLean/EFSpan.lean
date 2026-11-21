-- The space of pairings spanned by a family of basic pairings; the pairings vanishing at z = 1
-- on a set; evaluation at z = 1 on a family of generators.
import Mathlib
import ClaudeLean.EFKer

noncomputable section

namespace EFun

theorem isPairing_zero {M : Type*} [AddCommGroup M] [Module (Polynomial ℚ) M] (δ : M → M)
    (i0 : ℕ) : IsPairing δ i0 (fun _ _ => (0 : ℂ)) where
  add := fun _ _ _ => (add_zero (0 : ℂ)).symm
  smul := fun _ _ _ => (mul_zero _).symm
  deriv := fun _ z _ => by
    have h : HasDerivAt (fun _ : ℂ => (0 : ℂ)) 0 z := hasDerivAt_const z 0
    exact h.congr_deriv (mul_zero _).symm

theorem IsPairing.add_pair {M : Type*} [AddCommGroup M] [Module (Polynomial ℚ) M] {δ : M → M}
    {i0 : ℕ} {R1 R2 : M → ℂ → ℂ} (h1 : IsPairing δ i0 R1) (h2 : IsPairing δ i0 R2) :
    IsPairing δ i0 (fun a z => R1 a z + R2 a z) where
  add := fun a b z => by
    show R1 (a + b) z + R2 (a + b) z = (R1 a z + R2 a z) + (R1 b z + R2 b z)
    rw [h1.add, h2.add]
    ring
  smul := fun p a z => by
    show R1 (p • a) z + R2 (p • a) z
      = Polynomial.eval₂ (algebraMap ℚ ℂ) z p * (R1 a z + R2 a z)
    rw [h1.smul, h2.smul]
    ring
  deriv := fun a z hz => by
    have h := (h1.deriv a z hz).add (h2.deriv a z hz)
    exact h.congr_deriv (mul_add _ _ _).symm

theorem IsPairing.const_mul_pair {M : Type*} [AddCommGroup M] [Module (Polynomial ℚ) M]
    {δ : M → M} {i0 : ℕ} {R : M → ℂ → ℂ} (h : IsPairing δ i0 R) (c : ℂ) :
    IsPairing δ i0 (fun a z => c * R a z) where
  add := fun a b z => by
    show c * R (a + b) z = c * R a z + c * R b z
    rw [h.add, mul_add]
  smul := fun p a z => by
    show c * R (p • a) z = Polynomial.eval₂ (algebraMap ℚ ℂ) z p * (c * R a z)
    rw [h.smul]
    ring
  deriv := fun a z hz => by
    have hd := (h.deriv a z hz).const_mul c
    exact hd.congr_deriv (by ring)

/-- The pairings for `δ`, `i0`, as a complex vector space of functions. -/
def pairingSub {M : Type*} [AddCommGroup M] [Module (Polynomial ℚ) M] (δ : M → M) (i0 : ℕ) :
    Submodule ℂ (M → ℂ → ℂ) where
  carrier := {R | IsPairing δ i0 R}
  add_mem' := by
    intro R1 R2 h1 h2
    have h1' : IsPairing δ i0 R1 := h1
    have h2' : IsPairing δ i0 R2 := h2
    exact h1'.add_pair h2'
  zero_mem' := isPairing_zero δ i0
  smul_mem' := by
    intro c R h
    have h' : IsPairing δ i0 R := h
    exact h'.const_mul_pair c

/-- The span of a family of basic pairings. -/
def pairSpan {M : Type*} {ι : Type*} (basic : ι → M → ℂ → ℂ) : Submodule ℂ (M → ℂ → ℂ) :=
  Submodule.span ℂ (Set.range basic)

theorem isPairing_of_mem_span {M : Type*} [AddCommGroup M] [Module (Polynomial ℚ) M]
    {δ : M → M} {i0 : ℕ} {ι : Type*} {basic : ι → M → ℂ → ℂ}
    (hb : ∀ i, IsPairing δ i0 (basic i)) {R : M → ℂ → ℂ} (hR : R ∈ pairSpan basic) :
    IsPairing δ i0 R := by
  have hle : pairSpan basic ≤ pairingSub δ i0 := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact hb i
  exact hle hR

/-- The functions `R` with `R a 1 = 0` for all `a` in a set. -/
def vanishAt1 {M : Type*} (N : Set M) : Submodule ℂ (M → ℂ → ℂ) where
  carrier := {R | ∀ a ∈ N, R a 1 = 0}
  add_mem' := by
    intro R1 R2 h1 h2 a ha
    have h1' : ∀ a ∈ N, R1 a 1 = 0 := h1
    have h2' : ∀ a ∈ N, R2 a 1 = 0 := h2
    show R1 a 1 + R2 a 1 = 0
    rw [h1' a ha, h2' a ha, add_zero]
  zero_mem' := by
    intro a _
    rfl
  smul_mem' := by
    intro c R h a ha
    have h' : ∀ a ∈ N, R a 1 = 0 := h
    show c * R a 1 = 0
    rw [h' a ha, mul_zero]

theorem mem_vanishAt1 {M : Type*} (N : Set M) (R : M → ℂ → ℂ) :
    R ∈ vanishAt1 N ↔ ∀ a ∈ N, R a 1 = 0 :=
  Iff.rfl

/-- For a pairing and a finitely generated stable submodule: vanishing at `1` on `N` is the same
as vanishing on the disc on `N`. -/
theorem mem_vanishAt1_iff {M : Type*} [AddCommGroup M] [Module (Polynomial ℚ) M] {δ : M → M}
    {i0 : ℕ} {R : M → ℂ → ℂ} (hR : IsPairing δ i0 R) (N : Submodule (Polynomial ℚ) M)
    (hfg : N.FG) (hN : ∀ a ∈ N, δ a ∈ N) :
    R ∈ vanishAt1 (N : Set M) ↔ ∀ a ∈ N, ∀ z ∈ Disc, R a z = 0 := by
  constructor
  · intro h
    exact hR.eq_zero_of_fibre N hfg hN h
  · intro h a ha
    exact h a ha 1 one_mem_Disc

/-- Evaluation at `z = 1` on a finite family. -/
def evalGen {M : Type*} {s : ℕ} (Q : Fin s → M) : (M → ℂ → ℂ) →ₗ[ℂ] (Fin s → ℂ) where
  toFun := fun R a => R (Q a) 1
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

theorem evalGen_apply {M : Type*} {s : ℕ} (Q : Fin s → M) (R : M → ℂ → ℂ) (a : Fin s) :
    evalGen Q R a = R (Q a) 1 :=
  rfl

/-- A pairing which vanishes at `1` on generators vanishes at `1` on the module they generate. -/
theorem mem_vanishAt1_of_evalGen {M : Type*} [AddCommGroup M] [Module (Polynomial ℚ) M]
    {δ : M → M} {i0 : ℕ} {R : M → ℂ → ℂ} (hR : IsPairing δ i0 R) {s : ℕ} (Q : Fin s → M)
    (h0 : evalGen Q R = 0) :
    R ∈ vanishAt1 ((Submodule.span (Polynomial ℚ) (Set.range Q) : Submodule (Polynomial ℚ) M) : Set M) := by
  intro a ha
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (Polynomial ℚ)).mp ha
  rw [hR.sum_smul]
  refine Finset.sum_eq_zero (fun t _ => ?_)
  have h1 : R (Q t) 1 = 0 := congrFun h0 t
  rw [h1, mul_zero]

end EFun

end
