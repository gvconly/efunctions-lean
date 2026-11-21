-- Matrices of functions.
--   * the function of a series with coefficient growth is entire;
--   * three subrings of functions ℂ → ℂ: entire; differentiable on the disc; continuous at 1;
--   * the determinant and the adjugate of a matrix with entries in a subring have entries in it;
--   * the determinant and the adjugate of a matrix of functions, evaluated at a point.
import Mathlib
import ClaudeLean.EFSiegelB

set_option linter.deprecated false

noncomputable section

namespace EFun

theorem differentiable_efun_of_grow {g : PowerSeries ℚ} (h : EGrow g) :
    Differentiable ℂ (efun g) := by
  obtain ⟨C, hC⟩ := h
  intro y
  have hy : y ∈ Metric.ball (0 : ℂ) (‖y‖ + 1) := by
    rw [mem_ball_zero_iff]
    linarith
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (‖y‖ + 1) := Metric.mem_ball_self (by positivity)
  have hs0 : Summable fun N : ℕ => cc g N * (0 : ℂ) ^ N :=
    (absConv_of_grow (g := g) ⟨C, hC⟩ 0).of_norm
  have key := hasDerivAt_tsum_of_isPreconnected (g := fun (N : ℕ) (w : ℂ) => cc g N * w ^ N)
    (g' := fun (N : ℕ) (w : ℂ) => dterm g w N) (u := ubound C y)
    (summable_ubound C y) Metric.isOpen_ball Metric.isPreconnected_ball
    (fun N w _ => (hasDerivAt_pow N w).const_mul (cc g N))
    (fun N w hw => norm_dterm_le g C hC y N w hw) h0 hs0 hy
  have key' : HasDerivAt (efun g) (∑' N : ℕ, dterm g y N) y := key
  exact key'.differentiableAt

/-! ### Subrings of functions -/

/-- The entire functions. -/
def entireSub : Subring (ℂ → ℂ) where
  carrier := {f | Differentiable ℂ f}
  mul_mem' := by
    intro f g hf hg
    have hf' : Differentiable ℂ f := hf
    have hg' : Differentiable ℂ g := hg
    show Differentiable ℂ (fun z => f z * g z)
    exact hf'.mul hg'
  one_mem' := by
    show Differentiable ℂ (fun _ : ℂ => (1 : ℂ))
    exact differentiable_const 1
  add_mem' := by
    intro f g hf hg
    have hf' : Differentiable ℂ f := hf
    have hg' : Differentiable ℂ g := hg
    show Differentiable ℂ (fun z => f z + g z)
    exact hf'.add hg'
  zero_mem' := by
    show Differentiable ℂ (fun _ : ℂ => (0 : ℂ))
    exact differentiable_const 0
  neg_mem' := by
    intro f hf
    have hf' : Differentiable ℂ f := hf
    show Differentiable ℂ (fun z => -f z)
    exact hf'.neg

theorem mem_entireSub (f : ℂ → ℂ) : f ∈ entireSub ↔ Differentiable ℂ f := Iff.rfl

/-- The functions differentiable on the disc. -/
def discSub : Subring (ℂ → ℂ) where
  carrier := {f | DifferentiableOn ℂ f Disc}
  mul_mem' := by
    intro f g hf hg
    have hf' : DifferentiableOn ℂ f Disc := hf
    have hg' : DifferentiableOn ℂ g Disc := hg
    show DifferentiableOn ℂ (fun z => f z * g z) Disc
    exact hf'.mul hg'
  one_mem' := by
    show DifferentiableOn ℂ (fun _ : ℂ => (1 : ℂ)) Disc
    exact differentiableOn_const 1
  add_mem' := by
    intro f g hf hg
    have hf' : DifferentiableOn ℂ f Disc := hf
    have hg' : DifferentiableOn ℂ g Disc := hg
    show DifferentiableOn ℂ (fun z => f z + g z) Disc
    exact hf'.add hg'
  zero_mem' := by
    show DifferentiableOn ℂ (fun _ : ℂ => (0 : ℂ)) Disc
    exact differentiableOn_const 0
  neg_mem' := by
    intro f hf
    have hf' : DifferentiableOn ℂ f Disc := hf
    show DifferentiableOn ℂ (fun z => -f z) Disc
    exact hf'.neg

theorem mem_discSub (f : ℂ → ℂ) : f ∈ discSub ↔ DifferentiableOn ℂ f Disc := Iff.rfl

theorem entire_le_disc {f : ℂ → ℂ} (hf : f ∈ entireSub) : f ∈ discSub := by
  have hf' : Differentiable ℂ f := hf
  exact (mem_discSub f).mpr hf'.differentiableOn

/-- The functions continuous at `1`. -/
def cont1Sub : Subring (ℂ → ℂ) where
  carrier := {f | ContinuousAt f 1}
  mul_mem' := by
    intro f g hf hg
    have hf' : ContinuousAt f 1 := hf
    have hg' : ContinuousAt g 1 := hg
    show ContinuousAt (fun z => f z * g z) 1
    exact hf'.mul hg'
  one_mem' := by
    show ContinuousAt (fun _ : ℂ => (1 : ℂ)) 1
    exact continuousAt_const
  add_mem' := by
    intro f g hf hg
    have hf' : ContinuousAt f 1 := hf
    have hg' : ContinuousAt g 1 := hg
    show ContinuousAt (fun z => f z + g z) 1
    exact hf'.add hg'
  zero_mem' := by
    show ContinuousAt (fun _ : ℂ => (0 : ℂ)) 1
    exact continuousAt_const
  neg_mem' := by
    intro f hf
    have hf' : ContinuousAt f 1 := hf
    show ContinuousAt (fun z => -f z) 1
    exact hf'.neg

theorem mem_cont1Sub (f : ℂ → ℂ) : f ∈ cont1Sub ↔ ContinuousAt f 1 := Iff.rfl

/-! ### Determinants and adjugates over a subring -/

theorem det_mem_subring {R : Type*} [CommRing R] (S : Subring R) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (h : ∀ i j, M i j ∈ S) : M.det ∈ S := by
  have hM : S.subtype.mapMatrix (Matrix.of fun i j => (⟨M i j, h i j⟩ : S)) = M := by
    ext i j
    rfl
  have e : M.det = S.subtype (Matrix.det (Matrix.of fun i j => (⟨M i j, h i j⟩ : S))) := by
    rw [RingHom.map_det, hM]
  rw [e]
  exact (Matrix.det (Matrix.of fun i j => (⟨M i j, h i j⟩ : S))).2

theorem adjugate_mem_subring {R : Type*} [CommRing R] (S : Subring R) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (h : ∀ i j, M i j ∈ S) (i j : Fin n) :
    M.adjugate i j ∈ S := by
  have hM : S.subtype.mapMatrix (Matrix.of fun i j => (⟨M i j, h i j⟩ : S)) = M := by
    ext i j
    rfl
  have e : M.adjugate
      = S.subtype.mapMatrix (Matrix.adjugate (Matrix.of fun i j => (⟨M i j, h i j⟩ : S))) := by
    rw [RingHom.map_adjugate, hM]
  have e2 : M.adjugate i j
      = S.subtype (Matrix.adjugate (Matrix.of fun i j => (⟨M i j, h i j⟩ : S)) i j) :=
    congrFun (congrFun e i) j
  rw [e2]
  exact (Matrix.adjugate (Matrix.of fun i j => (⟨M i j, h i j⟩ : S)) i j).2

/-! ### Evaluation at a point -/

theorem det_fun_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) (ℂ → ℂ)) (z : ℂ) :
    M.det z = (Matrix.of fun i j => M i j z).det := by
  have h := RingHom.map_det (Pi.evalRingHom (fun _ : ℂ => ℂ) z) M
  have e : (Pi.evalRingHom (fun _ : ℂ => ℂ) z).mapMatrix M = Matrix.of fun i j => M i j z := by
    ext i j
    rfl
  rw [e] at h
  exact h

theorem adjugate_fun_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) (ℂ → ℂ)) (z : ℂ) (i j : Fin n) :
    M.adjugate i j z = (Matrix.of fun i j => M i j z).adjugate i j := by
  have h := RingHom.map_adjugate (Pi.evalRingHom (fun _ : ℂ => ℂ) z) M
  have e : (Pi.evalRingHom (fun _ : ℂ => ℂ) z).mapMatrix M = Matrix.of fun i j => M i j z := by
    ext i j
    rfl
  rw [e] at h
  exact congrFun (congrFun h i) j

end EFun

end
