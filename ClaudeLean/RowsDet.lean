-- Preparation of the Siegel step: for a solution whose coefficient vectors lie in a graded
-- subspace Sg, the vanishing of e = dim C(Sg) well-chosen forms implies the vanishing of all.
import Mathlib
import ClaudeLean.PSRel
import ClaudeLean.ZeroCore
import ClaudeLean.Complement
open Polynomial Module

namespace ExpAlpha
variable {K : Type*} [Field K] [CharZero K] {ι γ : Type*} [Fintype ι] [Fintype γ]
open Classical
set_option linter.unusedSectionVars false

/-- coordinates on which a subspace `W` of `K^γ` is faithfully represented -/
theorem exists_coord_inj (W : Submodule K (γ → K)) :
    ∃ γ0 : Finset γ, γ0.card = finrank K W ∧ ∀ y ∈ W, (∀ A ∈ γ0, y A = 0) → y = 0 := by
  obtain ⟨s, hs, _, hcard⟩ := exists_coord_complement W
  refine ⟨sᶜ, ?_, ?_⟩
  · rw [Finset.card_compl]
    omega
  · intro y hy h
    apply hs y hy
    intro a ha
    exact h a (Finset.mem_compl.mpr ha)

/-- a graded subspace is stable under multiplication by functions of the exponent -/
theorem graded_mul_fun (ω : ι → K) (S : Submodule K (ι → K)) (hS : IsGraded ω S)
    (v : ι → K) (hv : v ∈ S) (g : K → K) : (fun a => g (ω a) * v a) ∈ S := by
  have e : (fun a => g (ω a) * v a)
      = ∑ u ∈ Finset.univ.image ω, g u • (fun a => if ω a = u then v a else 0) := by
    funext a
    rw [Finset.sum_apply, Finset.sum_eq_single (ω a)]
    · simp
    · intro u _ hne
      simp [Ne.symm hne]
    · intro h
      exact absurd (Finset.mem_image_of_mem ω (Finset.mem_univ a)) h
  rw [e]
  exact Submodule.sum_mem _ (fun u _ => Submodule.smul_mem _ _ (hS v hv u))

/-- the vector of `j`-th Taylor coefficients of the functions `P_a exp(ω_a x)` lies in `Sg` -/
theorem coeffvec_mem (ω : ι → K) (P : ι → K[X]) (Sg : Submodule K (ι → K)) (hSg : IsGraded ω Sg)
    (hP : ∀ k, (fun a => (P a).coeff k) ∈ Sg) (j : ℕ) :
    (fun a => PowerSeries.coeff j ((P a : PowerSeries K) * E (ω a))) ∈ Sg := by
  have e : (fun a => PowerSeries.coeff j ((P a : PowerSeries K) * E (ω a)))
      = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j,
          (fun a => ((ω a) ^ (p : ℕ × ℕ).2 / ((p : ℕ × ℕ).2.factorial : K)) * (P a).coeff (p : ℕ × ℕ).1) := by
    funext a
    rw [PowerSeries.coeff_mul, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro p _
    rw [Polynomial.coeff_coe, coeff_E, mul_comm]
  rw [e]
  exact Submodule.sum_mem _ (fun p _ =>
    graded_mul_fun ω Sg hSg _ (hP p.1) (fun u => u ^ p.2 / (p.2.factorial : K)))

/-- **Reduction of the conditions.**  If the coefficient vectors of `P` lie in the graded subspace
`Sg`, and `γ0` is a set of rows on which `C(Sg)` is faithfully represented, then the vanishing to
order `T` of the forms `L_A`, `A ∈ γ0`, implies the vanishing of all the forms. -/
theorem rows_of_subrows (ω : ι → K) (P : ι → K[X]) (Cm : Matrix γ ι K)
    (Sg : Submodule K (ι → K)) (hSg : IsGraded ω Sg) (hP : ∀ k, (fun a => (P a).coeff k) ∈ Sg)
    (γ0 : Finset γ)
    (hγ0 : ∀ y ∈ Sg.map Cm.mulVecLin, (∀ A ∈ γ0, y A = 0) → y = 0) (T : ℕ)
    (h0 : ∀ A ∈ γ0, (fun a => Cm A a) ∈ vanishG ω P 0 T) :
    ∀ A, (fun a => Cm A a) ∈ vanishG ω P 0 T := by
  have hcoef : ∀ (A : γ) (j : ℕ), PowerSeries.coeff j (gps ω P (fun a => Cm A a) 0)
      = Cm.mulVec (fun a => PowerSeries.coeff j ((P a : PowerSeries K) * E (ω a))) A := by
    intro A j
    rw [gps_zero_eq, map_sum]
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro a _
    rw [map_smul, smul_eq_mul]
  intro A
  rw [mem_vanishG_iff_dvd, PowerSeries.X_pow_dvd_iff]
  intro j hj
  rw [hcoef]
  have hy := hγ0 _ (Submodule.mem_map_of_mem (f := Cm.mulVecLin) (coeffvec_mem ω P Sg hSg hP j))
    (by
      intro A' hA'
      have h1 := (mem_vanishG_iff_dvd _ _ _ _).mp (h0 A' hA')
      rw [PowerSeries.X_pow_dvd_iff] at h1
      have h2 := h1 j hj
      rw [hcoef] at h2
      exact h2)
  exact congrFun hy A

#print axioms rows_of_subrows
end ExpAlpha
