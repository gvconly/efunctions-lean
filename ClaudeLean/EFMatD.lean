-- The characteristic polynomial of U[F](1) over ℂ:  chi = ∏_j (X - F(α_j)).
--   K a field, finite over ℚ, with a basis b; θ ∈ K; ψ : K → ℂ a ring homomorphism.
--   eigenC        : ∑_i U[F](1)_{ik} ψ(b_i) = F(ψ θ) ψ(b_k)      (the complex form of `eigen`);
--   charpoly_U1C  : if ψ_j (j ∈ ι) are ring homomorphisms K → ℂ and the matrix V = (ψ_j(b_i)) is
--                   invertible, then V U = diag(F(ψ_j θ)) V, hence the characteristic polynomial of
--                   U[F](1) is ∏_j (X - F(ψ_j θ));
--   chi_map_prod  : the same for a power basis b_i = θ^i and homomorphisms with distinct ψ_j(θ)
--                   (V is then a Vandermonde matrix).
import Mathlib
import ClaudeLean.EFMatC

set_option linter.deprecated false

noncomputable section

namespace EFun

/-- `F(x)` for real `x`, computed in `ℂ`, is the real number `valAt F x`. -/
theorem efun_ofReal (G : PowerSeries ℚ) (x : ℝ) : efun G (x : ℂ) = ((valAt G x : ℝ) : ℂ) := by
  unfold efun valAt
  rw [Complex.ofReal_tsum]
  refine tsum_congr (fun N => ?_)
  unfold cc
  rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ratCast]

section General

variable {K : Type} [Field K] [Algebra ℚ K] {ι : Type} [Fintype ι] [DecidableEq ι]
  (b : Module.Basis ι ℚ K) (θ : K)

theorem psi_smulC (ψ : K →+* ℂ) (q : ℚ) (x : K) : ψ (q • x) = (q : ℂ) * ψ x := by
  have h : ψ (algebraMap ℚ K q) = (q : ℂ) := eq_ratCast (ψ.comp (algebraMap ℚ K)) q
  rw [Algebra.smul_def, map_mul, h]

theorem pow_eigenC (ψ : K →+* ℂ) (N : ℕ) (j : ι) :
    (ψ θ) ^ N * ψ (b j) = ∑ i, ((Lpow b θ N i j : ℚ) : ℂ) * ψ (b i) := by
  have h := congrArg ψ (Lpow_basis b θ N j)
  rw [map_mul, map_pow, map_sum] at h
  rw [h]
  exact Finset.sum_congr rfl (fun i _ => psi_smulC ψ _ _)

/-- **`F(ψ θ)` is an eigenvalue of `U[F](1)`** for every ring homomorphism `ψ : K → ℂ`. -/
theorem eigenC (F : PowerSeries ℚ) (hF : IsEFunction F)
    (hU : ∀ i j, IsEFunction (UG b θ F i j)) (ψ : K →+* ℂ) (j : ι) :
    ∑ i, ((val1 (UG b θ F i j) : ℝ) : ℂ) * ψ (b i) = efun F (ψ θ) * ψ (b j) := by
  have hs : ∀ i, HasSum (fun N : ℕ => cc (UG b θ F i j) N)
      ((val1 (UG b θ F i j) : ℝ) : ℂ) := by
    intro i
    have h := (absConv_of_isEFunction _ (hU i j)).hasSum 1
    rw [efun_one] at h
    have e : (fun N : ℕ => cc (UG b θ F i j) N)
        = (fun N : ℕ => cc (UG b θ F i j) N * (1 : ℂ) ^ N) :=
      funext (fun N => by rw [one_pow, mul_one])
    rw [e]
    exact h
  have h1 : HasSum (fun N : ℕ => ∑ i, cc (UG b θ F i j) N * ψ (b i))
      (∑ i, ((val1 (UG b θ F i j) : ℝ) : ℂ) * ψ (b i)) :=
    hasSum_sum (fun i _ => (hs i).mul_right (ψ (b i)))
  have ht : ∀ N : ℕ, cc F N * (ψ θ) ^ N * ψ (b j)
      = ∑ i, cc (UG b θ F i j) N * ψ (b i) := by
    intro N
    rw [mul_assoc, pow_eigenC b θ ψ N j, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    unfold cc
    rw [coeff_UG, Rat.cast_mul, mul_assoc]
  have h2 : HasSum (fun N : ℕ => cc F N * (ψ θ) ^ N * ψ (b j)) (efun F (ψ θ) * ψ (b j)) :=
    ((absConv_of_isEFunction F hF).hasSum (ψ θ)).mul_right (ψ (b j))
  have e : (fun N : ℕ => cc F N * (ψ θ) ^ N * ψ (b j))
      = (fun N : ℕ => ∑ i, cc (UG b θ F i j) N * ψ (b i)) := funext ht
  rw [e] at h2
  exact h1.unique h2

/-- The matrix `U[F](1)` with complex entries. -/
def U1C (F : PowerSeries ℚ) (_hU : ∀ i j, IsEFunction (UG b θ F i j)) : Matrix ι ι ℂ :=
  fun i j => ((val1 (UG b θ F i j) : ℝ) : ℂ)

theorem U1C_apply (F : PowerSeries ℚ) (hU : ∀ i j, IsEFunction (UG b θ F i j)) (i j : ι) :
    U1C b θ F hU i j = ((val1 (UG b θ F i j) : ℝ) : ℂ) := rfl

theorem U1C_eq (F : PowerSeries ℚ) (hU : ∀ i j, IsEFunction (UG b θ F i j)) :
    U1C b θ F hU = (U1 b θ F hU).map Complex.ofRealHom := by
  ext i j
  rfl

/-- Over `ℂ`, `chi` is the characteristic polynomial of the complex matrix `U[F](1)`. -/
theorem chi_map_eq_charpoly (F : PowerSeries ℚ) (hU : ∀ i j, IsEFunction (UG b θ F i j)) :
    (chi b θ F hU).map Complex.ofRealHom = (U1C b θ F hU).charpoly := by
  rw [chi_eq, U1C_eq]
  exact (Matrix.charpoly_map (U1 b θ F hU) Complex.ofRealHom).symm

/-- **The characteristic polynomial of `U[F](1)`** when `ι` ring homomorphisms `ψ_j : K → ℂ` are
given for which the matrix `(ψ_j(b_i))` is invertible. -/
theorem charpoly_U1C (F : PowerSeries ℚ) (hF : IsEFunction F)
    (hU : ∀ i j, IsEFunction (UG b θ F i j)) (ψ : ι → (K →+* ℂ))
    (V : Matrix ι ι ℂ) (hVapp : ∀ j i, V j i = ψ j (b i)) (hV : V.det ≠ 0) :
    (U1C b θ F hU).charpoly
      = ∏ j, (Polynomial.X - Polynomial.C (efun F (ψ j θ))) := by
  have hunit : IsUnit V := (Matrix.isUnit_iff_isUnit_det V).mpr (isUnit_iff_ne_zero.mpr hV)
  obtain ⟨u, hu⟩ := hunit
  have hVM : V * U1C b θ F hU = Matrix.diagonal (fun j => efun F (ψ j θ)) * V := by
    ext j k
    have hR : (Matrix.diagonal (fun j => efun F (ψ j θ)) * V) j k
        = efun F (ψ j θ) * V j k := by
      rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · rw [Matrix.diagonal_apply, if_pos rfl]
      · intro l _ hl
        rw [Matrix.diagonal_apply, if_neg (fun h => hl h.symm), zero_mul]
      · intro h
        exact absurd (Finset.mem_univ j) h
    rw [hR, Matrix.mul_apply, hVapp j k, ← eigenC b θ F hF hU (ψ j) k]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hVapp j i, U1C_apply, mul_comm]
  have hinv : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V (isUnit_iff_ne_zero.mpr hV)
  have hconj : V * U1C b θ F hU * V⁻¹ = Matrix.diagonal (fun j => efun F (ψ j θ)) := by
    rw [hVM, mul_assoc, hinv, mul_one]
  have h := Matrix.charpoly_units_conj u (U1C b θ F hU)
  rw [hu, hconj, Matrix.charpoly_diagonal] at h
  exact h.symm

end General

section PowerB

variable {K : Type} [Field K] [Algebra ℚ K]

/-- For a power basis the matrix `(ψ_j(b_i))` is a Vandermonde matrix. -/
theorem det_embed_ne {d : ℕ} (b : Module.Basis (Fin d) ℚ K) (θ : K)
    (hb : ∀ i, b i = θ ^ (i : ℕ)) (ψ : Fin d → (K →+* ℂ))
    (hinj : Function.Injective (fun j => ψ j θ)) :
    (Matrix.vandermonde (fun j => ψ j θ)).det ≠ 0
      ∧ ∀ j i, Matrix.vandermonde (fun j => ψ j θ) j i = ψ j (b i) := by
  refine ⟨Matrix.det_vandermonde_ne_zero_iff.mpr hinj, fun j i => ?_⟩
  rw [Matrix.vandermonde_apply, hb i, map_pow]

/-- **`chi = ∏_j (X - F(α_j))`** over `ℂ`, for a power basis `b_i = θ^i` and ring homomorphisms
`ψ_j : K → ℂ` with distinct values `α_j = ψ_j(θ)`. -/
theorem chi_map_prod {d : ℕ} (b : Module.Basis (Fin d) ℚ K) (θ : K)
    (hb : ∀ i, b i = θ ^ (i : ℕ)) (F : PowerSeries ℚ) (hF : IsEFunction F)
    (hU : ∀ i j, IsEFunction (UG b θ F i j)) (ψ : Fin d → (K →+* ℂ))
    (hinj : Function.Injective (fun j => ψ j θ)) :
    (chi b θ F hU).map Complex.ofRealHom
      = ∏ j, (Polynomial.X - Polynomial.C (efun F (ψ j θ))) := by
  rw [chi_map_eq_charpoly]
  exact charpoly_U1C b θ F hF hU ψ (Matrix.vandermonde (fun j => ψ j θ))
    (det_embed_ne b θ hb ψ hinj).2 (det_embed_ne b θ hb ψ hinj).1

end PowerB

end EFun

end
