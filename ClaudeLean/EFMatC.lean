-- The value F(α) is an eigenvalue of the real matrix U[F](1), and the characteristic polynomial of
-- this matrix has coefficients which are values at 1 of E-functions.
--   K a field, finite over ℚ, with a basis b; θ ∈ K; ψ : K → ℝ a ring homomorphism, α = ψ(θ).
--   valAt F x     : the value ∑ F_N x^N of a power series at a real point;
--   eigen         : ∑_i U[F](1)_{ij} ψ(b_i) = F(α) ψ(b_j)        (termwise: θ^N b_j = ∑_i (C^N)_{ij} b_i);
--   UE, gk, chi   : U[F] as a matrix over the ring of E-functions, the coefficients g_k of its
--                   characteristic polynomial (E-functions), and the real polynomial
--                   chi = ∑ g_k(1) X^k  = the characteristic polynomial of U[F](1);
--   chi_root      : chi(F(α)) = 0.
import Mathlib
import ClaudeLean.EFMatA

set_option linter.deprecated false

noncomputable section

namespace EFun

variable {K : Type} [Field K] [Algebra ℚ K] {ι : Type} [Fintype ι] [DecidableEq ι]
  (b : Module.Basis ι ℚ K) (θ : K)

/-! ### The eigenvector -/

/-- `θ^N b_j = ∑_i (C^N)_{ij} b_i`. -/
theorem Lpow_basis (N : ℕ) (j : ι) : θ ^ N * b j = ∑ i, Lpow b θ N i j • b i := by
  refine (b.sum_repr (θ ^ N * b j)).symm.trans (Finset.sum_congr rfl (fun i _ => ?_))
  show (b.repr (θ ^ N * b j)) i • b i = (Algebra.leftMulMatrix b (θ ^ N)) i j • b i
  rw [Algebra.leftMulMatrix_eq_repr_mul]

theorem psi_smul (ψ : K →+* ℝ) (q : ℚ) (x : K) : ψ (q • x) = (q : ℝ) * ψ x := by
  have h : ψ (algebraMap ℚ K q) = (q : ℝ) := eq_ratCast (ψ.comp (algebraMap ℚ K)) q
  rw [Algebra.smul_def, map_mul, h]

omit [Fintype ι] [DecidableEq ι] in
theorem psi_basis_ne (ψ : K →+* ℝ) (j : ι) : ψ (b j) ≠ 0 := by
  intro h
  exact b.ne_zero j (ψ.injective (h.trans (map_zero ψ).symm))

theorem pow_eigen (ψ : K →+* ℝ) (N : ℕ) (j : ι) :
    (ψ θ) ^ N * ψ (b j) = ∑ i, ((Lpow b θ N i j : ℚ) : ℝ) * ψ (b i) := by
  have h := congrArg ψ (Lpow_basis b θ N j)
  rw [map_mul, map_pow, map_sum] at h
  rw [h]
  exact Finset.sum_congr rfl (fun i _ => psi_smul ψ _ _)

/-- The value of a power series with rational coefficients at a real point: `∑ G_N x^N`. -/
def valAt (G : PowerSeries ℚ) (x : ℝ) : ℝ :=
  ∑' N : ℕ, ((PowerSeries.coeff N G : ℚ) : ℝ) * x ^ N

theorem valAt_one (G : PowerSeries ℚ) : valAt G 1 = val1 G := by
  unfold valAt val1
  refine tsum_congr (fun N => ?_)
  rw [one_pow, mul_one]

theorem hasSum_eigen (F : PowerSeries ℚ) (hU : ∀ i j, IsEFunction (UG b θ F i j))
    (ψ : K →+* ℝ) (j : ι) :
    HasSum (fun N : ℕ => ((PowerSeries.coeff N F : ℚ) : ℝ) * (ψ θ) ^ N * ψ (b j))
      (∑ i, val1 (UG b θ F i j) * ψ (b i)) := by
  have hs : ∀ i, HasSum (fun N : ℕ => ((PowerSeries.coeff N (UG b θ F i j) : ℚ) : ℝ))
      (val1 (UG b θ F i j)) := fun i => (summable_coeff _ (hU i j)).hasSum
  have h1 : HasSum
      (fun N : ℕ => ∑ i, ((PowerSeries.coeff N (UG b θ F i j) : ℚ) : ℝ) * ψ (b i))
      (∑ i, val1 (UG b θ F i j) * ψ (b i)) :=
    hasSum_sum (fun i _ => (hs i).mul_right (ψ (b i)))
  have ht : ∀ N : ℕ, ((PowerSeries.coeff N F : ℚ) : ℝ) * (ψ θ) ^ N * ψ (b j)
      = ∑ i, ((PowerSeries.coeff N (UG b θ F i j) : ℚ) : ℝ) * ψ (b i) := by
    intro N
    rw [mul_assoc, pow_eigen b θ ψ N j, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [coeff_UG, Rat.cast_mul, mul_assoc]
  have e : (fun N : ℕ => ((PowerSeries.coeff N F : ℚ) : ℝ) * (ψ θ) ^ N * ψ (b j))
      = (fun N : ℕ => ∑ i, ((PowerSeries.coeff N (UG b θ F i j) : ℚ) : ℝ) * ψ (b i)) :=
    funext ht
  rw [e]
  exact h1

/-- The series `∑ F_N α^N` converges, to `(∑_i U[F](1)_{ij} ψ(b_i)) / ψ(b_j)`. -/
theorem hasSum_valAt (F : PowerSeries ℚ) (hU : ∀ i j, IsEFunction (UG b θ F i j))
    (ψ : K →+* ℝ) (j : ι) :
    HasSum (fun N : ℕ => ((PowerSeries.coeff N F : ℚ) : ℝ) * (ψ θ) ^ N)
      ((∑ i, val1 (UG b θ F i j) * ψ (b i)) * (ψ (b j))⁻¹) := by
  have hw : ψ (b j) ≠ 0 := psi_basis_ne b ψ j
  have h3 := (hasSum_eigen b θ F hU ψ j).mul_right (ψ (b j))⁻¹
  have e : (fun N : ℕ => ((PowerSeries.coeff N F : ℚ) : ℝ) * (ψ θ) ^ N)
      = (fun N : ℕ => ((PowerSeries.coeff N F : ℚ) : ℝ) * (ψ θ) ^ N * ψ (b j) * (ψ (b j))⁻¹) :=
    funext (fun N => (mul_inv_cancel_right₀ hw _).symm)
  rw [e]
  exact h3

/-- **`F(α)` is an eigenvalue of `U[F](1)`**, with the eigenvector `(ψ(b_i))_i`. -/
theorem eigen (F : PowerSeries ℚ) (hU : ∀ i j, IsEFunction (UG b θ F i j))
    (ψ : K →+* ℝ) (j : ι) :
    ∑ i, val1 (UG b θ F i j) * ψ (b i) = valAt F (ψ θ) * ψ (b j) := by
  have hw : ψ (b j) ≠ 0 := psi_basis_ne b ψ j
  have h4 : valAt F (ψ θ) = (∑ i, val1 (UG b θ F i j) * ψ (b i)) * (ψ (b j))⁻¹ :=
    (hasSum_valAt b θ F hU ψ j).tsum_eq
  rw [h4, inv_mul_cancel_right₀ hw]

/-! ### The characteristic polynomial -/

/-- The matrix `U[F]` over the ring of E-functions. -/
def UE (F : PowerSeries ℚ) (hU : ∀ i j, IsEFunction (UG b θ F i j)) : Matrix ι ι efSubring :=
  fun i j => ⟨UG b θ F i j, mem_efSubring.mpr (hU i j)⟩

/-- The coefficients of the characteristic polynomial of `U[F]`. -/
def gk (F : PowerSeries ℚ) (hU : ∀ i j, IsEFunction (UG b θ F i j)) (k : ℕ) : PowerSeries ℚ :=
  ((UE b θ F hU).charpoly.coeff k).1

theorem isEFunction_gk (F : PowerSeries ℚ) (hU : ∀ i j, IsEFunction (UG b θ F i j)) (k : ℕ) :
    IsEFunction (gk b θ F hU k) :=
  mem_efSubring.mp ((UE b θ F hU).charpoly.coeff k).2

/-- The real matrix `U[F](1)`. -/
def U1 (F : PowerSeries ℚ) (hU : ∀ i j, IsEFunction (UG b θ F i j)) : Matrix ι ι ℝ :=
  (UE b θ F hU).map ev1

theorem U1_apply (F : PowerSeries ℚ) (hU : ∀ i j, IsEFunction (UG b θ F i j)) (i j : ι) :
    U1 b θ F hU i j = val1 (UG b θ F i j) := rfl

/-- The real polynomial `∑ g_k(1) X^k`. -/
def chi (F : PowerSeries ℚ) (hU : ∀ i j, IsEFunction (UG b θ F i j)) : Polynomial ℝ :=
  ((UE b θ F hU).charpoly).map ev1

theorem chi_coeff (F : PowerSeries ℚ) (hU : ∀ i j, IsEFunction (UG b θ F i j)) (k : ℕ) :
    (chi b θ F hU).coeff k = val1 (gk b θ F hU k) := by
  show (Polynomial.map ev1 (UE b θ F hU).charpoly).coeff k
    = ev1 ((UE b θ F hU).charpoly.coeff k)
  exact Polynomial.coeff_map ev1 k

/-- `chi` is the characteristic polynomial of `U[F](1)`. -/
theorem chi_eq (F : PowerSeries ℚ) (hU : ∀ i j, IsEFunction (UG b θ F i j)) :
    chi b θ F hU = (U1 b θ F hU).charpoly :=
  (Matrix.charpoly_map (UE b θ F hU) ev1).symm

theorem chi_monic (F : PowerSeries ℚ) (hU : ∀ i j, IsEFunction (UG b θ F i j)) :
    (chi b θ F hU).Monic := by
  rw [chi_eq]
  exact Matrix.charpoly_monic _

theorem chi_natDegree (F : PowerSeries ℚ) (hU : ∀ i j, IsEFunction (UG b θ F i j)) :
    (chi b θ F hU).natDegree = Fintype.card ι := by
  rw [chi_eq]
  exact Matrix.charpoly_natDegree_eq_dim _

theorem scalar_sub_apply (t : ℝ) (M : Matrix ι ι ℝ) (i j : ι) :
    (Matrix.scalar ι t - M) i j = (if i = j then t else 0) - M i j := by
  rw [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply]

/-- **`F(α)` is a root of `chi`.** -/
theorem chi_root [Nonempty ι] (F : PowerSeries ℚ) (hU : ∀ i j, IsEFunction (UG b θ F i j))
    (ψ : K →+* ℝ) : (chi b θ F hU).eval (valAt F (ψ θ)) = 0 := by
  rw [chi_eq, Matrix.eval_charpoly]
  refine Matrix.exists_vecMul_eq_zero_iff.mp ⟨fun i => ψ (b i), ?_, ?_⟩
  · intro h
    obtain ⟨j0⟩ := (inferInstance : Nonempty ι)
    exact psi_basis_ne b ψ j0 (congrFun h j0)
  · funext j
    show ∑ i, ψ (b i) * (Matrix.scalar ι (valAt F (ψ θ)) - U1 b θ F hU) i j = 0
    have e : ∀ i, ψ (b i) * (Matrix.scalar ι (valAt F (ψ θ)) - U1 b θ F hU) i j
        = (if i = j then valAt F (ψ θ) * ψ (b i) else 0) - val1 (UG b θ F i j) * ψ (b i) := by
      intro i
      rw [scalar_sub_apply, U1_apply]
      by_cases h : i = j
      · simp only [if_pos h]
        ring
      · simp only [if_neg h]
        ring
    have e2 : ∑ i, (if i = j then valAt F (ψ θ) * ψ (b i) else 0)
        = valAt F (ψ θ) * ψ (b j) := by
      rw [Finset.sum_eq_single j]
      · rw [if_pos rfl]
      · intro i _ hi
        rw [if_neg hi]
      · intro h
        exact absurd (Finset.mem_univ j) h
    calc ∑ i, ψ (b i) * (Matrix.scalar ι (valAt F (ψ θ)) - U1 b θ F hU) i j
        = ∑ i, ((if i = j then valAt F (ψ θ) * ψ (b i) else 0)
            - val1 (UG b θ F i j) * ψ (b i)) := Finset.sum_congr rfl (fun i _ => e i)
      _ = ∑ i, (if i = j then valAt F (ψ θ) * ψ (b i) else 0)
            - ∑ i, val1 (UG b θ F i j) * ψ (b i) := by rw [Finset.sum_sub_distrib]
      _ = 0 := by rw [e2, eigen b θ F hU ψ j, sub_self]

end EFun

end
