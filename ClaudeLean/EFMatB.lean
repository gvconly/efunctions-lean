-- The entries of the matrix U[F] = F(zC) are E-functions when F is an E-function (C = the rational
-- matrix of multiplication by θ ≠ 0 in a basis of a finite extension K of ℚ).
--   holonomic_UG   : holonomy.  If F lies in the ℚ[z]-span of v_1..v_s and D v_a' lies in this span,
--                    then the entries of U[F] lie in the span of the entries of the U[v_a], and
--                    Dt (U[v_a]_{kj})' lies in this span, where A M(D) = Dt 1 (file EFMatA);
--   EG_UG          : growth and denominators (the entries of C^N are bounded by c^N and have the
--                    denominator δ^N);
--   isEFunction_UG : the conclusion.
import Mathlib
import ClaudeLean.EFMatA

set_option linter.deprecated false

noncomputable section

namespace EFun

variable {K : Type} [Field K] [Algebra ℚ K] {ι : Type} [Fintype ι] [DecidableEq ι]
  (b : Module.Basis ι ℚ K) (θ : K)

/-! ### Holonomy -/

/-- The family of the entries of the matrices `U[v_a]`. -/
def WU {κ : Type} (v : κ → PowerSeries ℚ) : κ × ι × ι → PowerSeries ℚ :=
  fun t => UG b θ (v t.1) t.2.1 t.2.2

theorem inSpan_UG {κ : Type} [Fintype κ] (v : κ → PowerSeries ℚ) {x : PowerSeries ℚ}
    (hx : InSpan v x) (i j : ι) : InSpan (WU b θ v) (UG b θ x i j) := by
  obtain ⟨c, hc⟩ := hx
  rw [hc, UG_sum]
  refine InSpan.finsum _ _ _ (fun a _ => ?_)
  show InSpan (WU b θ v) (UG b θ ((c a : PowerSeries ℚ) * v a) i j)
  rw [UG_pmul]
  exact InSpan.finsum _ _ _
    (fun k _ => inSpan_single (WU b θ v) (a, k, j) (MP b θ (c a) i k))

/-- `Dt · U[G] = A · U[D G]` when `A · M(D) = Dt · 1`. -/
theorem adj_UG (D Dt : Polynomial ℚ) (A : Matrix ι ι (Polynomial ℚ))
    (hA : ∀ l k, ∑ i, A l i * MP b θ D i k = if l = k then Dt else 0)
    (G : PowerSeries ℚ) (l j : ι) :
    (Dt : PowerSeries ℚ) * UG b θ G l j
      = ∑ i, (A l i : PowerSeries ℚ) * UG b θ ((D : PowerSeries ℚ) * G) i j := by
  have h1 : ∀ i, (A l i : PowerSeries ℚ) * UG b θ ((D : PowerSeries ℚ) * G) i j
      = ∑ k, ((A l i * MP b θ D i k : Polynomial ℚ) : PowerSeries ℚ) * UG b θ G k j := by
    intro i
    rw [UG_pmul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Polynomial.coe_mul, mul_assoc]
  have h2 : ∑ i, (A l i : PowerSeries ℚ) * UG b θ ((D : PowerSeries ℚ) * G) i j
      = ∑ i, ∑ k, ((A l i * MP b θ D i k : Polynomial ℚ) : PowerSeries ℚ) * UG b θ G k j :=
    Finset.sum_congr rfl (fun i _ => h1 i)
  have h3 : ∀ k, ∑ i, ((A l i * MP b θ D i k : Polynomial ℚ) : PowerSeries ℚ) * UG b θ G k j
      = ((if l = k then Dt else 0 : Polynomial ℚ) : PowerSeries ℚ) * UG b θ G k j := by
    intro k
    rw [← hA l k, coe_finsum, Finset.sum_mul]
  have h4 : ∑ k, ∑ i, ((A l i * MP b θ D i k : Polynomial ℚ) : PowerSeries ℚ) * UG b θ G k j
      = ∑ k, ((if l = k then Dt else 0 : Polynomial ℚ) : PowerSeries ℚ) * UG b θ G k j :=
    Finset.sum_congr rfl (fun k _ => h3 k)
  have h5 : ∑ k, ((if l = k then Dt else 0 : Polynomial ℚ) : PowerSeries ℚ) * UG b θ G k j
      = (Dt : PowerSeries ℚ) * UG b θ G l j := by
    rw [Finset.sum_eq_single l]
    · rw [if_pos rfl]
    · intro k _ hk
      rw [if_neg (fun h => hk h.symm), Polynomial.coe_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ l) h
  calc (Dt : PowerSeries ℚ) * UG b θ G l j
      = ∑ k, ((if l = k then Dt else 0 : Polynomial ℚ) : PowerSeries ℚ) * UG b θ G k j := h5.symm
    _ = ∑ k, ∑ i, ((A l i * MP b θ D i k : Polynomial ℚ) : PowerSeries ℚ) * UG b θ G k j :=
        h4.symm
    _ = ∑ i, ∑ k, ((A l i * MP b θ D i k : Polynomial ℚ) : PowerSeries ℚ) * UG b θ G k j :=
        Finset.sum_comm
    _ = ∑ i, (A l i : PowerSeries ℚ) * UG b θ ((D : PowerSeries ℚ) * G) i j := h2.symm

/-- **The entries of `U[F]` are holonomic** when `F` is. -/
theorem holonomic_UG (hθ : θ ≠ 0) {F : PowerSeries ℚ} (hF : Holonomic F) (i j : ι) :
    Holonomic (UG b θ F i j) := by
  obtain ⟨s, v, D, hD, hFv, hv⟩ := hF.exists_span
  obtain ⟨Dt, A, hDt, hA⟩ := exists_adj b θ hθ D hD
  refine holonomic_of_span (WU b θ v) Dt hDt ?_ (inSpan_UG b θ v hFv i j)
  intro t
  have key : ∀ k, InSpan (WU b θ v)
      ((Dt : PowerSeries ℚ) * ((Lpow b θ 1 t.2.1 k) • UG b θ (pderiv (v t.1)) k t.2.2)) := by
    intro k
    have e : (Dt : PowerSeries ℚ) * ((Lpow b θ 1 t.2.1 k) • UG b θ (pderiv (v t.1)) k t.2.2)
        = ((Polynomial.C (Lpow b θ 1 t.2.1 k) : Polynomial ℚ) : PowerSeries ℚ)
          * ((Dt : PowerSeries ℚ) * UG b θ (pderiv (v t.1)) k t.2.2) := by
      rw [← coe_C_mul]
      exact mul_left_comm _ _ _
    rw [e, adj_UG b θ D Dt A hA]
    exact (InSpan.finsum _ _ _
      (fun i' _ => (inSpan_UG b θ v (hv t.1) i' t.2.2).pmul (A k i'))).pmul _
  have e2 : (Dt : PowerSeries ℚ) * pderiv (WU b θ v t)
      = ∑ k, (Dt : PowerSeries ℚ)
          * ((Lpow b θ 1 t.2.1 k) • UG b θ (pderiv (v t.1)) k t.2.2) := by
    show (Dt : PowerSeries ℚ) * pderiv (UG b θ (v t.1) t.2.1 t.2.2) = _
    rw [pderiv_UG, Finset.mul_sum]
  rw [e2]
  exact InSpan.finsum _ _ _ (fun k _ => key k)

/-! ### Growth and denominators -/

theorem Lpow_zero (i j : ι) : Lpow b θ 0 i j = if i = j then 1 else 0 := by
  unfold Lpow
  rw [pow_zero, map_one, Matrix.one_apply]

theorem Lpow_succ (N : ℕ) (i j : ι) :
    Lpow b θ (N + 1) i j = ∑ k, Lpow b θ 1 i k * Lpow b θ N k j := by
  rw [Nat.add_comm N 1]
  exact Lpow_add b θ 1 N i j

/-- The entries of `C^N` are bounded by `c^N`. -/
theorem exists_Lpow_bound : ∃ c : ℕ, 1 ≤ c ∧ ∀ N i j, |Lpow b θ N i j| ≤ (c : ℚ) ^ N := by
  obtain ⟨c, hc1, hc⟩ : ∃ c : ℕ, 1 ≤ c ∧ ∑ i, ∑ k, |Lpow b θ 1 i k| ≤ (c : ℚ) := by
    refine ⟨⌈∑ i, ∑ k, |Lpow b θ 1 i k|⌉₊ + 1, Nat.le_add_left 1 _, ?_⟩
    have h2 : ∑ i, ∑ k, |Lpow b θ 1 i k| ≤ ((⌈∑ i, ∑ k, |Lpow b θ 1 i k|⌉₊ : ℕ) : ℚ) :=
      Nat.le_ceil _
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  have hrow : ∀ i, ∑ k, |Lpow b θ 1 i k| ≤ (c : ℚ) := by
    intro i
    have h1 : ∑ k, |Lpow b θ 1 i k| ≤ ∑ i', ∑ k, |Lpow b θ 1 i' k| :=
      Finset.single_le_sum (f := fun i' => ∑ k, |Lpow b θ 1 i' k|)
        (fun i' _ => Finset.sum_nonneg (fun k _ => abs_nonneg _)) (Finset.mem_univ i)
    exact h1.trans hc
  refine ⟨c, hc1, fun N => ?_⟩
  induction N with
  | zero =>
    intro i j
    rw [Lpow_zero, pow_zero]
    by_cases h : i = j
    · rw [if_pos h]
      exact le_of_eq abs_one
    · rw [if_neg h]
      exact (le_of_eq abs_zero).trans zero_le_one
  | succ N ih =>
    intro i j
    rw [Lpow_succ]
    have h1 : |∑ k, Lpow b θ 1 i k * Lpow b θ N k j|
        ≤ ∑ k, |Lpow b θ 1 i k * Lpow b θ N k j| := Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ k, |Lpow b θ 1 i k * Lpow b θ N k j|
        ≤ ∑ k, |Lpow b θ 1 i k| * (c : ℚ) ^ N := by
      refine Finset.sum_le_sum (fun k _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (ih k j) (abs_nonneg _)
    have h3 : ∑ k, |Lpow b θ 1 i k| * (c : ℚ) ^ N = (∑ k, |Lpow b θ 1 i k|) * (c : ℚ) ^ N := by
      rw [Finset.sum_mul]
    have h4 : (∑ k, |Lpow b θ 1 i k|) * (c : ℚ) ^ N ≤ (c : ℚ) * (c : ℚ) ^ N :=
      mul_le_mul_of_nonneg_right (hrow i) (pow_nonneg (Nat.cast_nonneg c) N)
    have h5 : (c : ℚ) * (c : ℚ) ^ N = (c : ℚ) ^ (N + 1) := by ring
    exact h1.trans (h2.trans ((le_of_eq h3).trans (h4.trans (le_of_eq h5))))

theorem int_mem (z : ℤ) : (z : ℚ) ∈ (Int.castRingHom ℚ).range :=
  RingHom.mem_range.mpr ⟨z, eq_intCast (Int.castRingHom ℚ) z⟩

theorem nat_mem (n : ℕ) : (n : ℚ) ∈ (Int.castRingHom ℚ).range := by
  have h := int_mem (n : ℤ)
  rw [Int.cast_natCast] at h
  exact h

theorem exists_of_mem {x : ℚ} (h : x ∈ (Int.castRingHom ℚ).range) : ∃ z : ℤ, x = (z : ℚ) := by
  obtain ⟨z, hz⟩ := RingHom.mem_range.mp h
  exact ⟨z, hz.symm.trans (eq_intCast (Int.castRingHom ℚ) z)⟩

/-- The entries of `C^N` have the denominator `δ^N`. -/
theorem exists_Lpow_den : ∃ δ : ℕ, 0 < δ ∧
    ∀ N i j, (δ : ℚ) ^ N * Lpow b θ N i j ∈ (Int.castRingHom ℚ).range := by
  classical
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ, δ = ∏ p : ι × ι, (Lpow b θ 1 p.1 p.2).den := ⟨_, rfl⟩
  have hpos : 0 < δ := by
    rw [hδ]
    exact Finset.prod_pos (fun p _ => Rat.den_pos _)
  have h1 : ∀ i k, (δ : ℚ) * Lpow b θ 1 i k ∈ (Int.castRingHom ℚ).range := by
    intro i k
    have e1 : δ = (Lpow b θ 1 i k).den
        * ∏ p ∈ Finset.univ.erase (i, k), (Lpow b θ 1 p.1 p.2).den := by
      rw [hδ]
      exact (Finset.mul_prod_erase Finset.univ (fun p : ι × ι => (Lpow b θ 1 p.1 p.2).den)
        (Finset.mem_univ (i, k))).symm
    have e2 : (δ : ℚ) * Lpow b θ 1 i k
        = ((∏ p ∈ Finset.univ.erase (i, k), (Lpow b θ 1 p.1 p.2).den : ℕ) : ℚ)
          * ((Lpow b θ 1 i k).num : ℚ) := by
      have e3 : (δ : ℚ) = (((Lpow b θ 1 i k).den
          * ∏ p ∈ Finset.univ.erase (i, k), (Lpow b θ 1 p.1 p.2).den : ℕ) : ℚ) :=
        congrArg (fun n : ℕ => (n : ℚ)) e1
      rw [e3, Nat.cast_mul, ← Rat.mul_den_eq_num (Lpow b θ 1 i k)]
      ring
    rw [e2]
    exact mul_mem (nat_mem _) (int_mem _)
  refine ⟨δ, hpos, fun N => ?_⟩
  induction N with
  | zero =>
    intro i j
    rw [pow_zero, one_mul, Lpow_zero]
    by_cases h : i = j
    · rw [if_pos h]
      exact one_mem _
    · rw [if_neg h]
      exact zero_mem _
  | succ N ih =>
    intro i j
    have e : (δ : ℚ) ^ (N + 1) * Lpow b θ (N + 1) i j
        = ∑ k, ((δ : ℚ) * Lpow b θ 1 i k) * ((δ : ℚ) ^ N * Lpow b θ N k j) := by
      rw [Lpow_succ, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      ring
    rw [e]
    exact sum_mem (fun k _ => mul_mem (h1 i k) (ih k j))

theorem ecoeff_UG (G : PowerSeries ℚ) (i j : ι) (N : ℕ) :
    ecoeff (UG b θ G i j) N = ecoeff G N * Lpow b θ N i j := by
  unfold ecoeff
  rw [coeff_UG]
  ring

/-- **The entries of `U[F]` are in the class `EG`** when `F` is. -/
theorem EG_UG {F : PowerSeries ℚ} (hF : EG F) (i j : ι) : EG (UG b θ F i j) := by
  obtain ⟨C, hC⟩ := hF.grow
  obtain ⟨D, hD⟩ := hF.den
  obtain ⟨c, hc1, hc⟩ := exists_Lpow_bound b θ
  obtain ⟨δ, hδ, hint⟩ := exists_Lpow_den b θ
  refine ⟨⟨C * c, fun N => ?_⟩, ⟨D * δ, fun N => ?_⟩⟩
  · rw [ecoeff_UG, abs_mul]
    have h1 : |ecoeff F N| * |Lpow b θ N i j| ≤ (C : ℚ) ^ (N + 1) * (c : ℚ) ^ N :=
      mul_le_mul (hC N) (hc N i j) (abs_nonneg _) (pow_nonneg (Nat.cast_nonneg C) _)
    have hcq : (1 : ℚ) ≤ (c : ℚ) := by exact_mod_cast hc1
    have hcN : (0 : ℚ) ≤ (c : ℚ) ^ N := pow_nonneg (Nat.cast_nonneg c) N
    have h2 : (c : ℚ) ^ N ≤ (c : ℚ) ^ (N + 1) := by
      have h := mul_le_mul_of_nonneg_left hcq hcN
      rw [mul_one, ← pow_succ] at h
      exact h
    have h3 : (C : ℚ) ^ (N + 1) * (c : ℚ) ^ N ≤ (C : ℚ) ^ (N + 1) * (c : ℚ) ^ (N + 1) :=
      mul_le_mul_of_nonneg_left h2 (pow_nonneg (Nat.cast_nonneg C) _)
    have e : ((C * c : ℕ) : ℚ) ^ (N + 1) = (C : ℚ) ^ (N + 1) * (c : ℚ) ^ (N + 1) := by
      rw [Nat.cast_mul, mul_pow]
    rw [e]
    exact h1.trans h3
  · obtain ⟨Δ, hΔ0, hΔle, hΔ⟩ := hD N
    refine ⟨Δ * δ ^ N, Nat.mul_pos hΔ0 (pow_pos hδ N), ?_, fun N' hN' => ?_⟩
    · have h1 : δ ^ N ≤ δ ^ (N + 1) := Nat.pow_le_pow_right hδ (Nat.le_succ N)
      rw [mul_pow]
      exact Nat.mul_le_mul hΔle h1
    · obtain ⟨z, hz⟩ := hΔ N' hN'
      have hm : ((Δ * δ ^ N : ℕ) : ℚ) * ecoeff (UG b θ F i j) N'
          ∈ (Int.castRingHom ℚ).range := by
        have e : ((Δ * δ ^ N : ℕ) : ℚ) * ecoeff (UG b θ F i j) N'
            = (z : ℚ) * (((δ ^ (N - N') : ℕ) : ℚ) * ((δ : ℚ) ^ N' * Lpow b θ N' i j)) := by
          have e2 : δ ^ N = δ ^ (N - N') * δ ^ N' := by
            rw [← pow_add, Nat.sub_add_cancel hN']
          rw [ecoeff_UG, ← hz, e2]
          push_cast
          ring
        rw [e]
        exact mul_mem (int_mem z) (mul_mem (nat_mem _) (hint N' i j))
      exact exists_of_mem hm

/-- **The entries of `U[F]` are E-functions** when `F` is an E-function and `θ ≠ 0`. -/
theorem isEFunction_UG (hθ : θ ≠ 0) {F : PowerSeries ℚ} (hF : IsEFunction F) (i j : ι) :
    IsEFunction (UG b θ F i j) :=
  isEFunction_of (holonomic_UG b θ hθ hF.holonomic i j) (EG_UG b θ hF.eg i j)

end EFun

end
