-- The zero estimate in the abstract frame, from the multiplicity estimate (Theorem A).
--   Ns: an admissible module of maximal slope r/e and, among those, of minimal r;  S: the system on
--   Ns/T (rank r);  P = ∑ p_i C_i with deg p_i ≤ N, p ≠ 0;  all the pairings of F vanish to order ≥ κ
--   at 0 on P.  If κ is large,
--        (N+1)(r s − 1) + (c1+1) e s ≤ e s κ        (e = e(Ns), s = number of generators),
--   then for every integer τ with (N+1) r − τ ≤ e κ, 0 ≤ τ ≤ N − c1, and every α ≠ 0:
--        r ≤ rank of the first τ + c1 − 1 derivatives of P at α.
--   Proof: Theorem A is applied twice to the system on Ns/T and the e(N') solutions coming from F
--   with independent remainders, N' = N'(P):  first with τ = −c1 − 1 (an upper bound for κ, which with
--   the choice of Ns gives r(N') = r, that is ϱ = 0, and e(N') = e), then with the given τ.
import Mathlib
import ClaudeLean.EFFrame4

noncomputable section

namespace EFun

/-- Vectors of `U` independent modulo `A`, as many as `dim U − dim (U ∩ A)`. -/
theorem exists_indep_mod {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (U A : Submodule ℂ V) :
    ∃ (J : ℕ) (v : Fin J → V),
      J + Module.finrank ℂ (U ⊓ A : Submodule ℂ V) = Module.finrank ℂ U ∧
      (∀ j, v j ∈ U) ∧ ∀ c : Fin J → ℂ, ∑ j, c j • v j ∈ A → c = 0 := by
  have hA0 : ∀ x ∈ A, A.mkQ x = 0 := by
    intro x hx
    have h : x ∈ LinearMap.ker A.mkQ := by
      rw [Submodule.ker_mkQ]
      exact hx
    exact LinearMap.mem_ker.mp h
  have hA1 : ∀ x : V, A.mkQ x = 0 → x ∈ A := by
    intro x hx0
    have h : x ∈ LinearMap.ker A.mkQ := LinearMap.mem_ker.mpr hx0
    rw [Submodule.ker_mkQ] at h
    exact h
  have hk : ∀ x ∈ U, A.mkQ x = 0 → x ∈ (U ⊓ A : Submodule ℂ V) :=
    fun x hx hx0 => Submodule.mem_inf.mpr ⟨hx, hA1 x hx0⟩
  have hz : ∀ x ∈ (U ⊓ A : Submodule ℂ V), A.mkQ x = 0 :=
    fun x hx => hA0 x (Submodule.mem_inf.mp hx).2
  have hfr := finrank_eq_map_add A.mkQ U (U ⊓ A) hk inf_le_left hz
  let b := Module.finBasis ℂ (U.map A.mkQ)
  have hb : ∀ j, ∃ u ∈ U, A.mkQ u = ((b j : U.map A.mkQ) : V ⧸ A) :=
    fun j => Submodule.mem_map.mp (b j).2
  choose u hu1 hu2 using hb
  refine ⟨Module.finrank ℂ (U.map A.mkQ), u, hfr.symm, hu1, ?_⟩
  intro c hc
  have h1 : A.mkQ (∑ j, c j • u j) = 0 := hA0 _ hc
  have h3 : A.mkQ (∑ j, c j • u j) = ∑ j, c j • ((b j : U.map A.mkQ) : V ⧸ A) := by
    rw [map_sum]
    exact Finset.sum_congr rfl (fun j _ => by rw [map_smul, hu2 j])
  have h2 : ∑ j, c j • ((b j : U.map A.mkQ) : V ⧸ A) = 0 := h3.symm.trans h1
  have h5 : (U.map A.mkQ).subtype (∑ j, c j • b j)
      = ∑ j, c j • ((b j : U.map A.mkQ) : V ⧸ A) := by
    rw [map_sum]
    rfl
  have h4 : ∑ j, c j • b j = 0 := by
    apply Subtype.ext
    exact h5.trans h2
  funext j
  exact (Fintype.linearIndependent_iff.mp b.linearIndependent) c h4 j

/-- The arithmetic of the slopes: a strict inequality of slopes contradicts a large `κ`. -/
theorem slope_arith (a E E' R R' c s κ : ℝ) (ha : 0 < a) (hE : 1 ≤ E) (hE'1 : 1 ≤ E')
    (hE's : E' ≤ s) (hc : 0 ≤ c)
    (h1 : E' * κ < a * R' + c)
    (h2 : R' * E + 1 ≤ R * E')
    (h3 : a * (R * s - 1) + c * E * s ≤ E * s * κ) : False := by
  have hs : 0 < s := by linarith
  have hE0 : 0 < E := by linarith
  have hE'0 : 0 ≤ E' := by linarith
  have hEs : 0 < E * s := mul_pos hE0 hs
  have k1 : E * s * (E' * κ) < E * s * (a * R' + c) := mul_lt_mul_of_pos_left h1 hEs
  have k2 : E' * (a * (R * s - 1) + c * E * s) ≤ E' * (E * s * κ) :=
    mul_le_mul_of_nonneg_left h3 hE'0
  have k3 : a * s * (R' * E + 1) ≤ a * s * (R * E') :=
    mul_le_mul_of_nonneg_left h2 (le_of_lt (mul_pos ha hs))
  have k4 : 0 ≤ a * (s - E') := mul_nonneg (le_of_lt ha) (by linarith)
  have k5 : 0 ≤ c * E * s * (E' - 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg hc (le_of_lt hE0)) (le_of_lt hs)) (by linarith)
  linarith

namespace Frame

variable {M : Type} [AddCommGroup M] [Module (Polynomial ℚ) M] {X : Frame M}

namespace Quo

variable {Ns : Submodule (Polynomial ℚ) M} (S : X.Quo Ns)

/-- `e(N'(P))` solutions coming from `F` whose remainders are linearly independent. -/
theorem exists_indep_remainders (hX : X.Ok) (hNW : Ns ≤ X.W) (p : Fin S.r → Polynomial ℚ) :
    ∃ Y : Fin (X.eN (S.NP p)) → (M → ℂ → ℂ), (∀ j, Y j ∈ X.F) ∧
      LinearIndependent ℂ (fun (j : Fin (X.eN (S.NP p))) => fun (z : Disc) =>
        remainder (cvec p) (S.sol (Y j)) (z : ℂ)) := by
  obtain ⟨J, v, hJ, hv, hind⟩ := exists_indep_mod X.Fbar (Asp X.basic X.Q (S.NP p : Set M))
  have hJe : J = X.eN (S.NP p) := by
    unfold Frame.eN
    omega
  subst hJe
  have hlift : ∀ j, ∃ Yj ∈ X.F, evalGen X.Q Yj = v j := fun j => Submodule.mem_map.mp (hv j)
  choose Y hYF hYv using hlift
  have hYsp : ∀ j, Y j ∈ pairSpan X.basic :=
    fun j => ((mem_Rsp X.basic _ (Y j)).mp (hX.hF (hYF j))).1
  refine ⟨Y, hYF, Fintype.linearIndependent_iff.mpr (fun c hc => ?_)⟩
  have hsumF : ∑ j, c j • Y j ∈ X.F :=
    Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (hYF j))
  have hsumT : ∑ j, c j • Y j ∈ Rsp X.basic (X.T : Set M) := hX.hF hsumF
  have hkill : ∀ z ∈ Disc, (∑ j, c j • Y j) (∑ i, p i • S.C i) z = 0 := by
    intro z hz
    have h1 : (∑ j, c j • fun (w : Disc) => remainder (cvec p) (S.sol (Y j)) (w : ℂ))
        (⟨z, hz⟩ : Disc) = 0 := congrFun hc ⟨z, hz⟩
    have h3 : (∑ j, c j • fun (w : Disc) => remainder (cvec p) (S.sol (Y j)) (w : ℂ))
        (⟨z, hz⟩ : Disc) = ∑ j, c j * remainder (cvec p) (S.sol (Y j)) z :=
      Finset.sum_apply _ _ _
    have h2 : (∑ j, c j • Y j) (∑ i, p i • S.C i) z
        = ∑ j, c j * Y j (∑ i, p i • S.C i) z :=
      sum_smul_apply2 c Y _ z
    have h4 : ∑ j, c j * Y j (∑ i, p i • S.C i) z
        = ∑ j, c j * remainder (cvec p) (S.sol (Y j)) z :=
      Finset.sum_congr rfl (fun j _ => by rw [S.remainder_sol (hYsp j) p z])
    exact h2.trans (h4.trans (h3.symm.trans h1))
  have hQP : ∑ j, c j • Y j ∈ S.QP p := (S.mem_QP p _).mpr ⟨hsumT, hkill⟩
  have hRN : ∑ j, c j • Y j ∈ Rsp X.basic (S.NP p : Set M) := (S.Rsp_NP_iff hNW p _).mpr hQP
  have hA : evalGen X.Q (∑ j, c j • Y j) ∈ Asp X.basic X.Q (S.NP p : Set M) :=
    evalGen_mem_Asp X.basic X.Q hRN
  have hev : evalGen X.Q (∑ j, c j • Y j) = ∑ j, c j • v j := by
    rw [map_sum]
    exact Finset.sum_congr rfl (fun j _ => by rw [map_smul, hYv j])
  rw [hev] at hA
  have hc0 := hind c hA
  intro j
  exact congrFun hc0 j

/-- **The zero estimate** in the frame. -/
theorem zero_estimate (hX : X.Ok) (hN : X.IsAdm Ns)
    (hmax : ∀ N', X.IsAdm N' → X.rN N' * X.eN Ns ≤ X.rN Ns * X.eN N')
    (hmin : ∀ N', X.IsAdm N' → X.rN N' * X.eN Ns = X.rN Ns * X.eN N' → X.rN Ns ≤ X.rN N')
    (hD : S.D1) (hNil : X.Nil) (hM : MultiplicityInput) :
    ∃ c1 : ℕ, ∀ (N : ℕ) (p : Fin S.r → Polynomial ℚ), (∀ i, (p i).natDegree ≤ N) → p ≠ 0 →
      ∀ κ : ℝ, (∀ Y ∈ X.F, NilssonGE (Y (∑ i, p i • S.C i)) κ) →
        ((N : ℝ) + 1) * ((S.r : ℝ) * (X.s : ℝ) - 1)
            + ((c1 : ℝ) + 1) * (X.eN Ns : ℝ) * (X.s : ℝ) ≤ (X.eN Ns : ℝ) * (X.s : ℝ) * κ →
        ∀ τ : ℤ, ((N : ℝ) + 1) * (S.r : ℝ) - (τ : ℝ) ≤ (X.eN Ns : ℝ) * κ →
          0 ≤ τ → τ ≤ (N : ℤ) - (c1 : ℤ) → ∀ α : ℂ, α ≠ 0 →
            S.r ≤ rankAt (cmat S.B) X.i0 (cvec p) α (τ + (c1 : ℤ) - 1).toNat := by
  have hNW := IsAdm.le_W X hN
  have hTN := IsAdm.T_le X hN
  obtain ⟨c1, hc1⟩ := hM S.r (cmat S.B) X.i0 (S.regularAtZero hD hNil)
  refine ⟨c1, ?_⟩
  intro N p hdeg hp κ hκ hbig τ hτ hτ0 hτN α hα
  -- the module N'(P) and the dimensions
  have hadm : X.IsAdm (S.NP p) := S.NP_adm hNW hp
  have hrr : rho (cmat S.B) X.i0 (cvec p) + X.rN (S.NP p) = S.r := S.rho_add_rN hN hD p
  have hrN : X.rN Ns = S.r := S.rN_eq hNW hTN hD
  have he1 : 1 ≤ X.eN (S.NP p) := X.one_le_eN hX hadm
  have hes : X.eN (S.NP p) ≤ X.s := X.eN_le _
  have he1s : 1 ≤ X.eN Ns := X.one_le_eN hX hN
  -- the solutions with independent remainders
  obtain ⟨Y, hYF, hYind⟩ := S.exists_indep_remainders hX hNW p
  have hYsp : ∀ j, Y j ∈ pairSpan X.basic :=
    fun j => ((mem_Rsp X.basic _ (Y j)).mp (hX.hF (hYF j))).1
  have hsol : ∀ j, SolvesOn (cmat S.B) X.i0 (S.sol (Y j)) :=
    fun j => S.solvesOn (hX.hF (hYF j))
  have hnil : ∀ j, NilssonGE (remainder (cvec p) (S.sol (Y j))) κ :=
    fun j => (hκ (Y j) (hYF j)).congr (fun z _ => S.remainder_sol (hYsp j) p z)
  have hdeg' : ∀ i, (cvec p i).natDegree ≤ N := by
    intro i
    have h : (cvec p i).natDegree ≤ (p i).natDegree := by
      unfold cvec
      exact Polynomial.natDegree_map_le
    exact h.trans (hdeg i)
  -- Theorem A for these data
  have key : ∀ τ' : ℤ,
      ((N : ℝ) + 1) * ((S.r : ℝ) - (rho (cmat S.B) X.i0 (cvec p) : ℝ)) - (τ' : ℝ)
          ≤ ∑ _j : Fin (X.eN (S.NP p)), κ →
      (-(c1 : ℤ) ≤ τ') ∧
      (0 ≤ τ' → τ' ≤ (N : ℤ) - (c1 : ℤ) → ∀ α' : ℂ, α' ≠ 0 →
        S.r ≤ rankAt (cmat S.B) X.i0 (cvec p) α' (τ' + (c1 : ℤ) - 1).toNat
          + rho (cmat S.B) X.i0 (cvec p)) :=
    hc1 N (cvec p) hdeg' (X.eN (S.NP p)) (fun j => S.sol (Y j)) (fun _ => κ) hsol hYind hnil
  have hsum : ∑ _j : Fin (X.eN (S.NP p)), κ = (X.eN (S.NP p) : ℝ) * κ := by
    simp
  have hcast : (S.r : ℝ) - (rho (cmat S.B) X.i0 (cvec p) : ℝ) = (X.rN (S.NP p) : ℝ) := by
    have h : (rho (cmat S.B) X.i0 (cvec p) : ℝ) + (X.rN (S.NP p) : ℝ) = (S.r : ℝ) := by
      exact_mod_cast hrr
    linarith
  have key2 : ∀ τ' : ℤ,
      ((N : ℝ) + 1) * (X.rN (S.NP p) : ℝ) - (τ' : ℝ) ≤ (X.eN (S.NP p) : ℝ) * κ →
      (-(c1 : ℤ) ≤ τ') ∧
      (0 ≤ τ' → τ' ≤ (N : ℤ) - (c1 : ℤ) → ∀ α' : ℂ, α' ≠ 0 →
        S.r ≤ rankAt (cmat S.B) X.i0 (cvec p) α' (τ' + (c1 : ℤ) - 1).toNat
          + rho (cmat S.B) X.i0 (cvec p)) := by
    intro τ' h
    refine key τ' ?_
    rw [hsum, hcast]
    exact h
  -- Step 1: an upper bound for κ
  have hup : (X.eN (S.NP p) : ℝ) * κ
      < ((N : ℝ) + 1) * (X.rN (S.NP p) : ℝ) + ((c1 : ℝ) + 1) := by
    by_contra hcon
    have hcon' := not_lt.mp hcon
    have h := (key2 (-(c1 : ℤ) - 1) (by push_cast; linarith)).1
    omega
  -- the slopes are equal
  have hslope : X.rN (S.NP p) * X.eN Ns ≤ S.r * X.eN (S.NP p) := by
    have h := hmax (S.NP p) hadm
    rw [hrN] at h
    exact h
  have heq : X.rN (S.NP p) * X.eN Ns = S.r * X.eN (S.NP p) := by
    by_contra hne
    have hlt' : X.rN (S.NP p) * X.eN Ns < S.r * X.eN (S.NP p) := lt_of_le_of_ne hslope hne
    have hlt : X.rN (S.NP p) * X.eN Ns + 1 ≤ S.r * X.eN (S.NP p) := Nat.succ_le_of_lt hlt'
    have hltR : (X.rN (S.NP p) : ℝ) * (X.eN Ns : ℝ) + 1 ≤ (S.r : ℝ) * (X.eN (S.NP p) : ℝ) := by
      exact_mod_cast hlt
    have hE'1 : (1 : ℝ) ≤ (X.eN (S.NP p) : ℝ) := by exact_mod_cast he1
    have hE's : (X.eN (S.NP p) : ℝ) ≤ (X.s : ℝ) := by exact_mod_cast hes
    have hE1 : (1 : ℝ) ≤ (X.eN Ns : ℝ) := by exact_mod_cast he1s
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hc0 : (0 : ℝ) ≤ (c1 : ℝ) := Nat.cast_nonneg c1
    exact slope_arith ((N : ℝ) + 1) (X.eN Ns : ℝ) (X.eN (S.NP p) : ℝ) (S.r : ℝ)
      (X.rN (S.NP p) : ℝ) ((c1 : ℝ) + 1) (X.s : ℝ) κ (by linarith) hE1 hE'1 hE's (by linarith)
      hup hltR hbig
  -- hence r(N') = r, ϱ = 0
  have hr'le : X.rN (S.NP p) ≤ S.r := by omega
  have hmin' : S.r ≤ X.rN (S.NP p) := by
    have h := hmin (S.NP p) hadm (by rw [hrN]; exact heq)
    rw [hrN] at h
    exact h
  have hr' : X.rN (S.NP p) = S.r := le_antisymm hr'le hmin'
  have hrho : rho (cmat S.B) X.i0 (cvec p) = 0 := by omega
  by_cases hr0 : S.r = 0
  · exact le_trans (le_of_eq hr0) (Nat.zero_le _)
  · -- e(N') = e
    have hee : X.eN (S.NP p) = X.eN Ns := by
      rw [hr'] at heq
      exact (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hr0) heq).symm
    -- Step 2
    have h := (key2 τ (by rw [hr', hee]; exact hτ)).2 hτ0 hτN α hα
    omega

end Quo

end Frame

end EFun

end
