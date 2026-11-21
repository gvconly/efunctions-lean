-- A family of F which is a basis modulo the pairings vanishing on Ns.
--   exists_indep_mod2: vectors of U independent modulo A which generate U modulo A;
--   right_inverse_of_indep: a small lemma of linear algebra;
--   Frame.exists_Yfam: e(Ns) elements Y_j of F, independent modulo the pairings vanishing at 1 on Ns,
--     and such that every Y in F is a combination of the Y_j on Ns (on the disc).
import Mathlib
import ClaudeLean.EFZero

set_option linter.deprecated false

noncomputable section

namespace EFun

/-- Vectors of `U` which form a basis of `U` modulo `A`. -/
theorem exists_indep_mod2 {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (U A : Submodule ℂ V) :
    ∃ (J : ℕ) (v : Fin J → V),
      J + Module.finrank ℂ (U ⊓ A : Submodule ℂ V) = Module.finrank ℂ U ∧
      (∀ j, v j ∈ U) ∧ (∀ c : Fin J → ℂ, ∑ j, c j • v j ∈ A → c = 0) ∧
      ∀ x ∈ U, ∃ a : Fin J → ℂ, x - ∑ j, a j • v j ∈ A := by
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
  refine ⟨Module.finrank ℂ (U.map A.mkQ), u, hfr.symm, hu1, ?_, ?_⟩
  · intro c hc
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
  · intro x hx
    have hmem : A.mkQ x ∈ U.map A.mkQ := Submodule.mem_map_of_mem hx
    have key : ∀ a : Fin (Module.finrank ℂ (U.map A.mkQ)) → ℂ,
        ∑ j, a j • b j = (⟨A.mkQ x, hmem⟩ : U.map A.mkQ) → x - ∑ j, a j • u j ∈ A := by
      intro a ha
      refine hA1 _ ?_
      have h6 : (U.map A.mkQ).subtype (∑ j, a j • b j)
          = ∑ j, a j • ((b j : U.map A.mkQ) : V ⧸ A) := by
        rw [map_sum]
        rfl
      rw [ha] at h6
      have h6' : A.mkQ x = ∑ j, a j • ((b j : U.map A.mkQ) : V ⧸ A) := h6
      have h8 : A.mkQ (∑ j, a j • u j) = ∑ j, a j • ((b j : U.map A.mkQ) : V ⧸ A) := by
        rw [map_sum]
        exact Finset.sum_congr rfl (fun j _ => by rw [map_smul, hu2 j])
      rw [map_sub, h8, ← h6']
      exact sub_self _
    exact ⟨fun j => b.repr (⟨A.mkQ x, hmem⟩ : U.map A.mkQ) j,
      key (fun j => b.repr (⟨A.mkQ x, hmem⟩ : U.map A.mkQ) j)
        (b.sum_repr (⟨A.mkQ x, hmem⟩ : U.map A.mkQ))⟩

/-! ### A lemma of linear algebra -/

theorem sum_swap3 {e θ : ℕ} (w : Fin θ → ℂ) (Ac : Fin θ → Fin e → ℂ) (u : Fin e → ℂ) :
    ∑ j, (∑ b, w b * Ac b j) * u j = ∑ b, w b * ∑ j, Ac b j * u j := by
  have s1 : ∑ j, (∑ b, w b * Ac b j) * u j = ∑ j, ∑ b, w b * (Ac b j * u j) :=
    Finset.sum_congr rfl (fun j _ => by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun b _ => mul_assoc _ _ _))
  have s2 : ∑ j, ∑ b, w b * (Ac b j * u j) = ∑ b, ∑ j, w b * (Ac b j * u j) := Finset.sum_comm
  have s3 : ∑ b, ∑ j, w b * (Ac b j * u j) = ∑ b, w b * ∑ j, Ac b j * u j :=
    Finset.sum_congr rfl (fun b _ => (Finset.mul_sum _ _ _).symm)
  exact s1.trans (s2.trans s3)

theorem sum_delta {e : ℕ} (j : Fin e) (u : Fin e → ℂ) :
    ∑ j', (if j = j' then (1 : ℂ) else 0) * u j' = u j := by
  refine (Finset.sum_eq_single j (fun j' _ hne => ?_)
    (fun h => absurd (Finset.mem_univ j) h)).trans ?_
  · rw [if_neg (Ne.symm hne), zero_mul]
  · rw [if_pos rfl, one_mul]

theorem sum_delta_right {e : ℕ} (j : Fin e) (u : Fin e → ℂ) :
    ∑ j', u j' * (if j' = j then (1 : ℂ) else 0) = u j := by
  refine (Finset.sum_eq_single j (fun j' _ hne => ?_)
    (fun h => absurd (Finset.mem_univ j) h)).trans ?_
  · rw [if_neg hne, mul_zero]
  · rw [if_pos rfl, mul_one]

/-- If the vectors `U x` separate the linear forms, and `U x = w (Ac (U x))` for all `x`, then
`Ac` is injective. -/
theorem right_inverse_of_indep {e θ : ℕ} {ι : Type*} (U : ι → Fin e → ℂ)
    (hU : ∀ c : Fin e → ℂ, (∀ x, ∑ j, c j * U x j = 0) → c = 0)
    (w : Fin e → Fin θ → ℂ) (Ac : Fin θ → Fin e → ℂ)
    (hrel : ∀ x j, U x j = ∑ b, w j b * ∑ j', Ac b j' * U x j')
    (c : Fin e → ℂ) (hc : ∀ b, ∑ j, c j * Ac b j = 0) : c = 0 := by
  have hm : ∀ j j', ∑ b, w j b * Ac b j' = if j = j' then (1 : ℂ) else 0 := by
    intro j
    have hin : ∀ x, ∑ j', ((if j = j' then (1 : ℂ) else 0) - ∑ b, w j b * Ac b j') * U x j'
        = 0 := by
      intro x
      have t1 : ∑ j', ((if j = j' then (1 : ℂ) else 0) - ∑ b, w j b * Ac b j') * U x j'
          = ∑ j', ((if j = j' then (1 : ℂ) else 0) * U x j'
              - (∑ b, w j b * Ac b j') * U x j') :=
        Finset.sum_congr rfl (fun j' _ => sub_mul _ _ _)
      have t2 : ∑ j', (∑ b, w j b * Ac b j') * U x j' = U x j :=
        (sum_swap3 (w j) Ac (U x)).trans (hrel x j).symm
      rw [t1, Finset.sum_sub_distrib, sum_delta j (U x), t2, sub_self]
    have h0 := hU (fun j' => (if j = j' then (1 : ℂ) else 0) - ∑ b, w j b * Ac b j') hin
    intro j'
    have h1 : (if j = j' then (1 : ℂ) else 0) - ∑ b, w j b * Ac b j' = 0 := congrFun h0 j'
    exact (sub_eq_zero.mp h1).symm
  funext j
  have h1 : c j = ∑ j', (if j = j' then (1 : ℂ) else 0) * c j' := (sum_delta j c).symm
  have h2 : ∑ j', (if j = j' then (1 : ℂ) else 0) * c j' = ∑ j', (∑ b, w j b * Ac b j') * c j' :=
    Finset.sum_congr rfl (fun j' _ => by rw [hm j j'])
  have h3 : ∑ b, w j b * ∑ j', Ac b j' * c j' = 0 :=
    Finset.sum_eq_zero (fun b _ => by
      have h4 : ∑ j', Ac b j' * c j' = 0 :=
        (Finset.sum_congr rfl (fun j' _ => mul_comm _ _)).trans (hc b)
      rw [h4, mul_zero])
  exact h1.trans (h2.trans ((sum_swap3 (w j) Ac c).trans h3))

/-! ### The family `Y_j` -/

namespace Frame

variable {M : Type} [AddCommGroup M] [Module (Polynomial ℚ) M] (X : Frame M)

theorem exists_Yfam (hX : X.Ok) {Ns : Submodule (Polynomial ℚ) M} (hN : X.IsAdm Ns) :
    ∃ Yj : Fin (X.eN Ns) → (M → ℂ → ℂ), (∀ j, Yj j ∈ X.F) ∧
      (∀ c : Fin (X.eN Ns) → ℂ, (∀ a ∈ Ns, (∑ j, c j • Yj j) a 1 = 0) → c = 0) ∧
      (∀ Y ∈ X.F, ∃ a : Fin (X.eN Ns) → ℂ, ∀ P ∈ Ns, ∀ z ∈ Disc,
        Y P z = ∑ j, a j * Yj j P z) := by
  have hNW := IsAdm.le_W X hN
  have hNδ := IsAdm.stable X hN
  obtain ⟨J, v, hJ, hv, hind, hspan⟩ :=
    exists_indep_mod2 X.Fbar (Asp X.basic X.Q (Ns : Set M))
  have hJe : J = X.eN Ns := by
    unfold Frame.eN
    omega
  subst hJe
  have hlift : ∀ j, ∃ Yj ∈ X.F, evalGen X.Q Yj = v j := fun j => Submodule.mem_map.mp (hv j)
  choose Y hYF hYv using hlift
  have hFsp : ∀ Y0 ∈ X.F, Y0 ∈ pairSpan X.basic :=
    fun Y0 hY0 => ((mem_Rsp X.basic _ Y0).mp (hX.hF hY0)).1
  have hev : ∀ c : Fin (X.eN Ns) → ℂ, evalGen X.Q (∑ j, c j • Y j) = ∑ j, c j • v j := by
    intro c
    rw [map_sum]
    exact Finset.sum_congr rfl (fun j _ => by rw [map_smul, hYv j])
  have hsumF : ∀ c : Fin (X.eN Ns) → ℂ, ∑ j, c j • Y j ∈ X.F :=
    fun c => Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (hYF j))
  refine ⟨Y, hYF, ?_, ?_⟩
  · intro c hc
    have hR : ∑ j, c j • Y j ∈ Rsp X.basic (Ns : Set M) :=
      (mem_Rsp X.basic _ _).mpr ⟨hFsp _ (hsumF c), hc⟩
    have hA : evalGen X.Q (∑ j, c j • Y j) ∈ Asp X.basic X.Q (Ns : Set M) :=
      evalGen_mem_Asp X.basic X.Q hR
    rw [hev c] at hA
    exact hind c hA
  · intro Y0 hY0
    have hY0bar : evalGen X.Q Y0 ∈ X.Fbar := Submodule.mem_map_of_mem hY0
    obtain ⟨a, ha⟩ := hspan (evalGen X.Q Y0) hY0bar
    refine ⟨a, fun P hP z hz => ?_⟩
    have hd : Y0 - ∑ j, a j • Y j ∈ pairSpan X.basic :=
      Submodule.sub_mem _ (hFsp Y0 hY0) (hFsp _ (hsumF a))
    have hA : evalGen X.Q (Y0 - ∑ j, a j • Y j) ∈ Asp X.basic X.Q (Ns : Set M) := by
      rw [map_sub, hev a]
      exact ha
    have hR : Y0 - ∑ j, a j • Y j ∈ Rsp X.basic (Ns : Set M) :=
      mem_Rsp_of_evalGen_mem X.hb X.Q (fun x hx => hNW hx) hd hA
    have h0 := X.vanish_of_mem_Rsp hNW hNδ hR P hP z hz
    have h1 : Y0 P z - (∑ j, a j • Y j) P z = 0 := h0
    rw [sum_smul_apply2 a Y P z] at h1
    exact sub_eq_zero.mp h1

end Frame

end EFun

end
