-- The system on Ns/T, continued: dimensions.
--   * the values at 1 on the C_i are linear functions L of the values at 1 on the generators Q_a;
--   * under (D1):  dim A(T) = r + dim A(Ns),  hence  r(Ns) = r;
--   * for P = ∑ p_i C_i: the set QP of the pairings (vanishing on T) which kill P on the disc, and
--     the module N'(P) = NP cut out by them; NP is admissible (p ≠ 0), NP ≤ Ns, ℛ(NP) = QP;
--   * the space of the solutions with zero remainder is L(A(NP)), and   ϱ + r(NP) = r.
import Mathlib
import ClaudeLean.EFFrame3

noncomputable section

namespace EFun

namespace Frame

variable {M : Type} [AddCommGroup M] [Module (Polynomial ℚ) M] {X : Frame M}

namespace Quo

variable {Ns : Submodule (Polynomial ℚ) M} (S : X.Quo Ns)

/-- The values at `1` on the `C_i` are linear functions of the values at `1` on the generators. -/
theorem exists_LC (hNW : Ns ≤ X.W) :
    ∃ L : (Fin X.s → ℂ) →ₗ[ℂ] (Fin S.r → ℂ),
      ∀ R ∈ pairSpan X.basic, ∀ i, L (evalGen X.Q R) i = R (S.C i) 1 := by
  have h1 : ∀ i, ∃ c : Fin X.s → Polynomial ℚ, ∑ a, c a • X.Q a = S.C i := by
    intro i
    have hW : S.C i ∈ Submodule.span (Polynomial ℚ) (Set.range X.Q) := hNW (S.hC i)
    exact (Submodule.mem_span_range_iff_exists_fun (Polynomial ℚ)).mp hW
  choose c hc using h1
  refine ⟨Matrix.mulVecLin
    (Matrix.of (fun i a => Polynomial.eval₂ (algebraMap ℚ ℂ) 1 (c i a))), ?_⟩
  intro R hR i
  have h2 : R (S.C i) 1 = ∑ a, Polynomial.eval₂ (algebraMap ℚ ℂ) 1 (c i a) * R (X.Q a) 1 := by
    rw [← hc i]
    exact (X.isPairing hR).sum_smul (c i) X.Q 1
  refine Eq.trans ?_ h2.symm
  rfl

/-- A pairing vanishing on `T` and at `1` on the `C_i` vanishes at `1` on `Ns`. -/
theorem mem_Rsp_Ns {R : M → ℂ → ℂ} (hR : R ∈ Rsp X.basic (X.T : Set M))
    (h0 : ∀ i, R (S.C i) 1 = 0) : R ∈ Rsp X.basic (Ns : Set M) := by
  have hR' := (mem_Rsp X.basic _ R).mp hR
  have hP := X.isPairing hR'.1
  refine (mem_Rsp X.basic _ R).mpr ⟨hR'.1, fun a ha => ?_⟩
  obtain ⟨p, hp⟩ := S.hgen a ha
  have h1 : R (a - ∑ i, p i • S.C i) 1 = 0 := hR'.2 _ hp
  have h2 : R (∑ i, p i • S.C i) 1 = 0 := by
    rw [hP.sum_smul]
    exact Finset.sum_eq_zero (fun i _ => by rw [h0 i, mul_zero])
  have h3 : a = (a - ∑ i, p i • S.C i) + ∑ i, p i • S.C i := by abel
  have h4 : R ((a - ∑ i, p i • S.C i) + ∑ i, p i • S.C i) 1 = 0 := by
    rw [hP.add, h1, h2, add_zero]
  have h5 : R a 1 = R ((a - ∑ i, p i • S.C i) + ∑ i, p i • S.C i) 1 :=
    congrArg (fun x => R x 1) h3
  exact h5.trans h4

theorem LC_ker (L : (Fin X.s → ℂ) →ₗ[ℂ] (Fin S.r → ℂ))
    (hL : ∀ R ∈ pairSpan X.basic, ∀ i, L (evalGen X.Q R) i = R (S.C i) 1)
    {R : M → ℂ → ℂ} (hR : R ∈ Rsp X.basic (X.T : Set M)) (h0 : L (evalGen X.Q R) = 0) :
    R ∈ Rsp X.basic (Ns : Set M) := by
  refine S.mem_Rsp_Ns hR (fun i => ?_)
  have h := hL R ((mem_Rsp X.basic _ R).mp hR).1 i
  have h0' : L (evalGen X.Q R) i = 0 := congrFun h0 i
  exact h.symm.trans h0'

theorem LC_zero (L : (Fin X.s → ℂ) →ₗ[ℂ] (Fin S.r → ℂ))
    (hL : ∀ R ∈ pairSpan X.basic, ∀ i, L (evalGen X.Q R) i = R (S.C i) 1) :
    ∀ x ∈ Asp X.basic X.Q (Ns : Set M), L x = 0 := by
  intro x hx
  obtain ⟨R, hR, rfl⟩ := Submodule.mem_map.mp hx
  have hR' := (mem_Rsp X.basic _ R).mp hR
  funext i
  have h := hL R hR'.1 i
  have h0 : R (S.C i) 1 = 0 := hR'.2 _ (S.hC i)
  exact h.trans h0

/-- Under (D1): `dim A(T) = r + dim A(Ns)`. -/
theorem finrank_AT (hNW : Ns ≤ X.W) (hTN : X.T ≤ Ns) (hD : S.D1) :
    Module.finrank ℂ (Asp X.basic X.Q (X.T : Set M))
      = S.r + Module.finrank ℂ (Asp X.basic X.Q (Ns : Set M)) := by
  obtain ⟨L, hL⟩ := S.exists_LC hNW
  have hmap : (Asp X.basic X.Q (X.T : Set M)).map L = ⊤ := by
    refine eq_top_iff.mpr (fun w _ => ?_)
    obtain ⟨R, hR, hRw⟩ := hD w
    refine Submodule.mem_map.mpr ⟨evalGen X.Q R, evalGen_mem_Asp X.basic X.Q hR, ?_⟩
    funext i
    exact (hL R ((mem_Rsp X.basic _ R).mp hR).1 i).trans (hRw i)
  have hk : ∀ x ∈ Asp X.basic X.Q (X.T : Set M), L x = 0 → x ∈ Asp X.basic X.Q (Ns : Set M) := by
    intro x hx hx0
    obtain ⟨R, hR, rfl⟩ := Submodule.mem_map.mp hx
    exact evalGen_mem_Asp X.basic X.Q (S.LC_ker L hL hR hx0)
  have hsub : (X.T : Set M) ⊆ (Ns : Set M) := fun a ha => hTN ha
  have h := finrank_eq_map_add L (Asp X.basic X.Q (X.T : Set M)) (Asp X.basic X.Q (Ns : Set M))
    hk (Asp_anti X.basic X.Q hsub) (S.LC_zero L hL)
  rw [hmap] at h
  have htop : Module.finrank ℂ (⊤ : Submodule ℂ (Fin S.r → ℂ)) = S.r := by
    simp
  omega

/-- Under (D1): `r(Ns) = r`. -/
theorem rN_eq (hNW : Ns ≤ X.W) (hTN : X.T ≤ Ns) (hD : S.D1) : X.rN Ns = S.r := by
  have h := S.finrank_AT hNW hTN hD
  unfold Frame.rN
  omega

/-- The pairings vanishing on `T` which kill `P = ∑ p_i C_i` on the disc. -/
def QP (p : Fin S.r → Polynomial ℚ) : Set (M → ℂ → ℂ) :=
  {R | R ∈ Rsp X.basic (X.T : Set M) ∧ ∀ z ∈ Disc, R (∑ i, p i • S.C i) z = 0}

theorem mem_QP (p : Fin S.r → Polynomial ℚ) (R : M → ℂ → ℂ) :
    R ∈ S.QP p ↔ R ∈ Rsp X.basic (X.T : Set M) ∧ ∀ z ∈ Disc, R (∑ i, p i • S.C i) z = 0 :=
  Iff.rfl

theorem QP_sub (p : Fin S.r → Polynomial ℚ) : S.QP p ⊆ Rsp X.basic (X.T : Set M) :=
  fun R hR => ((S.mem_QP p R).mp hR).1

/-- `N'(P)`: the module cut out in `W` by the pairings of `QP`. -/
def NP (p : Fin S.r → Polynomial ℚ) : Submodule (Polynomial ℚ) M :=
  X.Nof (S.QP p) (S.QP_sub p)

theorem mem_NP (p : Fin S.r → Polynomial ℚ) (a : M) :
    a ∈ S.NP p ↔ a ∈ X.W ∧ ∀ R ∈ S.QP p, ∀ z ∈ Disc, R a z = 0 :=
  Iff.rfl

theorem NP_le_W (p : Fin S.r → Polynomial ℚ) : S.NP p ≤ X.W :=
  X.Nof_le_W (S.QP p) (S.QP_sub p)

theorem NP_stable (p : Fin S.r → Polynomial ℚ) : ∀ a ∈ S.NP p, X.δ a ∈ S.NP p :=
  X.Nof_stable (S.QP p) (S.QP_sub p)

theorem T_le_NP (p : Fin S.r → Polynomial ℚ) : X.T ≤ S.NP p :=
  X.T_le_Nof (S.QP p) (S.QP_sub p)

theorem P_mem_Ns (p : Fin S.r → Polynomial ℚ) : ∑ i, p i • S.C i ∈ Ns :=
  Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (S.hC i))

theorem P_mem_NP (hNW : Ns ≤ X.W) (p : Fin S.r → Polynomial ℚ) : ∑ i, p i • S.C i ∈ S.NP p :=
  (S.mem_NP p _).mpr
    ⟨hNW (S.P_mem_Ns p), fun R hR z hz => ((S.mem_QP p R).mp hR).2 z hz⟩

/-- `N'(P)` is admissible when `p ≠ 0`. -/
theorem NP_adm (hNW : Ns ≤ X.W) {p : Fin S.r → Polynomial ℚ} (hp : p ≠ 0) : X.IsAdm (S.NP p) :=
  ⟨⟨S.QP p, S.QP_sub p, rfl⟩, fun hle => hp (S.hind p (hle (S.P_mem_NP hNW p)))⟩

/-- `N'(P) ≤ Ns`. -/
theorem NP_le (hN : X.IsAdm Ns) (p : Fin S.r → Polynomial ℚ) : S.NP p ≤ Ns := by
  have hN' : (∃ (𝒬 : Set (M → ℂ → ℂ)) (h𝒬 : 𝒬 ⊆ Rsp X.basic (X.T : Set M)), Ns = X.Nof 𝒬 h𝒬)
      ∧ ¬ Ns ≤ X.T := hN
  obtain ⟨⟨𝒬, h𝒬, hEq⟩, _⟩ := hN'
  intro a ha
  obtain ⟨ha1, ha2⟩ := (S.mem_NP p a).mp ha
  have hP : ∑ i, p i • S.C i ∈ X.Nof 𝒬 h𝒬 := by
    rw [← hEq]
    exact S.P_mem_Ns p
  have hP2 := ((mem_annSub X.hb X.W 𝒬 _ _).mp hP).2
  have ha3 : a ∈ X.Nof 𝒬 h𝒬 :=
    (mem_annSub X.hb X.W 𝒬 _ a).mpr
      ⟨ha1, fun R hR => ha2 R ((S.mem_QP p R).mpr ⟨h𝒬 hR, hP2 R hR⟩)⟩
  rw [hEq]
  exact ha3

/-- `ℛ(N'(P)) = QP`. -/
theorem Rsp_NP_iff (hNW : Ns ≤ X.W) (p : Fin S.r → Polynomial ℚ) (R : M → ℂ → ℂ) :
    R ∈ Rsp X.basic (S.NP p : Set M) ↔ R ∈ S.QP p := by
  constructor
  · intro hR
    have hsub : (X.T : Set M) ⊆ (S.NP p : Set M) := fun a ha => S.T_le_NP p ha
    have hRT : R ∈ Rsp X.basic (X.T : Set M) := Rsp_anti X.basic hsub hR
    refine (S.mem_QP p R).mpr ⟨hRT, fun z hz => ?_⟩
    exact X.vanish_of_mem_Rsp (S.NP_le_W p) (S.NP_stable p) hR _ (S.P_mem_NP hNW p) z hz
  · intro hR
    have hQ := (S.mem_QP p R).mp hR
    refine (mem_Rsp X.basic _ R).mpr ⟨((mem_Rsp X.basic _ R).mp hQ.1).1, fun a ha => ?_⟩
    exact ((S.mem_NP p a).mp ha).2 R hR 1 one_mem_Disc

/-- The space of the values at `1` of the solutions with zero remainder is `L(A(N'(P)))`. -/
theorem zeroRem_eq (hNW : Ns ≤ X.W) (hD : S.D1) (p : Fin S.r → Polynomial ℚ)
    (L : (Fin X.s → ℂ) →ₗ[ℂ] (Fin S.r → ℂ))
    (hL : ∀ R ∈ pairSpan X.basic, ∀ i, L (evalGen X.Q R) i = R (S.C i) 1) :
    zeroRemainderSpace (cmat S.B) X.i0 (cvec p)
      = (Asp X.basic X.Q (S.NP p : Set M)).map L := by
  apply le_antisymm
  · unfold zeroRemainderSpace
    refine Submodule.span_le.mpr ?_
    rintro v ⟨Y, hY, rfl, hrem⟩
    show Y 1 ∈ (Asp X.basic X.Q (S.NP p : Set M)).map L
    obtain ⟨R, hR, hYR⟩ := S.exists_pairing hD Y hY
    have hRsp := ((mem_Rsp X.basic _ R).mp hR).1
    have h0 := S.kills_of_zero_remainder hRsp p hYR hrem
    have hRN : R ∈ Rsp X.basic (S.NP p : Set M) :=
      (S.Rsp_NP_iff hNW p R).mpr ((S.mem_QP p R).mpr ⟨hR, h0⟩)
    refine Submodule.mem_map.mpr ⟨evalGen X.Q R, evalGen_mem_Asp X.basic X.Q hRN, ?_⟩
    funext i
    exact (hL R hRsp i).trans (hYR 1 one_mem_Disc i).symm
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    obtain ⟨R, hR, rfl⟩ := Submodule.mem_map.mp hy
    have hQ := (S.mem_QP p R).mp ((S.Rsp_NP_iff hNW p R).mp hR)
    have hRsp := ((mem_Rsp X.basic _ R).mp hQ.1).1
    have hval : S.sol R 1 = L (evalGen X.Q R) := by
      funext i
      exact (hL R hRsp i).symm
    have hrem : ∀ z ∈ Disc, remainder (cvec p) (S.sol R) z = 0 := by
      intro z hz
      rw [S.remainder_sol hRsp p z]
      exact hQ.2 z hz
    unfold zeroRemainderSpace
    exact Submodule.subset_span ⟨S.sol R, S.solvesOn hQ.1, hval, hrem⟩

/-- Under (D1): `dim A(N'(P)) = ϱ + dim A(Ns)`. -/
theorem finrank_ANP (hN : X.IsAdm Ns) (hD : S.D1) (p : Fin S.r → Polynomial ℚ) :
    Module.finrank ℂ (Asp X.basic X.Q (S.NP p : Set M))
      = rho (cmat S.B) X.i0 (cvec p) + Module.finrank ℂ (Asp X.basic X.Q (Ns : Set M)) := by
  have hNW := IsAdm.le_W X hN
  obtain ⟨L, hL⟩ := S.exists_LC hNW
  have hsubT : (X.T : Set M) ⊆ (S.NP p : Set M) := fun a ha => S.T_le_NP p ha
  have hsubN : (S.NP p : Set M) ⊆ (Ns : Set M) := fun a ha => S.NP_le hN p ha
  have hk : ∀ x ∈ Asp X.basic X.Q (S.NP p : Set M), L x = 0 →
      x ∈ Asp X.basic X.Q (Ns : Set M) := by
    intro x hx hx0
    obtain ⟨R, hR, rfl⟩ := Submodule.mem_map.mp hx
    have hRT : R ∈ Rsp X.basic (X.T : Set M) := Rsp_anti X.basic hsubT hR
    exact evalGen_mem_Asp X.basic X.Q (S.LC_ker L hL hRT hx0)
  have h := finrank_eq_map_add L (Asp X.basic X.Q (S.NP p : Set M))
    (Asp X.basic X.Q (Ns : Set M)) hk (Asp_anti X.basic X.Q hsubN) (S.LC_zero L hL)
  rw [← S.zeroRem_eq hNW hD p L hL] at h
  unfold rho
  exact h

/-- Under (D1): `ϱ + r(N'(P)) = r`. -/
theorem rho_add_rN (hN : X.IsAdm Ns) (hD : S.D1) (p : Fin S.r → Polynomial ℚ) :
    rho (cmat S.B) X.i0 (cvec p) + X.rN (S.NP p) = S.r := by
  have h1 := S.finrank_AT (IsAdm.le_W X hN) (IsAdm.T_le X hN) hD
  have h2 := S.finrank_ANP hN hD p
  have hsubT : (X.T : Set M) ⊆ (S.NP p : Set M) := fun a ha => S.T_le_NP p ha
  have h3 : Module.finrank ℂ (Asp X.basic X.Q (S.NP p : Set M))
      ≤ Module.finrank ℂ (Asp X.basic X.Q (X.T : Set M)) :=
    finrank_Asp_le X.basic X.Q hsubT
  unfold Frame.rN
  omega

end Quo

end Frame

end EFun

end
