-- The system on N/T for an admissible module N of the frame:
--   a basis C_1..C_r of N modulo T, the matrix B of δ in it, the solutions (R(C_i))_i given by the
--   pairings R vanishing on T; and, under the hypotheses (D1) "every initial value comes from a
--   pairing" and (Nil) "pairings give Nilsson functions":  0 is at worst a regular singularity,
--   every solution comes from a pairing, and a criterion for ϱ = 0.
import Mathlib
import ClaudeLean.EFFrame2
import ClaudeLean.EFBasis

noncomputable section

namespace EFun

/-- Rank–nullity for the restriction of a linear map to a subspace. -/
theorem finrank_eq_map_add {V V' : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup V'] [Module ℂ V'] (L : V →ₗ[ℂ] V') (S₁ S₂ : Submodule ℂ V)
    (hk : ∀ x ∈ S₁, L x = 0 → x ∈ S₂) (hle : S₂ ≤ S₁) (hz : ∀ x ∈ S₂, L x = 0) :
    Module.finrank ℂ S₁ = Module.finrank ℂ (S₁.map L) + Module.finrank ℂ S₂ := by
  have hrange : LinearMap.range (L.comp S₁.subtype) = S₁.map L := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hrn := LinearMap.finrank_range_add_finrank_ker (L.comp S₁.subtype)
  let j : LinearMap.ker (L.comp S₁.subtype) →ₗ[ℂ] S₂ :=
    LinearMap.codRestrict S₂ (S₁.subtype.comp (LinearMap.ker (L.comp S₁.subtype)).subtype)
      (fun x => hk x.1.1 x.1.2 (LinearMap.mem_ker.mp x.2))
  have hj : Function.Injective j := by
    intro x y hxy
    have h1 : ((x : S₁) : V) = ((y : S₁) : V) := congrArg (fun t : S₂ => (t : V)) hxy
    exact Subtype.ext (Subtype.ext h1)
  have hs : Function.Surjective j := by
    intro y
    have hy1 : (y : V) ∈ S₁ := hle y.2
    have hy0 : (L.comp S₁.subtype) ⟨(y : V), hy1⟩ = 0 := hz y.1 y.2
    exact ⟨⟨⟨(y : V), hy1⟩, LinearMap.mem_ker.mpr hy0⟩, Subtype.ext rfl⟩
  have he := (LinearEquiv.ofBijective j ⟨hj, hs⟩).finrank_eq
  rw [hrange] at hrn
  omega

/-- A linear combination of functions of two arguments, applied. -/
theorem sum_smul_apply2 {A : Type*} {J : ℕ} (c : Fin J → ℂ) (Y : Fin J → A → ℂ → ℂ) (a : A)
    (z : ℂ) : (∑ j, c j • Y j) a z = ∑ j, c j * Y j a z := by
  exact (congrFun (Finset.sum_apply a Finset.univ (fun j => c j • Y j)) z).trans
    (Finset.sum_apply z Finset.univ (fun j => (c j • Y j) a))

namespace Frame

variable {M : Type} [AddCommGroup M] [Module (Polynomial ℚ) M] (X : Frame M)

/-- A basis of `Ns` modulo `T`, with the matrix of `δ`: the system on `Ns/T`. -/
structure Quo (Ns : Submodule (Polynomial ℚ) M) where
  r : ℕ
  C : Fin r → M
  hC : ∀ i, C i ∈ Ns
  hgen : ∀ a ∈ Ns, ∃ p : Fin r → Polynomial ℚ, a - ∑ i, p i • C i ∈ X.T
  hind : ∀ p : Fin r → Polynomial ℚ, ∑ i, p i • C i ∈ X.T → p = 0
  B : Matrix (Fin r) (Fin r) (Polynomial ℚ)
  hB : ∀ i, X.δ (C i) - ∑ j, B i j • C j ∈ X.T

theorem exists_quo {Ns : Submodule (Polynomial ℚ) M} (hN : X.IsAdm Ns) : Nonempty (X.Quo Ns) := by
  have hNW := IsAdm.le_W X hN
  obtain ⟨r, C, hC, hgen, hind⟩ := exists_basis_mod X.T Ns (X.fg_of_le_W hNW)
    (fun p a hp ha hpa => annSub_saturated X.hb X.W X.𝒬T X.h𝒬T hp (hNW ha) hpa)
  choose B hB using fun i => hgen (X.δ (C i)) (IsAdm.stable X hN (C i) (hC i))
  exact ⟨⟨r, C, hC, hgen, hind, Matrix.of B, fun i => hB i⟩⟩

/-- Pairings give Nilsson functions. -/
def Nil : Prop := ∀ R ∈ pairSpan X.basic, ∀ a : M, ∃ κ : ℝ, NilssonGE (R a) κ

namespace Quo

variable {X}
variable {Ns : Submodule (Polynomial ℚ) M} (S : X.Quo Ns)

/-- The vector `(R(C_i))_i`. -/
def sol (R : M → ℂ → ℂ) : ℂ → Fin S.r → ℂ := fun z i => R (S.C i) z

theorem solvesOn {R : M → ℂ → ℂ} (hR : R ∈ Rsp X.basic (X.T : Set M)) :
    SolvesOn (cmat S.B) X.i0 (S.sol R) :=
  (X.isPairing ((mem_Rsp X.basic _ R).mp hR).1).solvesOn_quotient X.T
    (X.vanish_of_mem_Rsp X.T_le_W X.T_stable hR) S.C S.B S.hB

theorem remainder_sol {R : M → ℂ → ℂ} (hR : R ∈ pairSpan X.basic) (p : Fin S.r → Polynomial ℚ)
    (z : ℂ) : remainder (cvec p) (S.sol R) z = R (∑ i, p i • S.C i) z :=
  (X.isPairing hR).remainder_eq S.C p z

/-- If a solution `Y` is given by the pairing `R` and has zero remainder, then `R` kills
`P = ∑ p_i C_i` on the disc. -/
theorem kills_of_zero_remainder {R : M → ℂ → ℂ} (hR : R ∈ pairSpan X.basic)
    (p : Fin S.r → Polynomial ℚ) {Y : ℂ → Fin S.r → ℂ}
    (hYR : ∀ z ∈ Disc, ∀ i, Y z i = R (S.C i) z)
    (hrem : ∀ z ∈ Disc, remainder (cvec p) Y z = 0) :
    ∀ z ∈ Disc, R (∑ i, p i • S.C i) z = 0 := by
  intro z hz
  have e : remainder (cvec p) (S.sol R) z = remainder (cvec p) Y z := by
    unfold remainder
    refine Finset.sum_congr rfl (fun i _ => ?_)
    show (cvec p i).eval z * R (S.C i) z = (cvec p i).eval z * Y z i
    rw [hYR z hz i]
  rw [← S.remainder_sol hR p z, e]
  exact hrem z hz

/-- (D1): every initial value of the system on `Ns/T` comes from a pairing vanishing on `T`. -/
def D1 : Prop :=
  ∀ w : Fin S.r → ℂ, ∃ R ∈ Rsp X.basic (X.T : Set M), ∀ i, R (S.C i) 1 = w i

theorem exists_fundamental (hD : S.D1) :
    ∃ Rj : Fin S.r → M → ℂ → ℂ, (∀ j, Rj j ∈ Rsp X.basic (X.T : Set M)) ∧
      ∀ j i, Rj j (S.C i) 1 = if i = j then 1 else 0 := by
  choose Rj h1 h2 using fun j : Fin S.r => hD (fun i => if i = j then 1 else 0)
  exact ⟨Rj, h1, fun j i => h2 j i⟩

/-- `0` is at worst a regular singularity of the system on `Ns/T`. -/
theorem regularAtZero (hD : S.D1) (hNil : X.Nil) : RegularAtZero (cmat S.B) X.i0 := by
  obtain ⟨Rj, h1, h2⟩ := S.exists_fundamental hD
  have hU1 : (fun z => Matrix.of (fun i j => Rj j (S.C i) z)) 1
      = (1 : Matrix (Fin S.r) (Fin S.r) ℂ) := by
    refine Matrix.ext (fun i j => ?_)
    show Rj j (S.C i) 1 = (1 : Matrix (Fin S.r) (Fin S.r) ℂ) i j
    rw [Matrix.one_apply]
    exact h2 j i
  have hUs : ∀ j, SolvesOn (cmat S.B) X.i0
      (fun z i => (fun z => Matrix.of (fun i j => Rj j (S.C i) z)) z i j) :=
    fun j => S.solvesOn (h1 j)
  have hUn : ∀ i j, ∃ κ : ℝ,
      NilssonGE (fun z => (fun z => Matrix.of (fun i j => Rj j (S.C i) z)) z i j) κ :=
    fun i j => hNil (Rj j) ((mem_Rsp X.basic _ (Rj j)).mp (h1 j)).1 (S.C i)
  exact regularAtZero_of_fundamental (cmat S.B) X.i0
    (fun z => Matrix.of (fun i j => Rj j (S.C i) z)) hU1 hUs hUn

/-- Every solution of the system on `Ns/T` comes from a pairing vanishing on `T`. -/
theorem exists_pairing (hD : S.D1) (Y : ℂ → Fin S.r → ℂ) (hY : SolvesOn (cmat S.B) X.i0 Y) :
    ∃ R ∈ Rsp X.basic (X.T : Set M), ∀ z ∈ Disc, ∀ i, Y z i = R (S.C i) z := by
  obtain ⟨Rj, h1, h2⟩ := S.exists_fundamental hD
  have hU1 : (fun z => Matrix.of (fun i j => Rj j (S.C i) z)) 1
      = (1 : Matrix (Fin S.r) (Fin S.r) ℂ) := by
    refine Matrix.ext (fun i j => ?_)
    show Rj j (S.C i) 1 = (1 : Matrix (Fin S.r) (Fin S.r) ℂ) i j
    rw [Matrix.one_apply]
    exact h2 j i
  have hUs : ∀ j, SolvesOn (cmat S.B) X.i0
      (fun z i => (fun z => Matrix.of (fun i j => Rj j (S.C i) z)) z i j) :=
    fun j => S.solvesOn (h1 j)
  refine ⟨∑ j, Y 1 j • Rj j,
    Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (h1 j)), ?_⟩
  intro z hz i
  have h := eq_mulVec_of_fundamental (cmat S.B) X.i0
    (fun z => Matrix.of (fun i j => Rj j (S.C i) z)) hU1 hUs Y hY hz
  have h3 : Y z i = ∑ j, Rj j (S.C i) z * Y 1 j :=
    (congrFun h i).trans (mulVec_apply_sum _ _ _)
  have h5 : (∑ j, Y 1 j • Rj j) (S.C i) z = ∑ j, Y 1 j * Rj j (S.C i) z :=
    sum_smul_apply2 (fun j => Y 1 j) Rj (S.C i) z
  have h6 : ∑ j, Rj j (S.C i) z * Y 1 j = ∑ j, Y 1 j * Rj j (S.C i) z :=
    Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  exact h3.trans (h6.trans h5.symm)

/-- A criterion for `ϱ = 0`: the pairings (vanishing on `T`) which kill `P = ∑ p_i C_i` on the
disc have zero initial values on the `C_i`. -/
theorem rho_eq_zero (hD : S.D1) (p : Fin S.r → Polynomial ℚ)
    (h : ∀ R ∈ Rsp X.basic (X.T : Set M),
      (∀ z ∈ Disc, R (∑ i, p i • S.C i) z = 0) → ∀ i, R (S.C i) 1 = 0) :
    rho (cmat S.B) X.i0 (cvec p) = 0 := by
  have hbot : zeroRemainderSpace (cmat S.B) X.i0 (cvec p) = ⊥ := by
    unfold zeroRemainderSpace
    refine Submodule.span_eq_bot.mpr ?_
    rintro v ⟨Y, hY, rfl, hrem⟩
    obtain ⟨R, hR, hYR⟩ := S.exists_pairing hD Y hY
    have hRsp := ((mem_Rsp X.basic _ R).mp hR).1
    have h0 := S.kills_of_zero_remainder hRsp p hYR hrem
    funext i
    exact (hYR 1 one_mem_Disc i).trans (h R hR h0 i)
  unfold rho
  rw [hbot]
  exact finrank_bot ℂ _

end Quo

end Frame

end EFun

end
