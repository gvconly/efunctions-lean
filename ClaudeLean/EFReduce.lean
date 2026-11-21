-- The rank step in the frame.
-- For an admissible module Ns with a basis C_1..C_r modulo T and e = e(Ns):
-- there are series E_{i,j} (i ≤ r, j ≤ e) with coefficient growth, indices I0, an entire function δ
-- with δ(1) ≠ 0, and entire functions α_{j,s}, such that for every Y in F and all polynomials p_i,
--     δ · Y(∑ p_i C_i) = ∑_j (∑_i p_i E_{i,j}) · ∑_s α_{j,s} Y(C_{I0 s})      on the disc.
-- So only the e functions ∑_i p_i E_{i,j} have to vanish to a high order at 0.
import Mathlib
import ClaudeLean.EFCoord
import ClaudeLean.EFRank
import ClaudeLean.EFYfam

set_option linter.deprecated false

noncomputable section

namespace EFun

theorem FRfun_apply' {r θ e : ℕ} (Ψ : Fin r → Fin θ → ℂ → ℂ) (I0 : Fin e → Fin r)
    (B0 : Fin e → Fin θ) (y : Fin r → ℂ → ℂ) (i : Fin r) (z : ℂ) :
    FRfun Ψ I0 B0 y i z
      = ∑ j, Ψ i (B0 j) z * ∑ s, (M0F Ψ I0 B0).adjugate j s z * y (I0 s) z := by
  unfold FRfun
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  show Ψ i (B0 j) z * (∑ s, (M0F Ψ I0 B0).adjugate j s * y (I0 s)) z
    = Ψ i (B0 j) z * ∑ s, (M0F Ψ I0 B0).adjugate j s z * y (I0 s) z
  exact congrArg (fun t => Ψ i (B0 j) z * t)
    (Finset.sum_apply z Finset.univ (fun s => (M0F Ψ I0 B0).adjugate j s * y (I0 s)))

/-- The identity of `rank_reduce`, for a combination `∑ q_i y_i`, with the determinant and the
adjugate of the matrix of functions. -/
theorem reduce_assemble {r θ e : ℕ} (Ψ : Fin r → Fin θ → ℂ → ℂ) (I0 : Fin e → Fin r)
    (B0 : Fin e → Fin θ) (y : Fin r → ℂ → ℂ) (q : Fin r → ℂ) (z : ℂ)
    (h : ∀ i, (Matrix.of fun s j => Ψ (I0 s) (B0 j) z).det * y i z
        = ∑ j, Ψ i (B0 j) z * ((Matrix.of fun s j => Ψ (I0 s) (B0 j) z).adjugate.mulVec
            (fun s => y (I0 s) z)) j) :
    (M0F Ψ I0 B0).det z * ∑ i, q i * y i z
      = ∑ j, (∑ i, q i * Ψ i (B0 j) z)
          * ∑ s, (M0F Ψ I0 B0).adjugate j s z * y (I0 s) z := by
  have h' : ∀ i, (M0F Ψ I0 B0).det z * y i z
      = ∑ j, Ψ i (B0 j) z * ∑ s, (M0F Ψ I0 B0).adjugate j s z * y (I0 s) z := by
    intro i
    have e1 := FLfun_apply Ψ I0 B0 y i z
    have e2 := FRfun_apply Ψ I0 B0 y i z
    have e3 : FLfun Ψ I0 B0 y i z = FRfun Ψ I0 B0 y i z := e1.trans ((h i).trans e2.symm)
    have e4 : FLfun Ψ I0 B0 y i z = (M0F Ψ I0 B0).det z * y i z := rfl
    exact e4.symm.trans (e3.trans (FRfun_apply' Ψ I0 B0 y i z))
  have s1 : (M0F Ψ I0 B0).det z * ∑ i, q i * y i z
      = ∑ i, q i * ((M0F Ψ I0 B0).det z * y i z) :=
    (Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl (fun i _ => mul_left_comm _ _ _))
  have s2 : ∑ i, q i * ((M0F Ψ I0 B0).det z * y i z)
      = ∑ i, ∑ j, q i * Ψ i (B0 j) z * ∑ s, (M0F Ψ I0 B0).adjugate j s z * y (I0 s) z :=
    Finset.sum_congr rfl (fun i _ => by
      rw [h' i]
      exact (Finset.mul_sum _ _ _).trans
        (Finset.sum_congr rfl (fun j _ => (mul_assoc _ _ _).symm)))
  have s3 : ∑ i, ∑ j, q i * Ψ i (B0 j) z * ∑ s, (M0F Ψ I0 B0).adjugate j s z * y (I0 s) z
      = ∑ j, ∑ i, q i * Ψ i (B0 j) z * ∑ s, (M0F Ψ I0 B0).adjugate j s z * y (I0 s) z :=
    Finset.sum_comm
  have s4 : ∑ j, ∑ i, q i * Ψ i (B0 j) z * ∑ s, (M0F Ψ I0 B0).adjugate j s z * y (I0 s) z
      = ∑ j, (∑ i, q i * Ψ i (B0 j) z)
          * ∑ s, (M0F Ψ I0 B0).adjugate j s z * y (I0 s) z :=
    Finset.sum_congr rfl (fun j _ => (Finset.sum_mul _ _ _).symm)
  exact s1.trans (s2.trans (s3.trans s4))

namespace Frame

variable {M : Type} [AddCommGroup M] [Module (Polynomial ℚ) M] (X : Frame M)

/-- **The rank step in a frame**, given coordinates `C0` as in formula (5.1). -/
theorem exists_reduction (hX : X.Ok) {Ns : Submodule (Polynomial ℚ) M} (S : X.Quo Ns)
    (hN : X.IsAdm Ns) {θ : ℕ} (C0 : Fin θ → M)
    (hdual : ∀ w : Fin θ → ℂ, ∃ Y ∈ X.F, ∀ b, Y (C0 b) 1 = w b)
    (hsep : ∀ Y ∈ X.F, (∀ b, Y (C0 b) 1 = 0) → ∀ a ∈ X.W, ∀ z ∈ Disc, Y a z = 0)
    (hcoord : ∀ P ∈ X.W, ∃ e : Fin θ → PowerSeries ℚ, (∀ b, EG (e b)) ∧
      ∀ Y ∈ X.F, ∀ z ∈ Disc, Y P z = ∑ b, efun (e b) z * Y (C0 b) z) :
    ∃ (E : Fin S.r → Fin (X.eN Ns) → PowerSeries ℚ) (I0 : Fin (X.eN Ns) → Fin S.r)
      (δ0 : ℂ → ℂ) (α : Fin (X.eN Ns) → Fin (X.eN Ns) → ℂ → ℂ),
      (∀ i j, EG (E i j)) ∧ Differentiable ℂ δ0 ∧ δ0 1 ≠ 0 ∧
      (∀ j s, Differentiable ℂ (α j s)) ∧
      ∀ Y ∈ X.F, ∀ (p : Fin S.r → Polynomial ℚ), ∀ z ∈ Disc,
        δ0 z * Y (∑ i, p i • S.C i) z
          = ∑ j, (∑ i, Polynomial.eval₂ (algebraMap ℚ ℂ) z (p i) * efun (E i j) z)
              * ∑ s, α j s z * Y (S.C (I0 s)) z := by
  have hNW := IsAdm.le_W X hN
  have hFsp : ∀ Y ∈ X.F, Y ∈ pairSpan X.basic :=
    fun Y hY => ((mem_Rsp X.basic _ Y).mp (hX.hF hY)).1
  have hpair : ∀ Y ∈ X.F, IsPairing X.δ X.i0 Y := fun Y hY => X.isPairing (hFsp Y hY)
  have hdiff : ∀ Y ∈ X.F, ∀ a : M, DifferentiableOn ℂ (Y a) Disc :=
    fun Y hY a z hz => ((hpair Y hY).deriv a z hz).differentiableAt.differentiableWithinAt
  have hcont : ∀ Y ∈ X.F, ∀ a : M, ContinuousAt (Y a) 1 :=
    fun Y hY a => ((hpair Y hY).deriv a 1 one_mem_Disc).continuousAt
  -- the coordinates of the C_i
  choose E0 hE0G hE0 using fun (i : Fin S.r) => hcoord (S.C i) (hNW (S.hC i))
  have hΨ : ∀ (i : Fin S.r) (b : Fin θ), Differentiable ℂ (efun (E0 i b)) :=
    fun i b => differentiable_efun_of_grow (hE0G i b).grow
  -- the dual family
  choose Yd hYdF hYd1 using fun (b' : Fin θ) => hdual (fun b => if b' = b then (1 : ℂ) else 0)
  have hYd1' : ∀ b' b : Fin θ, Yd b' (C0 b) 1 = if b' = b then (1 : ℂ) else 0 :=
    fun b' b => hYd1 b' b
  -- the family Y_j
  obtain ⟨Yj, hYjF, hYind, hYspan⟩ := X.exists_Yfam hX hN
  choose Acol hAcol using fun (b' : Fin θ) => hYspan (Yd b') (hYdF b')
  -- every Y_j is a combination of the dual family on W
  have hexp : ∀ (j : Fin (X.eN Ns)), ∀ a ∈ Ns,
      Yj j a 1 = ∑ b', Yj j (C0 b') 1 * Yd b' a 1 := by
    intro j a ha
    have hZF : Yj j - ∑ b', Yj j (C0 b') 1 • Yd b' ∈ X.F :=
      Submodule.sub_mem _ (hYjF j)
        (Submodule.sum_mem _ (fun b' _ => Submodule.smul_mem _ _ (hYdF b')))
    have hZ0 : ∀ b, (Yj j - ∑ b', Yj j (C0 b') 1 • Yd b') (C0 b) 1 = 0 := by
      intro b
      have s1 : (∑ b', Yj j (C0 b') 1 • Yd b') (C0 b) 1
          = ∑ b', Yj j (C0 b') 1 * Yd b' (C0 b) 1 :=
        sum_smul_apply2 (fun b' => Yj j (C0 b') 1) Yd (C0 b) 1
      have s2 : ∑ b', Yj j (C0 b') 1 * Yd b' (C0 b) 1
          = ∑ b', Yj j (C0 b') 1 * (if b' = b then (1 : ℂ) else 0) :=
        Finset.sum_congr rfl (fun b' _ => by rw [hYd1' b' b])
      have s3 : ∑ b', Yj j (C0 b') 1 * (if b' = b then (1 : ℂ) else 0) = Yj j (C0 b) 1 :=
        sum_delta_right b (fun b' => Yj j (C0 b') 1)
      have s4 : (Yj j - ∑ b', Yj j (C0 b') 1 • Yd b') (C0 b) 1
          = Yj j (C0 b) 1 - (∑ b', Yj j (C0 b') 1 • Yd b') (C0 b) 1 := rfl
      rw [s4, s1.trans (s2.trans s3), sub_self]
    have h2 := hsep (Yj j - ∑ b', Yj j (C0 b') 1 • Yd b') hZF hZ0 a (hNW ha) 1 one_mem_Disc
    have h3 : Yj j a 1 - (∑ b', Yj j (C0 b') 1 • Yd b') a 1 = 0 := h2
    have s5 : (∑ b', Yj j (C0 b') 1 • Yd b') a 1 = ∑ b', Yj j (C0 b') 1 * Yd b' a 1 :=
      sum_smul_apply2 (fun b' => Yj j (C0 b') 1) Yd a 1
    exact (sub_eq_zero.mp h3).trans s5
  -- the three hypotheses of the rank step
  have H1 : ∀ z ∈ Disc, ∀ (i : Fin S.r) (b' : Fin θ),
      ∑ b, Yd b' (C0 b) z * efun (E0 i b) z = ∑ j, Acol b' j * Yj j (S.C i) z := by
    intro z hz i b'
    have h1 : ∑ b, Yd b' (C0 b) z * efun (E0 i b) z = Yd b' (S.C i) z :=
      (Finset.sum_congr rfl (fun b _ => mul_comm _ _)).trans
        (hE0 i (Yd b') (hYdF b') z hz).symm
    exact h1.trans (hAcol b' (S.C i) (S.hC i) z hz)
  have H2 : ∀ c : Fin (X.eN Ns) → ℂ, (∀ b', ∑ j, c j * Acol b' j = 0) → c = 0 := by
    intro c hc
    refine right_inverse_of_indep (fun (a : Ns) (j : Fin (X.eN Ns)) => Yj j (a : M) 1)
      ?_ (fun j b' => Yj j (C0 b') 1) Acol ?_ c hc
    · intro c' hc'
      refine hYind c' (fun a ha => ?_)
      have h : ∑ j, c' j * Yj j a 1 = 0 := hc' ⟨a, ha⟩
      exact (sum_smul_apply2 c' Yj a 1).trans h
    · intro a j
      have h1 : Yj j (a : M) 1 = ∑ b', Yj j (C0 b') 1 * Yd b' (a : M) 1 := hexp j (a : M) a.2
      have h2 : ∑ b', Yj j (C0 b') 1 * Yd b' (a : M) 1
          = ∑ b', Yj j (C0 b') 1 * ∑ j', Acol b' j' * Yj j' (a : M) 1 :=
        Finset.sum_congr rfl (fun b' _ => by rw [hAcol b' (a : M) a.2 1 one_mem_Disc])
      exact h1.trans h2
  have H3 : ∀ c : Fin (X.eN Ns) → ℂ, (∀ i, ∑ j, c j * Yj j (S.C i) 1 = 0) → c = 0 := by
    intro c hc
    refine hYind c (fun a ha => ?_)
    have hRF : ∑ j, c j • Yj j ∈ X.F :=
      Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (hYjF j))
    have hRp : IsPairing X.δ X.i0 (∑ j, c j • Yj j) := hpair _ hRF
    have hRT : ∀ t ∈ (X.T : Set M), (∑ j, c j • Yj j) t 1 = 0 :=
      ((mem_Rsp X.basic (X.T : Set M) (∑ j, c j • Yj j)).mp (hX.hF hRF)).2
    obtain ⟨p, hp⟩ := S.hgen a ha
    have hRC : ∀ i, (∑ j, c j • Yj j) (S.C i) 1 = 0 :=
      fun i => (sum_smul_apply2 c Yj (S.C i) 1).trans (hc i)
    have e1 : a = (a - ∑ i, p i • S.C i) + ∑ i, p i • S.C i := (sub_add_cancel _ _).symm
    have e2 : (∑ j, c j • Yj j) a 1
        = (∑ j, c j • Yj j) ((a - ∑ i, p i • S.C i) + ∑ i, p i • S.C i) 1 :=
      congrArg (fun t => (∑ j, c j • Yj j) t 1) e1
    have e3 : (∑ j, c j • Yj j) (a - ∑ i, p i • S.C i) 1 = 0 :=
      hRT (a - ∑ i, p i • S.C i) hp
    have e4 : (∑ j, c j • Yj j) (∑ i, p i • S.C i) 1 = 0 := by
      rw [hRp.sum_smul p S.C 1]
      exact Finset.sum_eq_zero (fun i _ => by rw [hRC i, mul_zero])
    rw [e2, hRp.add (a - ∑ i, p i • S.C i) (∑ i, p i • S.C i) 1, e3, e4, add_zero]
  obtain ⟨B0, I0, hdet, hred⟩ := rank_reduce (fun i b => efun (E0 i b)) hΨ
    (fun b' b => Yd b' (C0 b)) (fun b' b => hcont (Yd b') (hYdF b') (C0 b))
    (fun b' b => hYd1' b' b)
    (fun i j => Yj j (S.C i)) (fun j b' => Acol b' j) H1 H2 H3
  refine ⟨fun i j => E0 i (B0 j), I0, (M0F (fun i b => efun (E0 i b)) I0 B0).det,
    fun j s => (M0F (fun i b => efun (E0 i b)) I0 B0).adjugate j s,
    fun i j => hE0G i (B0 j), ?_, ?_, ?_, ?_⟩
  · exact (mem_entireSub _).mp
      (det_mem_subring entireSub (M0F (fun i b => efun (E0 i b)) I0 B0)
        (M0F_entire (fun i b => efun (E0 i b)) hΨ I0 B0))
  · intro h0
    exact hdet ((det_fun_apply (M0F (fun i b => efun (E0 i b)) I0 B0) 1).symm.trans h0)
  · intro j s
    exact (mem_entireSub _).mp
      (adjugate_mem_subring entireSub (M0F (fun i b => efun (E0 i b)) I0 B0)
        (M0F_entire (fun i b => efun (E0 i b)) hΨ I0 B0) j s)
  · intro Y hY p z hz
    obtain ⟨a, ha⟩ := hYspan Y hY
    have hyd : ∀ i : Fin S.r, DifferentiableOn ℂ (Y (S.C i)) Disc :=
      fun i => hdiff Y hY (S.C i)
    have hya : ∃ a : Fin (X.eN Ns) → ℂ, ∀ z ∈ Disc, ∀ i : Fin S.r,
        Y (S.C i) z = ∑ j, Yj j (S.C i) z * a j :=
      ⟨a, fun z hz i => (ha (S.C i) (S.hC i) z hz).trans
        (Finset.sum_congr rfl (fun j _ => mul_comm _ _))⟩
    have hr := hred (fun i => Y (S.C i)) hyd hya z hz
    have hsum : Y (∑ i, p i • S.C i) z
        = ∑ i, Polynomial.eval₂ (algebraMap ℚ ℂ) z (p i) * Y (S.C i) z :=
      (hpair Y hY).sum_smul p S.C z
    have hfin := reduce_assemble (fun i b => efun (E0 i b)) I0 B0 (fun i => Y (S.C i))
      (fun i => Polynomial.eval₂ (algebraMap ℚ ℂ) z (p i)) z hr
    exact (congrArg (fun t => (M0F (fun i b => efun (E0 i b)) I0 B0).det z * t) hsum).trans hfin

end Frame

namespace SData

variable {n m : ℕ} (B : SData n m)

/-- **The rank step** for the frame of the construction. -/
theorem exists_reduction (D : ℕ) (hD : 2 ≤ D) (hθ : B.A.Indep) (hc : ∃ i l, B.A.c i l ≠ 0)
    {Ns : Submodule (Polynomial ℚ) (Tup n (m + 1))} (S : (B.A.frame D hD).Quo Ns)
    (hN : (B.A.frame D hD).IsAdm Ns) :
    ∃ (E : Fin S.r → Fin ((B.A.frame D hD).eN Ns) → PowerSeries ℚ)
      (I0 : Fin ((B.A.frame D hD).eN Ns) → Fin S.r) (δ0 : ℂ → ℂ)
      (α : Fin ((B.A.frame D hD).eN Ns) → Fin ((B.A.frame D hD).eN Ns) → ℂ → ℂ),
      (∀ i j, EG (E i j)) ∧ Differentiable ℂ δ0 ∧ δ0 1 ≠ 0 ∧
      (∀ j s, Differentiable ℂ (α j s)) ∧
      ∀ Y ∈ (B.A.frame D hD).F, ∀ (p : Fin S.r → Polynomial ℚ), ∀ z ∈ Disc,
        δ0 z * Y (∑ i, p i • S.C i) z
          = ∑ j, (∑ i, Polynomial.eval₂ (algebraMap ℚ ℂ) z (p i) * efun (E i j) z)
              * ∑ s, α j s z * Y (S.C (I0 s)) z := by
  obtain ⟨θ, C0, _, hdual, hsep, hcoord⟩ := B.exists_coords D hD hc
  exact (B.A.frame D hD).exists_reduction (B.A.frame_ok D hD hθ hc) S hN C0 hdual hsep hcoord

end SData

end EFun

end
