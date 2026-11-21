-- The rank step (Lemma 5.1 of the note), in an abstract form.
--   Ψ (r × θ, entire functions), Λ (θ × θ, Λ(1) = 1), G1 (r × e), A (e × θ, constants) with
--       Λ(z) Ψ_i(z) = ᵗA G1_i(z)   on the disc,   rank A = e,   rank G1(1) = e.
--   Then there are columns B0 and rows I0 (e of each) with δ := det Ψ_{I0,B0} nonzero at 1, and
--       δ(z) y(z) = Ψ_{·,B0}(z) · adj(Ψ_{I0,B0}(z)) · y_{I0}(z)      on the disc
--   for every vector y(z) = G1(z) a (a constant) of functions differentiable on the disc.
import Mathlib
import ClaudeLean.EFMatFun
import ClaudeLean.EFLin

set_option linter.deprecated false

noncomputable section

namespace EFun

/-! ### A nonzero maximal minor -/

theorem exists_minor {K : Type*} [Field K] {e θ : ℕ} (A : Fin e → Fin θ → K)
    (h : ∀ c : Fin e → K, (∀ b, ∑ j, c j * A j b = 0) → c = 0) :
    ∃ B0 : Fin e → Fin θ, (Matrix.of fun j j' => A j (B0 j')).det ≠ 0 := by
  classical
  have htop : Submodule.span K (Set.range (fun b : Fin θ => fun j : Fin e => A j b)) = ⊤ := by
    refine Submodule.eq_top_iff'.mpr (fun y => mem_of_perp_perp _ y (fun x hx => ?_))
    have hx0 : x = 0 := h x (fun b => by
      have h1 : ∑ a, (fun j : Fin e => A j b) a * x a = 0 :=
        hx (fun j => A j b) (Submodule.subset_span (Set.mem_range_self b))
      exact (Finset.sum_congr rfl (fun j _ => mul_comm _ _)).trans h1)
    rw [hx0]
    simp
  obtain ⟨f, hf1, _, hf3⟩ := Submodule.exists_fun_fin_finrank_span_eq K
    (Set.range (fun b : Fin θ => fun j : Fin e => A j b))
  have hd : Module.finrank K
      (Submodule.span K (Set.range (fun b : Fin θ => fun j : Fin e => A j b))) = e := by
    rw [htop, finrank_top, Module.finrank_fin_fun]
  have hf1' : ∀ i, ∃ b : Fin θ, (fun j : Fin e => A j b) = f i := hf1
  choose b hb using hf1'
  refine ⟨fun j => b (Fin.cast hd.symm j), fun hdet => ?_⟩
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hli : LinearIndependent K (f ∘ Fin.cast hd.symm) :=
    hf3.comp _ (Fin.cast_injective _)
  have hsum : ∑ j', v j' • (f ∘ Fin.cast hd.symm) j' = 0 := by
    funext j
    have h2 : (Matrix.of fun j j' => A j (b (Fin.cast hd.symm j'))).mulVec v j = 0 :=
      congrFun hv j
    rw [Finset.sum_apply]
    refine Eq.trans ?_ h2
    show ∑ j', v j' * f (Fin.cast hd.symm j') j
      = ∑ j', A j (b (Fin.cast hd.symm j')) * v j'
    refine Finset.sum_congr rfl (fun j' _ => ?_)
    have h3 : A j (b (Fin.cast hd.symm j')) = f (Fin.cast hd.symm j') j :=
      congrFun (hb (Fin.cast hd.symm j')) j
    rw [h3]
    exact mul_comm _ _
  exact hv0 (funext (fun j' => Fintype.linearIndependent_iff.mp hli v hsum j'))

/-! ### Pointwise linear algebra -/

/-- If `L ψ = ᵗA g` then `det L · ψ = adj(L) ᵗA g`. -/
theorem adj_solve {θ e : ℕ} (L : Matrix (Fin θ) (Fin θ) ℂ) (ψ : Fin θ → ℂ) (A : Fin e → Fin θ → ℂ)
    (g : Fin e → ℂ) (h : ∀ b', ∑ b, L b' b * ψ b = ∑ j, A j b' * g j) (b : Fin θ) :
    L.det * ψ b = ∑ j, g j * ∑ b', L.adjugate b b' * A j b' := by
  have h' : L.mulVec ψ = fun b' => ∑ j, A j b' * g j := funext h
  have e1 : L.adjugate.mulVec (L.mulVec ψ) = L.det • ψ := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [h'] at e1
  have e2 : ∑ b', L.adjugate b b' * ∑ j, A j b' * g j = L.det * ψ b := congrFun e1 b
  have s1 : ∑ b', L.adjugate b b' * ∑ j, A j b' * g j
      = ∑ b', ∑ j, g j * (L.adjugate b b' * A j b') :=
    Finset.sum_congr rfl (fun b' _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring))
  have s2 : ∑ b', ∑ j, g j * (L.adjugate b b' * A j b')
      = ∑ j, ∑ b', g j * (L.adjugate b b' * A j b') := Finset.sum_comm
  have s3 : ∑ j, ∑ b', g j * (L.adjugate b b' * A j b')
      = ∑ j, g j * ∑ b', L.adjugate b b' * A j b' :=
    Finset.sum_congr rfl (fun j _ => (Finset.mul_sum _ _ _).symm)
  exact e2.symm.trans (s1.trans (s2.trans s3))

/-- If `d · P0 = G hm` with `hm` invertible, every vector `G a` is of the form `P0 g`. -/
theorem exists_g {r e : ℕ} (P0 G : Fin r → Fin e → ℂ) (hm : Matrix (Fin e) (Fin e) ℂ) (d : ℂ)
    (hdet : hm.det ≠ 0) (hs : ∀ i j', d * P0 i j' = ∑ j, G i j * hm j j') (a : Fin e → ℂ)
    (y : Fin r → ℂ) (hy : ∀ i, y i = ∑ j, G i j * a j) :
    ∃ g : Fin e → ℂ, ∀ i, y i = ∑ j', P0 i j' * g j' := by
  obtain ⟨w, hw⟩ : ∃ w : Fin e → ℂ, hm.mulVec w = hm.det • a :=
    ⟨hm.adjugate.mulVec a, by
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]⟩
  have h1 : ∀ i, ∑ j', (d * P0 i j') * w j' = hm.det * y i := by
    intro i
    have e1 : ∑ j', (d * P0 i j') * w j' = ∑ j', ∑ j, G i j * (hm j j' * w j') :=
      Finset.sum_congr rfl (fun j' _ => by
        rw [hs i j', Finset.sum_mul]
        exact Finset.sum_congr rfl (fun j _ => mul_assoc _ _ _))
    have e2 : ∑ j', ∑ j, G i j * (hm j j' * w j') = ∑ j, ∑ j', G i j * (hm j j' * w j') :=
      Finset.sum_comm
    have e3 : ∑ j, ∑ j', G i j * (hm j j' * w j') = ∑ j, G i j * (hm.det * a j) :=
      Finset.sum_congr rfl (fun j _ => by
        have h4 : ∑ j', hm j j' * w j' = hm.det * a j := congrFun hw j
        rw [← Finset.mul_sum, h4])
    have e4 : ∑ j, G i j * (hm.det * a j) = hm.det * y i := by
      rw [hy i, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    exact e1.trans (e2.trans (e3.trans e4))
  refine ⟨fun j' => (hm.det)⁻¹ * (d * w j'), fun i => ?_⟩
  have e5 : ∑ j', P0 i j' * ((hm.det)⁻¹ * (d * w j'))
      = (hm.det)⁻¹ * ∑ j', (d * P0 i j') * w j' := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j' _ => by ring)
  have e6 : (hm.det)⁻¹ * ∑ j', (d * P0 i j') * w j' = y i := by
    rw [h1 i, ← mul_assoc, inv_mul_cancel₀ hdet, one_mul]
  exact (e5.trans e6).symm

/-- Cramer: if `y = P0 g`, then `det(M0) y = P0 adj(M0) y_{I0}`, `M0 = P0_{I0}`. -/
theorem cramer_span {r e : ℕ} (P0 : Fin r → Fin e → ℂ) (I0 : Fin e → Fin r) (y : Fin r → ℂ)
    (g : Fin e → ℂ) (hy : ∀ i, y i = ∑ j, P0 i j * g j) (i : Fin r) :
    (Matrix.of fun s j => P0 (I0 s) j).det * y i
      = ∑ j, P0 i j
          * ((Matrix.of fun s j => P0 (I0 s) j).adjugate.mulVec (fun s => y (I0 s))) j := by
  have hyI : (fun s => y (I0 s)) = (Matrix.of fun s j => P0 (I0 s) j).mulVec g :=
    funext (fun s => hy (I0 s))
  have e1 : (Matrix.of fun s j => P0 (I0 s) j).adjugate.mulVec (fun s => y (I0 s))
      = (Matrix.of fun s j => P0 (I0 s) j).det • g := by
    rw [hyI, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [e1, hy i, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by
    show (Matrix.of fun s j => P0 (I0 s) j).det * (P0 i j * g j)
      = P0 i j * ((Matrix.of fun s j => P0 (I0 s) j).det * g j)
    ring)

/-! ### The matrices of the rank step -/

/-- `Λ` as a matrix of functions. -/
def LamF {θ : ℕ} (Λ : Fin θ → Fin θ → ℂ → ℂ) : Matrix (Fin θ) (Fin θ) (ℂ → ℂ) :=
  Matrix.of fun b' b => Λ b' b

/-- `h(z) = (adj(Λ(z)) ᵗA)_{B0}`. -/
def hMat {θ e : ℕ} (Λ : Fin θ → Fin θ → ℂ → ℂ) (A : Fin e → Fin θ → ℂ) (B0 : Fin e → Fin θ)
    (z : ℂ) : Matrix (Fin e) (Fin e) ℂ :=
  Matrix.of fun j j' => ∑ b', (Matrix.of fun b' b => Λ b' b z).adjugate (B0 j') b' * A j b'

/-- `h` as a matrix of functions. -/
def hMatF {θ e : ℕ} (Λ : Fin θ → Fin θ → ℂ → ℂ) (A : Fin e → Fin θ → ℂ) (B0 : Fin e → Fin θ) :
    Matrix (Fin e) (Fin e) (ℂ → ℂ) :=
  Matrix.of fun j j' => ∑ b', (LamF Λ).adjugate (B0 j') b' * fun _ : ℂ => A j b'

theorem lam_one {θ : ℕ} (Λ : Fin θ → Fin θ → ℂ → ℂ)
    (hΛ1 : ∀ b' b, Λ b' b 1 = if b' = b then 1 else 0) :
    (Matrix.of fun b' b => Λ b' b 1 : Matrix (Fin θ) (Fin θ) ℂ) = 1 := by
  ext b' b
  show Λ b' b 1 = (1 : Matrix (Fin θ) (Fin θ) ℂ) b' b
  rw [Matrix.one_apply]
  exact hΛ1 b' b

theorem hMat_one {θ e : ℕ} (Λ : Fin θ → Fin θ → ℂ → ℂ) (A : Fin e → Fin θ → ℂ)
    (B0 : Fin e → Fin θ) (hΛ1 : ∀ b' b, Λ b' b 1 = if b' = b then 1 else 0) :
    hMat Λ A B0 1 = Matrix.of fun j j' => A j (B0 j') := by
  ext j j'
  show ∑ b', (Matrix.of fun b' b => Λ b' b 1).adjugate (B0 j') b' * A j b' = A j (B0 j')
  rw [lam_one Λ hΛ1, Matrix.adjugate_one]
  simp [Matrix.one_apply]

theorem hMat_eq {θ e : ℕ} (Λ : Fin θ → Fin θ → ℂ → ℂ) (A : Fin e → Fin θ → ℂ)
    (B0 : Fin e → Fin θ) (z : ℂ) :
    hMat Λ A B0 z = Matrix.of fun j j' => hMatF Λ A B0 j j' z := by
  ext j j'
  show ∑ b', (Matrix.of fun b' b => Λ b' b z).adjugate (B0 j') b' * A j b'
    = (∑ b', (LamF Λ).adjugate (B0 j') b' * fun _ : ℂ => A j b') z
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl (fun b' _ => ?_)
  show (Matrix.of fun i j => LamF Λ i j z).adjugate (B0 j') b' * A j b'
    = (LamF Λ).adjugate (B0 j') b' z * A j b'
  rw [adjugate_fun_apply]

theorem continuousAt_det_hMat {θ e : ℕ} (Λ : Fin θ → Fin θ → ℂ → ℂ)
    (hΛc : ∀ b' b, ContinuousAt (Λ b' b) 1) (A : Fin e → Fin θ → ℂ) (B0 : Fin e → Fin θ) :
    ContinuousAt (fun z => (hMat Λ A B0 z).det) 1 := by
  have hL : ∀ b' b, LamF Λ b' b ∈ cont1Sub := fun b' b => hΛc b' b
  have hmem : ∀ j j', hMatF Λ A B0 j j' ∈ cont1Sub := by
    intro j j'
    show ∑ b', (LamF Λ).adjugate (B0 j') b' * (fun _ : ℂ => A j b') ∈ cont1Sub
    refine sum_mem (fun b' _ => cont1Sub.mul_mem
      (adjugate_mem_subring cont1Sub (LamF Λ) hL (B0 j') b') ?_)
    show ContinuousAt (fun _ : ℂ => A j b') 1
    exact continuousAt_const
  have hdet : ContinuousAt (hMatF Λ A B0).det 1 := det_mem_subring cont1Sub _ hmem
  have heq : (fun z => (hMat Λ A B0 z).det) = (hMatF Λ A B0).det := by
    funext z
    rw [det_fun_apply (hMatF Λ A B0) z, hMat_eq]
  rw [heq]
  exact hdet

/-- The matrix `Ψ_{I0,B0}` of functions. -/
def M0F {r θ e : ℕ} (Ψ : Fin r → Fin θ → ℂ → ℂ) (I0 : Fin e → Fin r) (B0 : Fin e → Fin θ) :
    Matrix (Fin e) (Fin e) (ℂ → ℂ) :=
  Matrix.of fun s j => Ψ (I0 s) (B0 j)

/-- The left side `δ · y_i`. -/
def FLfun {r θ e : ℕ} (Ψ : Fin r → Fin θ → ℂ → ℂ) (I0 : Fin e → Fin r) (B0 : Fin e → Fin θ)
    (y : Fin r → ℂ → ℂ) (i : Fin r) : ℂ → ℂ :=
  (M0F Ψ I0 B0).det * y i

/-- The right side `∑_j Ψ_{i,B0 j} ∑_s adj_{j,s} y_{I0 s}`. -/
def FRfun {r θ e : ℕ} (Ψ : Fin r → Fin θ → ℂ → ℂ) (I0 : Fin e → Fin r) (B0 : Fin e → Fin θ)
    (y : Fin r → ℂ → ℂ) (i : Fin r) : ℂ → ℂ :=
  ∑ j, Ψ i (B0 j) * ∑ s, (M0F Ψ I0 B0).adjugate j s * y (I0 s)

theorem FLfun_apply {r θ e : ℕ} (Ψ : Fin r → Fin θ → ℂ → ℂ) (I0 : Fin e → Fin r)
    (B0 : Fin e → Fin θ) (y : Fin r → ℂ → ℂ) (i : Fin r) (z : ℂ) :
    FLfun Ψ I0 B0 y i z = (Matrix.of fun s j => Ψ (I0 s) (B0 j) z).det * y i z :=
  congrArg (fun t => t * y i z) (det_fun_apply (M0F Ψ I0 B0) z)

theorem FRfun_apply {r θ e : ℕ} (Ψ : Fin r → Fin θ → ℂ → ℂ) (I0 : Fin e → Fin r)
    (B0 : Fin e → Fin θ) (y : Fin r → ℂ → ℂ) (i : Fin r) (z : ℂ) :
    FRfun Ψ I0 B0 y i z = ∑ j, Ψ i (B0 j) z
      * ((Matrix.of fun s j => Ψ (I0 s) (B0 j) z).adjugate.mulVec (fun s => y (I0 s) z)) j := by
  unfold FRfun
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  show Ψ i (B0 j) z * (∑ s, (M0F Ψ I0 B0).adjugate j s * y (I0 s)) z
    = Ψ i (B0 j) z
      * ∑ s, (Matrix.of fun s j => M0F Ψ I0 B0 s j z).adjugate j s * y (I0 s) z
  rw [Finset.sum_apply]
  refine congrArg (fun t => Ψ i (B0 j) z * t) (Finset.sum_congr rfl (fun s _ => ?_))
  show (M0F Ψ I0 B0).adjugate j s z * y (I0 s) z
    = (Matrix.of fun s j => M0F Ψ I0 B0 s j z).adjugate j s * y (I0 s) z
  rw [adjugate_fun_apply]

theorem M0F_entire {r θ e : ℕ} (Ψ : Fin r → Fin θ → ℂ → ℂ)
    (hΨ : ∀ i b, Differentiable ℂ (Ψ i b)) (I0 : Fin e → Fin r) (B0 : Fin e → Fin θ)
    (s j : Fin e) : M0F Ψ I0 B0 s j ∈ entireSub :=
  hΨ (I0 s) (B0 j)

theorem FLfun_mem {r θ e : ℕ} (Ψ : Fin r → Fin θ → ℂ → ℂ)
    (hΨ : ∀ i b, Differentiable ℂ (Ψ i b)) (I0 : Fin e → Fin r) (B0 : Fin e → Fin θ)
    (y : Fin r → ℂ → ℂ) (hy : ∀ i, DifferentiableOn ℂ (y i) Disc) (i : Fin r) :
    DifferentiableOn ℂ (FLfun Ψ I0 B0 y i) Disc := by
  have h1 : (M0F Ψ I0 B0).det ∈ discSub :=
    entire_le_disc (det_mem_subring entireSub _ (M0F_entire Ψ hΨ I0 B0))
  have h2 : y i ∈ discSub := hy i
  exact discSub.mul_mem h1 h2

theorem FRfun_mem {r θ e : ℕ} (Ψ : Fin r → Fin θ → ℂ → ℂ)
    (hΨ : ∀ i b, Differentiable ℂ (Ψ i b)) (I0 : Fin e → Fin r) (B0 : Fin e → Fin θ)
    (y : Fin r → ℂ → ℂ) (hy : ∀ i, DifferentiableOn ℂ (y i) Disc) (i : Fin r) :
    DifferentiableOn ℂ (FRfun Ψ I0 B0 y i) Disc := by
  have hΨd : ∀ i b, Ψ i b ∈ discSub := fun i b => entire_le_disc (hΨ i b)
  have hadj : ∀ j s, (M0F Ψ I0 B0).adjugate j s ∈ discSub := fun j s =>
    entire_le_disc (adjugate_mem_subring entireSub _ (M0F_entire Ψ hΨ I0 B0) j s)
  have hyd : ∀ i, y i ∈ discSub := hy
  have h : ∑ j, Ψ i (B0 j) * ∑ s, (M0F Ψ I0 B0).adjugate j s * y (I0 s) ∈ discSub :=
    sum_mem (fun j _ => discSub.mul_mem (hΨd i (B0 j))
      (sum_mem (fun s _ => discSub.mul_mem (hadj j s) (hyd (I0 s)))))
  exact h

/-! ### The rank step -/

theorem rank_reduce {r θ e : ℕ}
    (Ψ : Fin r → Fin θ → ℂ → ℂ) (hΨ : ∀ i b, Differentiable ℂ (Ψ i b))
    (Λ : Fin θ → Fin θ → ℂ → ℂ) (hΛc : ∀ b' b, ContinuousAt (Λ b' b) 1)
    (hΛ1 : ∀ b' b, Λ b' b 1 = if b' = b then 1 else 0)
    (G1 : Fin r → Fin e → ℂ → ℂ) (A : Fin e → Fin θ → ℂ)
    (H1 : ∀ z ∈ Disc, ∀ i b', ∑ b, Λ b' b z * Ψ i b z = ∑ j, A j b' * G1 i j z)
    (H2 : ∀ c : Fin e → ℂ, (∀ b', ∑ j, c j * A j b' = 0) → c = 0)
    (H3 : ∀ c : Fin e → ℂ, (∀ i, ∑ j, c j * G1 i j 1 = 0) → c = 0) :
    ∃ (B0 : Fin e → Fin θ) (I0 : Fin e → Fin r),
      (Matrix.of fun s j => Ψ (I0 s) (B0 j) 1).det ≠ 0 ∧
      ∀ (y : Fin r → ℂ → ℂ), (∀ i, DifferentiableOn ℂ (y i) Disc) →
        (∃ a : Fin e → ℂ, ∀ z ∈ Disc, ∀ i, y i z = ∑ j, G1 i j z * a j) →
        ∀ z ∈ Disc, ∀ i,
          (Matrix.of fun s j => Ψ (I0 s) (B0 j) z).det * y i z
            = ∑ j, Ψ i (B0 j) z
                * ((Matrix.of fun s j => Ψ (I0 s) (B0 j) z).adjugate.mulVec
                    (fun s => y (I0 s) z)) j := by
  obtain ⟨B0, hB0⟩ := exists_minor A H2
  obtain ⟨I0, hI0⟩ := exists_minor (fun (j : Fin e) (i : Fin r) => G1 i j 1) H3
  have hspade : ∀ z ∈ Disc, ∀ i j',
      (Matrix.of fun b' b => Λ b' b z).det * Ψ i (B0 j') z
        = ∑ j, G1 i j z * hMat Λ A B0 z j j' :=
    fun z hz i j' => adj_solve (Matrix.of fun b' b => Λ b' b z) (fun b => Ψ i b z) A
      (fun j => G1 i j z) (fun b' => H1 z hz i b') (B0 j')
  refine ⟨B0, I0, ?_, ?_⟩
  · have hM1 : (Matrix.of fun s j => Ψ (I0 s) (B0 j) 1 : Matrix (Fin e) (Fin e) ℂ)
        = (Matrix.of fun s j => G1 (I0 s) j 1) * (Matrix.of fun j j' => A j (B0 j')) := by
      ext s j'
      rw [Matrix.mul_apply]
      have h := hspade 1 one_mem_Disc (I0 s) j'
      rw [lam_one Λ hΛ1, Matrix.det_one, one_mul, hMat_one Λ A B0 hΛ1] at h
      exact h
    have hGI : (Matrix.of fun s j => G1 (I0 s) j 1 : Matrix (Fin e) (Fin e) ℂ).det ≠ 0 := by
      have ht : (Matrix.of fun s j => G1 (I0 s) j 1 : Matrix (Fin e) (Fin e) ℂ)
          = (Matrix.of fun j s => G1 (I0 s) j 1 : Matrix (Fin e) (Fin e) ℂ).transpose := by
        ext s j
        rfl
      rw [ht, Matrix.det_transpose]
      exact hI0
    rw [hM1, Matrix.det_mul]
    exact mul_ne_zero hGI hB0
  · rintro y hy ⟨a, ha⟩
    have hcont := continuousAt_det_hMat Λ hΛc A B0
    have hne1 : (hMat Λ A B0 1).det ≠ 0 := by
      rw [hMat_one Λ A B0 hΛ1]
      exact hB0
    have hev : ∀ i : Fin r, ∀ᶠ z in nhds (1 : ℂ), FLfun Ψ I0 B0 y i z = FRfun Ψ I0 B0 y i z := by
      intro i
      have h1 : ∀ᶠ z in nhds (1 : ℂ), (hMat Λ A B0 z).det ≠ 0 := hcont.eventually_ne hne1
      have h2 : ∀ᶠ z in nhds (1 : ℂ), z ∈ Disc := isOpen_Disc.mem_nhds one_mem_Disc
      filter_upwards [h1, h2] with z hz1 hz2
      rw [FLfun_apply, FRfun_apply]
      obtain ⟨g, hg⟩ := exists_g (fun i j' => Ψ i (B0 j') z) (fun i j => G1 i j z)
        (hMat Λ A B0 z) ((Matrix.of fun b' b => Λ b' b z).det) hz1
        (fun i j' => hspade z hz2 i j') a (fun i => y i z) (fun i => ha z hz2 i)
      exact cramer_span (fun i j' => Ψ i (B0 j') z) I0 (fun i => y i z) g hg i
    intro z hz i
    have hA1 : AnalyticOnNhd ℂ (FLfun Ψ I0 B0 y i) Disc :=
      (FLfun_mem Ψ hΨ I0 B0 y hy i).analyticOnNhd isOpen_Disc
    have hA2 : AnalyticOnNhd ℂ (FRfun Ψ I0 B0 y i) Disc :=
      (FRfun_mem Ψ hΨ I0 B0 y hy i).analyticOnNhd isOpen_Disc
    have heq : Set.EqOn (FLfun Ψ I0 B0 y i) (FRfun Ψ I0 B0 y i) Disc :=
      hA1.eqOn_of_preconnected_of_eventuallyEq hA2 isPreconnected_Disc one_mem_Disc (hev i)
    have h := heq hz
    rw [FLfun_apply, FRfun_apply] at h
    exact h

end EFun

end
