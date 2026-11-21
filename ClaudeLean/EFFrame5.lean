-- The frame, continued: the hypotheses (D1), (Nil) and Lemma 4.2(b) reduced to simple conditions.
--   * `Frame.Enough`: every vector of values at 1 on the generators comes from a pairing; it follows
--     from a separation property of the basic pairings (`enough_of_sep`).
--   * `Quo.d1_of_enough`: (D1) for every admissible module, from `Enough`.  (The values at 1 of the
--     coordinates of the C_i are independent modulo the fibre of T: saturation and division by z − 1.)
--   * `Frame.nil_of_basic`: (Nil) from the basic pairings.
--   * `kills_of_rational`: the abstract form of Lemma 4.2(b) of the note.
--   * `Frame.exists_system`: the module N*, the system on N*/T and the zero estimate, together.
import Mathlib
import ClaudeLean.EFZero
import ClaudeLean.EFLin
import ClaudeLean.EFBig

noncomputable section

namespace EFun

theorem eval₂_one_eq (p : Polynomial ℚ) :
    Polynomial.eval₂ (algebraMap ℚ ℂ) 1 p = algebraMap ℚ ℂ (p.eval 1) := by
  exact Polynomial.eval₂_at_one (algebraMap ℚ ℂ)

/-- The value at `1` of a pairing on a combination of elements on which its values at `1` are
rational. -/
theorem IsPairing.val_one {M : Type*} [AddCommGroup M] [Module (Polynomial ℚ) M] {δ : M → M}
    {i0 : ℕ} {R : M → ℂ → ℂ} (hR : IsPairing δ i0 R) {s : ℕ} (p : Fin s → Polynomial ℚ)
    (Q : Fin s → M) (x : Fin s → ℚ) (hx : ∀ a, R (Q a) 1 = algebraMap ℚ ℂ (x a)) :
    R (∑ a, p a • Q a) 1 = algebraMap ℚ ℂ (∑ a, (p a).eval 1 * x a) := by
  rw [hR.sum_smul, map_sum]
  exact Finset.sum_congr rfl (fun a _ => by rw [eval₂_one_eq, hx a, map_mul])

/-- The fibre at `z = 1` of a submodule `T`, in the coordinates given by a family `Q`: the vectors
`(p_a(1))_a` for `∑ p_a Q_a ∈ T`. -/
def fibSub {M : Type*} [AddCommGroup M] [Module (Polynomial ℚ) M] {s : ℕ} (Q : Fin s → M)
    (T : Submodule (Polynomial ℚ) M) : Submodule ℚ (Fin s → ℚ) where
  carrier := {w | ∃ p : Fin s → Polynomial ℚ, ∑ a, p a • Q a ∈ T ∧ ∀ a, (p a).eval 1 = w a}
  add_mem' := by
    rintro w1 w2 ⟨p1, h1, e1⟩ ⟨p2, h2, e2⟩
    refine ⟨fun a => p1 a + p2 a, ?_, fun a => ?_⟩
    · have e : ∑ a, (p1 a + p2 a) • Q a = ∑ a, p1 a • Q a + ∑ a, p2 a • Q a := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun a _ => add_smul _ _ _)
      show ∑ a, (p1 a + p2 a) • Q a ∈ T
      rw [e]
      exact T.add_mem h1 h2
    · show (p1 a + p2 a).eval 1 = w1 a + w2 a
      rw [Polynomial.eval_add, e1 a, e2 a]
  zero_mem' := by
    refine ⟨fun _ => 0, ?_, fun a => ?_⟩
    · have e : ∑ a, (0 : Polynomial ℚ) • Q a = 0 :=
        Finset.sum_eq_zero (fun a _ => zero_smul _ _)
      show ∑ a, (0 : Polynomial ℚ) • Q a ∈ T
      rw [e]
      exact T.zero_mem
    · show (0 : Polynomial ℚ).eval 1 = 0
      exact Polynomial.eval_zero
  smul_mem' := by
    rintro q w ⟨p, h, e⟩
    refine ⟨fun a => Polynomial.C q * p a, ?_, fun a => ?_⟩
    · have e' : ∑ a, (Polynomial.C q * p a) • Q a = Polynomial.C q • ∑ a, p a • Q a := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl (fun a _ => mul_smul _ _ _)
      show ∑ a, (Polynomial.C q * p a) • Q a ∈ T
      rw [e']
      exact T.smul_mem _ h
    · show (Polynomial.C q * p a).eval 1 = q * w a
      rw [Polynomial.eval_mul, Polynomial.eval_C, e a]

theorem mem_fibSub {M : Type*} [AddCommGroup M] [Module (Polynomial ℚ) M] {s : ℕ} (Q : Fin s → M)
    (T : Submodule (Polynomial ℚ) M) (w : Fin s → ℚ) :
    w ∈ fibSub Q T ↔ ∃ p : Fin s → Polynomial ℚ, ∑ a, p a • Q a ∈ T ∧ ∀ a, (p a).eval 1 = w a :=
  Iff.rfl

/-- The functions all of whose values are in the Nilsson class at `0`. -/
def nilSub (M : Type*) : Submodule ℂ (M → ℂ → ℂ) where
  carrier := {R | ∀ a, ∃ κ : ℝ, NilssonGE (R a) κ}
  add_mem' := by
    intro R1 R2 h1 h2 a
    have h1' : ∀ a, ∃ κ : ℝ, NilssonGE (R1 a) κ := h1
    have h2' : ∀ a, ∃ κ : ℝ, NilssonGE (R2 a) κ := h2
    obtain ⟨κ1, hκ1⟩ := h1' a
    obtain ⟨κ2, hκ2⟩ := h2' a
    have h3 : NilssonGE (fun z => R1 a z + R2 a z) (min κ1 κ2) :=
      (hκ1.mono (min_le_left _ _)).add (hκ2.mono (min_le_right _ _))
    exact ⟨min κ1 κ2, h3⟩
  zero_mem' := by
    intro a
    have h3 : NilssonGE (fun _ : ℂ => (0 : ℂ)) 0 := nilssonGE_zero 0
    exact ⟨0, h3⟩
  smul_mem' := by
    intro c R h a
    have h' : ∀ a, ∃ κ : ℝ, NilssonGE (R a) κ := h
    obtain ⟨κ, hκ⟩ := h' a
    have h3 : NilssonGE (fun z => c * R a z) κ :=
      (hκ.mul_const c).congr (fun z _ => mul_comm _ _)
    exact ⟨κ, h3⟩

/-- **Lemma 4.2(b) of the note, abstract form.** Let `R_κ` be pairings whose values at `1` on `W` are
rational, and `θ_κ` complex numbers linearly independent over `ℚ`. If `∑ θ_κ R_κ` kills an element
of `W` on the disc, then every `R_κ` kills it. -/
theorem kills_of_rational {M : Type*} [AddCommGroup M] [Module (Polynomial ℚ) M] {δ : M → M}
    {i0 : ℕ} (W : Submodule (Polynomial ℚ) M)
    (hWfg : ∀ N : Submodule (Polynomial ℚ) M, N ≤ W → N.FG) (hWδ : ∀ a ∈ W, δ a ∈ W) {n : ℕ}
    (R : Fin n → M → ℂ → ℂ) (hR : ∀ κ, IsPairing δ i0 (R κ)) (θ : Fin n → ℂ)
    (hθ : ∀ q : Fin n → ℚ, ∑ κ, θ κ * algebraMap ℚ ℂ (q κ) = 0 → q = 0)
    (hrat : ∀ κ, ∀ a ∈ W, ∃ q : ℚ, R κ a 1 = algebraMap ℚ ℂ q)
    {a : M} (ha : a ∈ W) (h0 : ∀ z ∈ Disc, ∑ κ, θ κ * R κ a z = 0) :
    ∀ κ, ∀ z ∈ Disc, R κ a z = 0 := by
  have hY : IsPairing δ i0 (fun b z => ∑ κ, θ κ * R κ b z) := IsPairing.finsum θ R hR
  have hfg : (W ⊓ pairKer hY).FG := hWfg _ inf_le_left
  have hst : ∀ b ∈ W ⊓ pairKer hY, δ b ∈ W ⊓ pairKer hY := by
    intro b hb
    obtain ⟨hb1, hb2⟩ := Submodule.mem_inf.mp hb
    exact Submodule.mem_inf.mpr ⟨hWδ b hb1, pairKer_stable hY b hb2⟩
  have hval : ∀ κ, ∀ b ∈ W ⊓ pairKer hY, R κ b 1 = 0 := by
    intro κ b hb
    obtain ⟨hb1, hb2⟩ := Submodule.mem_inf.mp hb
    choose q hq using fun κ' => hrat κ' b hb1
    have hsum : ∑ κ', θ κ' * R κ' b 1 = 0 := (mem_pairKer hY b).mp hb2 1 one_mem_Disc
    have hsum' : ∑ κ', θ κ' * algebraMap ℚ ℂ (q κ') = 0 :=
      (Finset.sum_congr rfl (fun κ' _ => by rw [hq κ'])).trans hsum
    have hq0 := hθ q hsum'
    have hqκ : q κ = 0 := congrFun hq0 κ
    rw [hq κ, hqκ, map_zero]
  intro κ z hz
  exact (hR κ).eq_zero_of_fibre (W ⊓ pairKer hY) hfg hst (hval κ) a
    (Submodule.mem_inf.mpr ⟨ha, (mem_pairKer hY a).mpr h0⟩) z hz

namespace Frame

variable {M : Type} [AddCommGroup M] [Module (Polynomial ℚ) M] (X : Frame M)

/-- Admissible modules are saturated in `W`. -/
theorem IsAdm.saturated {N : Submodule (Polynomial ℚ) M} (h : X.IsAdm N) {p : Polynomial ℚ}
    (hp : p ≠ 0) {a : M} (ha : a ∈ X.W) (hpa : p • a ∈ N) : a ∈ N := by
  obtain ⟨⟨𝒬, h𝒬, rfl⟩, _⟩ := h
  have hpa' : p • a ∈ annSub X.hb X.W 𝒬
      (fun R hR => ((mem_Rsp X.basic (X.T : Set M) R).mp (h𝒬 hR)).1) := hpa
  have h1 : a ∈ annSub X.hb X.W 𝒬
      (fun R hR => ((mem_Rsp X.basic (X.T : Set M) R).mp (h𝒬 hR)).1) :=
    annSub_saturated X.hb X.W 𝒬
      (fun R hR => ((mem_Rsp X.basic (X.T : Set M) R).mp (h𝒬 hR)).1) hp ha hpa'
  exact h1

/-- (Nil) from the basic pairings. -/
theorem nil_of_basic (h : ∀ i a, ∃ κ : ℝ, NilssonGE (X.basic i a) κ) : X.Nil := by
  have hle : pairSpan X.basic ≤ nilSub M := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact h i
  intro R hR a
  have h2 : ∀ a, ∃ κ : ℝ, NilssonGE (R a) κ := hle hR
  exact h2 a

/-- Enough pairings: every vector of values at `1` on the generators comes from a pairing. -/
def Enough : Prop := ∀ x : Fin X.s → ℂ, ∃ R ∈ pairSpan X.basic, evalGen X.Q R = x

/-- `Enough` from a separation property of the basic pairings. -/
theorem enough_of_sep
    (h : ∀ u : Fin X.s → ℂ, (∀ i : X.ι, ∑ a, X.basic i (X.Q a) 1 * u a = 0) → u = 0) :
    X.Enough := by
  intro x
  by_contra hcon
  have hx : x ∉ (pairSpan X.basic).map (evalGen X.Q) := by
    intro hmem
    obtain ⟨R, hR, hRx⟩ := Submodule.mem_map.mp hmem
    exact hcon ⟨R, hR, hRx⟩
  obtain ⟨u, hu1, hu2⟩ := exists_dot_sep _ hx
  have hu0 : u = 0 := by
    refine h u (fun i => ?_)
    have hb : X.basic i ∈ pairSpan X.basic := Submodule.subset_span (Set.mem_range_self i)
    have hm : evalGen X.Q (X.basic i) ∈ (pairSpan X.basic).map (evalGen X.Q) :=
      Submodule.mem_map_of_mem hb
    exact hu1 _ hm
  apply hu2
  rw [hu0]
  exact Finset.sum_eq_zero (fun a _ => by simp)

namespace Quo

variable {X}
variable {Ns : Submodule (Polynomial ℚ) M} (S : X.Quo Ns)

/-- The values at `1` of the coordinates of the `C_i` are linearly independent modulo the fibre of
`T`. -/
theorem fib_indep (hN : X.IsAdm Ns) (c : Fin S.r → Fin X.s → Polynomial ℚ)
    (hc : ∀ i, ∑ a, c i a • X.Q a = S.C i) (v : Fin S.r → ℚ)
    (hv : (fun a => ∑ i, v i * (c i a).eval 1) ∈ fibSub X.Q X.T) : v = 0 := by
  have hTN := IsAdm.T_le X hN
  obtain ⟨p, hpT, hpv⟩ := (mem_fibSub X.Q X.T _).mp hv
  obtain ⟨d, hd⟩ : ∃ d : Fin X.s → Polynomial ℚ,
      ∀ a, d a = ∑ i, Polynomial.C (v i) * c i a - p a :=
    ⟨fun a => ∑ i, Polynomial.C (v i) * c i a - p a, fun a => rfl⟩
  -- the coordinates d vanish at 1
  have hd1 : ∀ a, (d a).eval 1 = 0 := by
    intro a
    have e1 : (∑ i, Polynomial.C (v i) * c i a).eval 1 = ∑ i, v i * (c i a).eval 1 := by
      rw [Polynomial.eval_finsetSum]
      exact Finset.sum_congr rfl (fun i _ => by rw [Polynomial.eval_mul, Polynomial.eval_C])
    have e2 : (p a).eval 1 = ∑ i, v i * (c i a).eval 1 := hpv a
    rw [hd a, Polynomial.eval_sub, e1, e2, sub_self]
  have hdvd : ∀ a, ∃ d' : Polynomial ℚ, d a = (Polynomial.X - Polynomial.C 1) * d' :=
    fun a => Polynomial.dvd_iff_isRoot.mpr (hd1 a)
  choose d' hd' using hdvd
  -- ∑ d_a Q_a = ∑ v_i C_i − t
  have f1a : ∑ a, d a • X.Q a
      = ∑ a, (∑ i, Polynomial.C (v i) * c i a) • X.Q a - ∑ a, p a • X.Q a := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun a _ => by
      rw [hd a]
      exact sub_smul _ _ _)
  have f1b : ∑ a, (∑ i, Polynomial.C (v i) * c i a) • X.Q a
      = ∑ i, Polynomial.C (v i) • S.C i :=
    calc ∑ a, (∑ i, Polynomial.C (v i) * c i a) • X.Q a
        = ∑ a, ∑ i, (Polynomial.C (v i) * c i a) • X.Q a :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_smul)
      _ = ∑ i, ∑ a, (Polynomial.C (v i) * c i a) • X.Q a := Finset.sum_comm
      _ = ∑ i, Polynomial.C (v i) • S.C i := Finset.sum_congr rfl (fun i _ => by
          rw [← hc i, Finset.smul_sum]
          exact Finset.sum_congr rfl (fun a _ => mul_smul _ _ _))
  have hA : ∑ a, d a • X.Q a = ∑ i, Polynomial.C (v i) • S.C i - ∑ a, p a • X.Q a := by
    rw [f1a, f1b]
  -- division by z − 1
  have hQW : ∀ a, X.Q a ∈ X.W := fun a =>
    (Submodule.subset_span (Set.mem_range_self a) :
      X.Q a ∈ Submodule.span (Polynomial ℚ) (Set.range X.Q))
  have ha'W : ∑ a, d' a • X.Q a ∈ X.W :=
    Submodule.sum_mem _ (fun a _ => Submodule.smul_mem _ _ (hQW a))
  have hmul : (Polynomial.X - Polynomial.C 1 : Polynomial ℚ) • ∑ a, d' a • X.Q a
      = ∑ a, d a • X.Q a := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun a _ => by rw [hd' a, mul_smul])
  have hvC : ∑ i, Polynomial.C (v i) • S.C i ∈ Ns :=
    Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (S.hC i))
  have hAN : ∑ a, d a • X.Q a ∈ Ns := by
    rw [hA]
    exact Submodule.sub_mem _ hvC (hTN hpT)
  have ha'N : ∑ a, d' a • X.Q a ∈ Ns := by
    refine IsAdm.saturated X hN (Polynomial.X_sub_C_ne_zero 1) ha'W ?_
    rw [hmul]
    exact hAN
  obtain ⟨p2, hp2⟩ := S.hgen _ ha'N
  -- a relation between the C_i modulo T
  have hrel : ∑ i, (Polynomial.C (v i) - (Polynomial.X - Polynomial.C 1) * p2 i) • S.C i
      ∈ X.T := by
    have e1 : ∑ i, (Polynomial.C (v i) - (Polynomial.X - Polynomial.C 1) * p2 i) • S.C i
        = ∑ i, Polynomial.C (v i) • S.C i
          - (Polynomial.X - Polynomial.C 1 : Polynomial ℚ) • ∑ i, p2 i • S.C i := by
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ =>
        (sub_smul _ _ _).trans
          (congrArg (fun t => Polynomial.C (v i) • S.C i - t) (mul_smul _ _ _)))
    have e2 : ∑ i, Polynomial.C (v i) • S.C i
          - (Polynomial.X - Polynomial.C 1 : Polynomial ℚ) • ∑ i, p2 i • S.C i
        = ∑ a, p a • X.Q a + (Polynomial.X - Polynomial.C 1 : Polynomial ℚ)
          • (∑ a, d' a • X.Q a - ∑ i, p2 i • S.C i) := by
      rw [smul_sub, hmul, hA]
      abel
    rw [e1, e2]
    exact X.T.add_mem hpT (X.T.smul_mem _ hp2)
  have hzero := S.hind
    (fun i => Polynomial.C (v i) - (Polynomial.X - Polynomial.C 1) * p2 i) hrel
  funext i
  have hi : Polynomial.C (v i) - (Polynomial.X - Polynomial.C 1) * p2 i = 0 :=
    congrFun hzero i
  have hev : (Polynomial.C (v i) - (Polynomial.X - Polynomial.C 1) * p2 i).eval 1
      = (0 : Polynomial ℚ).eval 1 := congrArg (Polynomial.eval 1) hi
  rw [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, sub_zero,
    Polynomial.eval_zero] at hev
  exact hev

/-- **(D1) from `Enough`.** -/
theorem d1_of_enough (hEn : X.Enough) (hN : X.IsAdm Ns) : S.D1 := by
  have hNW := IsAdm.le_W X hN
  have h1 : ∀ i, ∃ c : Fin X.s → Polynomial ℚ, ∑ a, c a • X.Q a = S.C i := by
    intro i
    have hW : S.C i ∈ Submodule.span (Polynomial ℚ) (Set.range X.Q) := hNW (S.hC i)
    exact (Submodule.mem_span_range_iff_exists_fun (Polynomial ℚ)).mp hW
  choose c hc using h1
  -- rational vectors dual to the C_i and orthogonal to the fibre of T
  have hdual : ∀ j : Fin S.r, ∃ x : Fin X.s → ℚ,
      (∀ w ∈ fibSub X.Q X.T, ∑ a, w a * x a = 0) ∧
      ∀ i, ∑ a, (c i a).eval 1 * x a = if i = j then 1 else 0 :=
    fun j => dual_surj (fibSub X.Q X.T) (fun i a => (c i a).eval 1)
      (fun v hv => S.fib_indep hN c hc v hv) (fun i => if i = j then 1 else 0)
  choose x hx1 hx2 using hdual
  -- the corresponding pairings
  have hpair : ∀ j : Fin S.r, ∃ R ∈ Rsp X.basic (X.T : Set M),
      ∀ i, R (S.C i) 1 = if i = j then 1 else 0 := by
    intro j
    obtain ⟨R, hR, hRx⟩ := hEn (fun a => algebraMap ℚ ℂ (x j a))
    have hP := X.isPairing hR
    have hval : ∀ a, R (X.Q a) 1 = algebraMap ℚ ℂ (x j a) := fun a => congrFun hRx a
    refine ⟨R, (mem_Rsp X.basic _ R).mpr ⟨hR, fun t ht => ?_⟩, fun i => ?_⟩
    · have htW : t ∈ Submodule.span (Polynomial ℚ) (Set.range X.Q) := X.T_le_W ht
      obtain ⟨p, hp⟩ := (Submodule.mem_span_range_iff_exists_fun (Polynomial ℚ)).mp htW
      have hpT : ∑ a, p a • X.Q a ∈ X.T := by
        rw [hp]
        exact ht
      have h0 : ∑ a, (p a).eval 1 * x j a = 0 :=
        hx1 j (fun a => (p a).eval 1) ((mem_fibSub X.Q X.T _).mpr ⟨p, hpT, fun a => rfl⟩)
      rw [← hp, hP.val_one p X.Q (x j) hval, h0, map_zero]
    · rw [← hc i, hP.val_one (c i) X.Q (x j) hval, hx2 j i]
      split_ifs <;> simp
  choose Rj hRj1 hRj2 using hpair
  intro w
  refine ⟨∑ j, w j • Rj j,
    Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (hRj1 j)), fun i => ?_⟩
  have e : ∀ j, w j * Rj j (S.C i) 1 = if i = j then w j else 0 := by
    intro j
    rw [hRj2 j i]
    split_ifs <;> simp
  have e' : ∑ j, w j * Rj j (S.C i) 1 = ∑ j, (if i = j then w j else 0) :=
    Finset.sum_congr rfl (fun j _ => e j)
  rw [sum_smul_apply2 w Rj (S.C i) 1, e']
  simp

/-- The conclusion of the zero estimate, for a constant `c1`. -/
def ZeroEst (c1 : ℕ) : Prop :=
  ∀ (N : ℕ) (p : Fin S.r → Polynomial ℚ), (∀ i, (p i).natDegree ≤ N) → p ≠ 0 →
    ∀ κ : ℝ, (∀ Y ∈ X.F, NilssonGE (Y (∑ i, p i • S.C i)) κ) →
      ((N : ℝ) + 1) * ((S.r : ℝ) * (X.s : ℝ) - 1)
          + ((c1 : ℝ) + 1) * (X.eN Ns : ℝ) * (X.s : ℝ) ≤ (X.eN Ns : ℝ) * (X.s : ℝ) * κ →
      ∀ τ : ℤ, ((N : ℝ) + 1) * (S.r : ℝ) - (τ : ℝ) ≤ (X.eN Ns : ℝ) * κ →
        0 ≤ τ → τ ≤ (N : ℤ) - (c1 : ℤ) → ∀ α : ℂ, α ≠ 0 →
          S.r ≤ rankAt (cmat S.B) X.i0 (cvec p) α (τ + (c1 : ℤ) - 1).toNat

end Quo

/-- **The frame theorem**: the module `N*` of maximal slope, the system on `N*/T`, and the zero
estimate, from the hypotheses `Ok`, `Enough`, `Nil` and the multiplicity estimate. -/
theorem exists_system (hX : X.Ok) (hEn : X.Enough) (hNil : X.Nil) (hM : MultiplicityInput) :
    ∃ (Ns : Submodule (Polynomial ℚ) M) (S : X.Quo Ns) (c1 : ℕ), X.IsAdm Ns ∧
      (∀ N', X.IsAdm N' → X.rN N' * X.eN Ns ≤ X.rN Ns * X.eN N') ∧
      X.rN Ns = S.r ∧ S.D1 ∧ S.ZeroEst c1 := by
  obtain ⟨Ns, hN, hmax, hmin⟩ := X.exists_Nstar hX
  obtain ⟨S⟩ := X.exists_quo hN
  have hD := S.d1_of_enough hEn hN
  obtain ⟨c1, hc1⟩ := S.zero_estimate hX hN hmax hmin hD hNil hM
  exact ⟨Ns, S, c1, hN, hmax, S.rN_eq (IsAdm.le_W X hN) (IsAdm.T_le X hN) hD, hD, hc1⟩

end Frame

end EFun

end
