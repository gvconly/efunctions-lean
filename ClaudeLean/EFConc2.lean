-- The concrete frame satisfies the hypotheses of the frame theorem:
--   (Nil)  the values of the pairings are polynomials in z and the entries of φ;
--   Ok     hF: by the definition of F;  hFT: Lemma 4.2(b) of the note, from `kills_of_rational`
--          (the values at 1 of the pairings at the rational point c are rational; 1, θ_1, …, θ_n
--          are linearly independent over ℚ; Y_c ∈ F);  hne: a power of a variable is not in T.
import Mathlib
import ClaudeLean.EFConc

set_option linter.deprecated false

noncomputable section

namespace EFun

/-! ### (Nil) -/

/-- The values of the pairing `G ↦ G(z ; ρ φ(z))` are in the Nilsson class at `0`. -/
def NilP {n k : ℕ} (ρ : Fin n → Fin k → ℂ) (φ : ℂ → Matrix (Fin k) (Fin k) ℂ)
    (G : MvPolynomial (Fin n × Fin k) (Polynomial ℚ)) : Prop :=
  ∃ κ : ℝ, NilssonGE (polyPair ρ φ G) κ

theorem nilP_C {n k : ℕ} (ρ : Fin n → Fin k → ℂ) (φ : ℂ → Matrix (Fin k) (Fin k) ℂ)
    (p : Polynomial ℚ) : NilP ρ φ (MvPolynomial.C p) := by
  refine ⟨0, ?_⟩
  have han : AnalyticAt ℂ (fun z => (p.map (algebraMap ℚ ℂ)).eval z) 0 :=
    (Polynomial.differentiable _).analyticAt 0
  refine (nilssonGE_of_analyticAt han).congr (fun z _ => ?_)
  show polyPair ρ φ (MvPolynomial.C p) z = (p.map (algebraMap ℚ ℂ)).eval z
  unfold polyPair
  rw [cpoly_C, evalAt_C]

theorem nilP_add {n k : ℕ} {ρ : Fin n → Fin k → ℂ} {φ : ℂ → Matrix (Fin k) (Fin k) ℂ}
    {p q : MvPolynomial (Fin n × Fin k) (Polynomial ℚ)} (hp : NilP ρ φ p) (hq : NilP ρ φ q) :
    NilP ρ φ (p + q) := by
  obtain ⟨κ1, h1⟩ := hp
  obtain ⟨κ2, h2⟩ := hq
  refine ⟨min κ1 κ2, ?_⟩
  refine ((h1.mono (min_le_left _ _)).add (h2.mono (min_le_right _ _))).congr (fun z _ => ?_)
  show polyPair ρ φ (p + q) z = polyPair ρ φ p z + polyPair ρ φ q z
  unfold polyPair
  rw [map_add, map_add]

theorem nilP_mul_X {n k : ℕ} {ρ : Fin n → Fin k → ℂ} {φ : ℂ → Matrix (Fin k) (Fin k) ℂ}
    (hφN : ∀ a b, ∃ κ : ℝ, NilssonGE (fun z => φ z a b) κ)
    {p : MvPolynomial (Fin n × Fin k) (Polynomial ℚ)} (x : Fin n × Fin k) (hp : NilP ρ φ p) :
    NilP ρ φ (p * MvPolynomial.X x) := by
  obtain ⟨κ1, h1⟩ := hp
  choose κ hκ using hφN
  have hterm : ∀ l ∈ (Finset.univ : Finset (Fin k)),
      NilssonGE (fun z => φ z l x.2 * ρ x.1 l) (-∑ l, |κ l x.2|) := by
    intro l _
    have hle : -∑ l, |κ l x.2| ≤ κ l x.2 := by
      have h2 : |κ l x.2| ≤ ∑ l, |κ l x.2| :=
        Finset.single_le_sum (fun l' _ => abs_nonneg (κ l' x.2)) (Finset.mem_univ l)
      have h3 := neg_abs_le (κ l x.2)
      linarith
    exact ((hκ l x.2).mul_const (ρ x.1 l)).mono hle
  have hcurve := NilssonGE.finset_sum Finset.univ (fun l z => φ z l x.2 * ρ x.1 l) _ hterm
  refine ⟨κ1 + -∑ l, |κ l x.2|, ?_⟩
  refine (h1.mul hcurve).congr (fun z _ => ?_)
  have e : curve2 ρ φ z x = ∑ l, φ z l x.2 * ρ x.1 l :=
    Finset.sum_congr rfl (fun l _ => mul_comm _ _)
  show polyPair ρ φ (p * MvPolynomial.X x) z = polyPair ρ φ p z * ∑ l, φ z l x.2 * ρ x.1 l
  rw [← e]
  unfold polyPair
  rw [map_mul, cpoly_X, map_mul, evalAt_X]

theorem nilP_all {n k : ℕ} {φ : ℂ → Matrix (Fin k) (Fin k) ℂ}
    (hφN : ∀ a b, ∃ κ : ℝ, NilssonGE (fun z => φ z a b) κ) (ρ : Fin n → Fin k → ℂ)
    (G : MvPolynomial (Fin n × Fin k) (Polynomial ℚ)) : NilP ρ φ G :=
  MvPolynomial.induction_on (motive := NilP ρ φ) G (fun p => nilP_C ρ φ p)
    (fun _ _ hp hq => nilP_add hp hq) (fun _ x hp => nilP_mul_X hφN x hp)

/-! ### Rational values -/

/-- At a rational point `c` the value at `z = 1` of the pairing is rational. -/
theorem polyPair_rat {n k : ℕ} (c : Fin n → Fin k → ℚ) (φ : ℂ → Matrix (Fin k) (Fin k) ℂ)
    (h1 : φ 1 = 1) (G : MvPolynomial (Fin n × Fin k) (Polynomial ℚ)) :
    polyPair (fun i l => algebraMap ℚ ℂ (c i l)) φ G 1
      = algebraMap ℚ ℂ (MvPolynomial.eval (fun x : Fin n × Fin k => c x.1 x.2)
          (MvPolynomial.map (Polynomial.evalRingHom 1) G)) := by
  rw [polyPair_one_eq _ φ h1 G]
  have h : (MvPolynomial.eval (fun x : Fin n × Fin k => algebraMap ℚ ℂ (c x.1 x.2))).comp fib1
      = (algebraMap ℚ ℂ).comp ((MvPolynomial.eval (fun x : Fin n × Fin k => c x.1 x.2)).comp
          (MvPolynomial.map (Polynomial.evalRingHom 1))) := by
    refine MvPolynomial.ringHom_ext (fun p => ?_) (fun x => ?_)
    · show MvPolynomial.eval _ (fib1 (MvPolynomial.C p))
        = algebraMap ℚ ℂ (MvPolynomial.eval _
            (MvPolynomial.map (Polynomial.evalRingHom 1) (MvPolynomial.C p)))
      unfold fib1
      rw [MvPolynomial.map_C, MvPolynomial.eval_C, MvPolynomial.map_C, MvPolynomial.eval_C]
      rfl
    · show MvPolynomial.eval _ (fib1 (MvPolynomial.X x))
        = algebraMap ℚ ℂ (MvPolynomial.eval _
            (MvPolynomial.map (Polynomial.evalRingHom 1) (MvPolynomial.X x)))
      unfold fib1
      rw [MvPolynomial.map_X, MvPolynomial.eval_X, MvPolynomial.map_X, MvPolynomial.eval_X]
  exact RingHom.congr_fun h G

namespace CData

variable {n k : ℕ} (A : CData n k)

/-- The numbers `1, θ_1, …, θ_n`, `θ_i = c^(i) · ξ`. -/
def θ : Fin (n + 1) → ℂ :=
  fun κ => Fin.cases 1 (fun i => ∑ l, A.cC i l * A.ξ l) κ

theorem θ_zero : A.θ 0 = 1 := rfl

theorem θ_succ (i : Fin n) : A.θ i.succ = ∑ l, A.cC i l * A.ξ l := rfl

/-- `1, θ_1, …, θ_n` are linearly independent over `ℚ`. -/
def Indep : Prop :=
  ∀ q : Fin (n + 1) → ℚ, ∑ κ, A.θ κ * algebraMap ℚ ℂ (q κ) = 0 → q = 0

theorem frame_nil (D : ℕ) (hD : 2 ≤ D)
    (hφN : ∀ a b, ∃ κ : ℝ, NilssonGE (fun z => A.φ z a b) κ) : (A.frame D hD).Nil :=
  Frame.nil_of_basic _
    (fun (i : Fin (n + 1) × (Fin n → Fin k → ℂ)) (P : Tup n k) => nilP_all hφN i.2 (P i.1))

/-- The pairings `Y_ρ` are combinations of the basic pairings. -/
theorem Yρ_mem (D : ℕ) (hD : 2 ≤ D) (ρ : Fin n → Fin k → ℂ) :
    A.Yρ ρ ∈ pairSpan (A.frame D hD).basic := by
  have hb : ∀ κ : Fin (n + 1), (fun (P : Tup n k) (z : ℂ) => polyPair ρ A.φ (P κ) z)
      ∈ pairSpan (A.frame D hD).basic :=
    fun κ => Submodule.subset_span ⟨((κ, ρ) : Fin (n + 1) × (Fin n → Fin k → ℂ)), rfl⟩
  have e : A.Yρ ρ = (fun (P : Tup n k) (z : ℂ) => polyPair ρ A.φ (P 0) z)
      + ∑ i : Fin n, (∑ l, ρ i l * A.ξ l)
          • (fun (P : Tup n k) (z : ℂ) => polyPair ρ A.φ (P i.succ) z) := by
    funext P z
    rw [Pi.add_apply, Pi.add_apply, sum_smul_apply2]
    rfl
  rw [e]
  exact Submodule.add_mem _ (hb 0)
    (Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hb i.succ)))

/-- `Y_c` is in `F`. -/
theorem Yc_mem_F (D : ℕ) (hD : 2 ≤ D) : A.Yρ A.cC ∈ (A.frame D hD).F := by
  show A.Yρ A.cC ∈ Submodule.span ℂ (Set.range A.Yρ) ⊓ vanishAt1 (A.Tset D)
  refine Submodule.mem_inf.mpr ⟨Submodule.subset_span (Set.mem_range_self _), ?_⟩
  refine (mem_vanishAt1 _ _).mpr (fun P hP => ?_)
  have hP' : P ∈ Wmod n k D
      ∧ ∀ κ : Fin (n + 1), ∀ z ∈ Disc, polyPair A.cC A.φ (P κ) z = 0 := hP
  show polyPair A.cC A.φ (P 0) 1
    + ∑ i : Fin n, (∑ l, A.cC i l * A.ξ l) * polyPair A.cC A.φ (P i.succ) 1 = 0
  rw [hP'.2 0 1 one_mem_Disc, zero_add]
  exact Finset.sum_eq_zero (fun i _ => by rw [hP'.2 i.succ 1 one_mem_Disc, mul_zero])

/-- **The concrete frame satisfies `Ok`.** -/
theorem frame_ok (D : ℕ) (hD : 2 ≤ D) (hθ : A.Indep) (hc : ∃ i l, A.c i l ≠ 0) :
    (A.frame D hD).Ok := by
  refine ⟨?_, ?_, ?_⟩
  · -- hF
    intro Y hY
    have hY' : Y ∈ Submodule.span ℂ (Set.range A.Yρ) ⊓ vanishAt1 (A.Tset D) := hY
    obtain ⟨hY1, hY2⟩ := Submodule.mem_inf.mp hY'
    have hle : Submodule.span ℂ (Set.range A.Yρ) ≤ pairSpan (A.frame D hD).basic := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨ρ, rfl⟩
      exact A.Yρ_mem D hD ρ
    refine (mem_Rsp _ _ Y).mpr ⟨hle hY1, fun a ha => ?_⟩
    exact (mem_vanishAt1 _ Y).mp hY2 a ((A.mem_frame_T D hD a).mp ha)
  · -- hFT
    intro a ha hkill
    have haW : a ∈ Wmod n k D := by
      rw [← A.frame_W D hD]
      exact ha
    have h0 := hkill (A.Yρ A.cC) (A.Yc_mem_F D hD)
    have hsum0 : ∀ z ∈ Disc, ∑ κ : Fin (n + 1), A.θ κ * polyPair A.cC A.φ (a κ) z = 0 := by
      intro z hz
      have e : ∑ κ : Fin (n + 1), A.θ κ * polyPair A.cC A.φ (a κ) z
          = polyPair A.cC A.φ (a 0) z
            + ∑ i : Fin n, (∑ l, A.cC i l * A.ξ l) * polyPair A.cC A.φ (a i.succ) z := by
        rw [Fin.sum_univ_succ, A.θ_zero, one_mul]
        exact congrArg (fun t => polyPair A.cC A.φ (a 0) z + t)
          (Finset.sum_congr rfl (fun i _ => by rw [A.θ_succ i]))
      exact e.trans (h0 z hz)
    have hk := kills_of_rational (δ := bigDvec A.S0 A.i0) (i0 := A.i0) (Wmod n k D)
      (fun N hN => fg_of_le_Wmod N hN) (fun b hb => bigDvec_mem_Wmod hD A.S0 A.i0 b hb)
      (fun (κ : Fin (n + 1)) (P : Tup n k) (z : ℂ) => polyPair A.cC A.φ (P κ) z)
      (fun κ => isPairing_comp κ A.cC A.S0 A.i0 A.φ A.hφ) A.θ hθ
      (fun κ b _ => ⟨_, polyPair_rat A.c A.φ A.hφ1 (b κ)⟩) haW hsum0
    have hT : a ∈ A.Tset D := ⟨haW, fun κ z hz => hk κ z hz⟩
    exact (A.mem_frame_T D hD a).mpr hT
  · -- hne
    obtain ⟨i, l, hil⟩ := hc
    intro hle
    -- the tuple with (t^(i)_l)^D in the component 0
    have hX : ((MvPolynomial.X (i, l) : MvPolynomial (Fin n × Fin k) (Polynomial ℚ)) ^ D).IsHomogeneous
        D := by
      exact MvPolynomial.isHomogeneous_X_pow (i, l) D
    have ht0 : tdeg D (0 : Fin (n + 1)) = D := if_pos rfl
    have hPW : tsingle (0 : Fin (n + 1)) ((MvPolynomial.X (i, l) :
        MvPolynomial (Fin n × Fin k) (Polynomial ℚ)) ^ D) ∈ Wmod n k D := by
      rw [mem_Wmod]
      intro κ
      by_cases h : κ = 0
      · rw [h, tsingle_same, ht0]
        exact hX
      · rw [tsingle_ne _ _ h]
        intro d hd
        exact (hd (by simp)).elim
    have hPW' : tsingle (0 : Fin (n + 1)) ((MvPolynomial.X (i, l) :
        MvPolynomial (Fin n × Fin k) (Polynomial ℚ)) ^ D) ∈ (A.frame D hD).W := by
      rw [A.frame_W D hD]
      exact hPW
    have hPT : tsingle (0 : Fin (n + 1)) ((MvPolynomial.X (i, l) :
        MvPolynomial (Fin n × Fin k) (Polynomial ℚ)) ^ D) ∈ A.Tset D :=
      (A.mem_frame_T D hD _).mp (hle hPW')
    have hPT' : tsingle (0 : Fin (n + 1)) ((MvPolynomial.X (i, l) :
          MvPolynomial (Fin n × Fin k) (Polynomial ℚ)) ^ D) ∈ Wmod n k D
        ∧ ∀ κ : Fin (n + 1), ∀ z ∈ Disc, polyPair A.cC A.φ
          (tsingle (0 : Fin (n + 1)) ((MvPolynomial.X (i, l) :
            MvPolynomial (Fin n × Fin k) (Polynomial ℚ)) ^ D) κ) z = 0 := hPT
    have hval := hPT'.2 0 1 one_mem_Disc
    rw [tsingle_same, polyPair_one A.cC A.φ A.hφ1, map_pow, cpoly_X, map_pow, evalAt_X] at hval
    have hc0 : A.cC i l = 0 := by
      exact (pow_eq_zero_iff (by omega)).mp hval
    have hc1 : algebraMap ℚ ℂ (A.c i l) = 0 := hc0
    exact hil ((map_eq_zero (algebraMap ℚ ℂ)).mp hc1)

/-- **The frame theorem for the concrete frame**: the module `N*`, the system on `N*/T`, and the
zero estimate. -/
theorem frame_system (D : ℕ) (hD : 2 ≤ D) (hθ : A.Indep) (hc : ∃ i l, A.c i l ≠ 0)
    (hφN : ∀ a b, ∃ κ : ℝ, NilssonGE (fun z => A.φ z a b) κ) (hM : MultiplicityInput) :
    ∃ (Ns : Submodule (Polynomial ℚ) (Tup n k)) (S : (A.frame D hD).Quo Ns) (c1 : ℕ),
      (A.frame D hD).IsAdm Ns ∧
      (∀ N', (A.frame D hD).IsAdm N' →
        (A.frame D hD).rN N' * (A.frame D hD).eN Ns
          ≤ (A.frame D hD).rN Ns * (A.frame D hD).eN N') ∧
      (A.frame D hD).rN Ns = S.r ∧ S.D1 ∧ S.ZeroEst c1 :=
  (A.frame D hD).exists_system (A.frame_ok D hD hθ hc) (A.frame_enough D hD)
    (A.frame_nil D hD hφN) hM

end CData

end EFun

end
