-- The module N0 of the tuples (G, P_1, …, P_n) of W whose components P_i (i ≥ 1) lie in the orbit
-- module: it is admissible, and N0 = {(G, 0, …, 0)} + T.
-- Lifting to F: for a pairing R vanishing at 1 on T there is Y in F with the same values on the tuples
-- (G, 0, …, 0).   Consequences: a family in F dual to a basis of N0 modulo T, and the separation
-- property (an element of F which vanishes at 1 on this basis vanishes on W).
import Mathlib
import ClaudeLean.EFDimF

set_option linter.deprecated false

noncomputable section

namespace EFun

theorem polyPair_mul {n k : ℕ} (ρ : Fin n → Fin k → ℂ) (φ : ℂ → Matrix (Fin k) (Fin k) ℂ)
    (G H : MvPolynomial (Fin n × Fin k) (Polynomial ℚ)) (z : ℂ) :
    polyPair ρ φ (G * H) z = polyPair ρ φ G z * polyPair ρ φ H z := by
  unfold polyPair
  rw [map_mul, map_mul]

theorem polyPair_X {n k : ℕ} (ρ : Fin n → Fin k → ℂ) (φ : ℂ → Matrix (Fin k) (Fin k) ℂ)
    (x : Fin n × Fin k) (z : ℂ) :
    polyPair ρ φ (MvPolynomial.X x : MvPolynomial (Fin n × Fin k) (Polynomial ℚ)) z
      = curve2 ρ φ z x := by
  unfold polyPair
  rw [cpoly_X, evalAt_X]

theorem tsingle_mem_Wmod {n k D : ℕ} (κ : Fin (n + 1))
    (G : MvPolynomial (Fin n × Fin k) (Polynomial ℚ)) (hG : G.IsHomogeneous (tdeg D κ)) :
    tsingle κ G ∈ Wmod n k D := by
  rw [mem_Wmod]
  intro κ'
  by_cases h : κ' = κ
  · rw [h, tsingle_same]
    exact hG
  · rw [tsingle_ne _ _ h]
    intro d hd
    exact (hd (by simp)).elim

/-- The component `0` of an element of `W` is homogeneous of degree `D`. -/
theorem homog_zero {n k D : ℕ} {a : Tup n k} (ha : a ∈ Wmod n k D) : (a 0).IsHomogeneous D := by
  have h := (mem_Wmod a).mp ha 0
  rw [tdeg_zero] at h
  exact h

/-- `t^(i)_l · a_i` is homogeneous of degree `D` for `a` in `W`. -/
theorem homog_X_mul {n k D : ℕ} (hD : 2 ≤ D) {a : Tup n k} (ha : a ∈ Wmod n k D) (i : Fin n)
    (l : Fin k) :
    ((MvPolynomial.X (i, l) : MvPolynomial (Fin n × Fin k) (Polynomial ℚ)) * a i.succ).IsHomogeneous
      D := by
  have h := (mem_Wmod a).mp ha i.succ
  rw [tdeg_succ] at h
  have hX : ((MvPolynomial.X (i, l) : MvPolynomial (Fin n × Fin k) (Polynomial ℚ)) ^ 1).IsHomogeneous
      1 := MvPolynomial.isHomogeneous_X_pow (i, l) 1
  rw [pow_one] at hX
  have h2 := hX.mul h
  have e : 1 + (D - 1) = D := by omega
  rw [e] at h2
  exact h2

/-- A pairing on tuples is the sum of its values on the components. -/
theorem pair_split {n k : ℕ} {δ : Tup n k → Tup n k} {i0 : ℕ} {Y : Tup n k → ℂ → ℂ}
    (hY : IsPairing δ i0 Y) (P : Tup n k) (z : ℂ) :
    Y P z = Y (tsingle (0 : Fin (n + 1)) (P 0)) z
      + ∑ i : Fin n, Y (tsingle i.succ (P i.succ)) z := by
  have h1 : Y P z = Y (∑ κ, tsingle κ (P κ)) z := congrArg (fun Q => Y Q z) (sum_tsingle P)
  have h2 : Y (∑ κ, tsingle κ (P κ)) z = ∑ κ, Y (tsingle κ (P κ)) z :=
    hY.sum (n + 1) (fun κ => tsingle κ (P κ)) z
  exact h1.trans (h2.trans (Fin.sum_univ_succ (fun κ : Fin (n + 1) => Y (tsingle κ (P κ)) z)))

namespace CData

variable {n k : ℕ} (A : CData n k) (D : ℕ) (hD : 2 ≤ D)

/-- The pairing `P ↦ P_κ(z; cφ(z))`. -/
def β (κ : Fin (n + 1)) : Tup n k → ℂ → ℂ := fun P z => polyPair A.cC A.φ (P κ) z

theorem β_mem_Rsp (κ : Fin (n + 1)) :
    A.β κ ∈ Rsp (A.frame D hD).basic ((A.frame D hD).T : Set (Tup n k)) := by
  refine (mem_Rsp _ _ _).mpr
    ⟨Submodule.subset_span ⟨((κ, A.cC) : Fin (n + 1) × (Fin n → Fin k → ℂ)), rfl⟩,
      fun a ha => ?_⟩
  have hT : a ∈ Wmod n k D
      ∧ ∀ κ : Fin (n + 1), ∀ z ∈ Disc, polyPair A.cC A.φ (a κ) z = 0 :=
    (A.mem_frame_T D hD a).mp ha
  exact hT.2 κ 1 one_mem_Disc

theorem Ysp_le_pairSpan :
    Submodule.span ℂ (Set.range A.Yρ) ≤ pairSpan (A.frame D hD).basic := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨ρ, rfl⟩
  exact A.Yρ_mem D hD ρ

/-- The tuples of `W` whose components `i ≥ 1` are in the orbit module. -/
def N0 : Submodule (Polynomial ℚ) (Tup n k) :=
  (A.frame D hD).Nof (Set.range (fun i : Fin n => A.β i.succ))
    (by
      rintro _ ⟨i, rfl⟩
      exact A.β_mem_Rsp D hD i.succ)

theorem mem_N0 (P : Tup n k) :
    P ∈ A.N0 D hD ↔ P ∈ Wmod n k D
      ∧ ∀ i : Fin n, ∀ z ∈ Disc, polyPair A.cC A.φ (P i.succ) z = 0 := by
  have h : P ∈ A.N0 D hD ↔ P ∈ (A.frame D hD).W
      ∧ ∀ R ∈ Set.range (fun i : Fin n => A.β i.succ), ∀ z ∈ Disc, R P z = 0 := Iff.rfl
  rw [h, A.frame_W D hD]
  constructor
  · intro h1
    exact ⟨h1.1, fun i z hz => h1.2 (A.β i.succ) ⟨i, rfl⟩ z hz⟩
  · intro h1
    refine ⟨h1.1, ?_⟩
    rintro _ ⟨i, rfl⟩ z hz
    exact h1.2 i z hz

theorem tsingle0_mem_N0 (G : MvPolynomial (Fin n × Fin k) (Polynomial ℚ))
    (hG : G.IsHomogeneous D) : tsingle (0 : Fin (n + 1)) G ∈ A.N0 D hD := by
  have hG' : G.IsHomogeneous (tdeg D (0 : Fin (n + 1))) := by
    rw [tdeg_zero]
    exact hG
  refine (A.mem_N0 D hD _).mpr ⟨tsingle_mem_Wmod 0 G hG', fun i z hz => ?_⟩
  rw [tsingle_ne _ _ (Fin.succ_ne_zero i), polyPair_zero]

/-- `N0` is admissible. -/
theorem N0_adm (hc : ∃ i l, A.c i l ≠ 0) : (A.frame D hD).IsAdm (A.N0 D hD) := by
  show (∃ (𝒬 : Set (Tup n k → ℂ → ℂ))
      (h𝒬 : 𝒬 ⊆ Rsp (A.frame D hD).basic ((A.frame D hD).T : Set (Tup n k))),
      A.N0 D hD = (A.frame D hD).Nof 𝒬 h𝒬) ∧ ¬ A.N0 D hD ≤ (A.frame D hD).T
  refine ⟨⟨Set.range (fun i : Fin n => A.β i.succ), _, rfl⟩, fun hle => ?_⟩
  obtain ⟨i, l, hil⟩ := hc
  have hX : ((MvPolynomial.X (i, l) : MvPolynomial (Fin n × Fin k) (Polynomial ℚ)) ^ D).IsHomogeneous
      D := MvPolynomial.isHomogeneous_X_pow (i, l) D
  have hPT0 : tsingle (0 : Fin (n + 1)) ((MvPolynomial.X (i, l) :
      MvPolynomial (Fin n × Fin k) (Polynomial ℚ)) ^ D) ∈ A.Tset D :=
    (A.mem_frame_T D hD _).mp (hle (A.tsingle0_mem_N0 D hD _ hX))
  have hPT : tsingle (0 : Fin (n + 1)) ((MvPolynomial.X (i, l) :
        MvPolynomial (Fin n × Fin k) (Polynomial ℚ)) ^ D) ∈ Wmod n k D
      ∧ ∀ κ : Fin (n + 1), ∀ z ∈ Disc, polyPair A.cC A.φ
        (tsingle (0 : Fin (n + 1)) ((MvPolynomial.X (i, l) :
          MvPolynomial (Fin n × Fin k) (Polynomial ℚ)) ^ D) κ) z = 0 := hPT0
  have hval := hPT.2 0 1 one_mem_Disc
  rw [tsingle_same, polyPair_one A.cC A.φ A.hφ1, map_pow, cpoly_X, map_pow, evalAt_X] at hval
  have hc0 : A.cC i l = 0 := (pow_eq_zero_iff (by omega)).mp hval
  have hc1 : algebraMap ℚ ℂ (A.c i l) = 0 := hc0
  exact hil ((map_eq_zero (algebraMap ℚ ℂ)).mp hc1)

/-- `N0 = {(G, 0, …, 0)} + T`. -/
theorem N0_split (P : Tup n k) (hP : P ∈ A.N0 D hD) :
    P - tsingle (0 : Fin (n + 1)) (P 0) ∈ (A.frame D hD).T := by
  obtain ⟨hPW, hPv⟩ := (A.mem_N0 D hD P).mp hP
  have hP0 : (P 0).IsHomogeneous (tdeg D (0 : Fin (n + 1))) := (mem_Wmod P).mp hPW 0
  have hW : P - tsingle (0 : Fin (n + 1)) (P 0) ∈ Wmod n k D :=
    Submodule.sub_mem _ hPW (tsingle_mem_Wmod 0 (P 0) hP0)
  have hv : ∀ κ : Fin (n + 1), ∀ z ∈ Disc,
      polyPair A.cC A.φ ((P - tsingle (0 : Fin (n + 1)) (P 0)) κ) z = 0 := by
    intro κ z hz
    rcases Fin.eq_zero_or_eq_succ κ with h | ⟨i, h⟩
    · subst h
      show polyPair A.cC A.φ (P 0 - tsingle (0 : Fin (n + 1)) (P 0) 0) z = 0
      rw [tsingle_same, sub_self, polyPair_zero]
    · subst h
      show polyPair A.cC A.φ (P i.succ - tsingle (0 : Fin (n + 1)) (P 0) i.succ) z = 0
      rw [tsingle_ne _ _ (Fin.succ_ne_zero i), sub_zero]
      exact hPv i z hz
  exact (A.mem_frame_T D hD _).mpr ⟨hW, hv⟩

/-- A pairing which vanishes at `1` on `T` has the same value at `1` on `P ∈ N0` and on
`(P_0, 0, …, 0)`. -/
theorem val_N0 {R : Tup n k → ℂ → ℂ}
    (hR : R ∈ Rsp (A.frame D hD).basic ((A.frame D hD).T : Set (Tup n k))) (P : Tup n k)
    (hP : P ∈ A.N0 D hD) : R P 1 = R (tsingle (0 : Fin (n + 1)) (P 0)) 1 := by
  have hR' := (mem_Rsp _ _ R).mp hR
  have hpair := (A.frame D hD).isPairing hR'.1
  have h0 : R (P - tsingle (0 : Fin (n + 1)) (P 0)) 1 = 0 :=
    hR'.2 (P - tsingle (0 : Fin (n + 1)) (P 0)) (A.N0_split D hD P hP)
  have h1 := hpair.add (P - tsingle (0 : Fin (n + 1)) (P 0)) (tsingle (0 : Fin (n + 1)) (P 0)) 1
  rw [sub_add_cancel, h0, zero_add] at h1
  exact h1

/-- The products `t^(i)_l · G` of the orbit set. -/
theorem X_mul_orb (hD2 : 2 ≤ D) (i : Fin n) (l : Fin k) {a : Tup n k} (ha : a ∈ A.Tset D) :
    (MvPolynomial.X (i, l) : MvPolynomial (Fin n × Fin k) (Polynomial ℚ)) * a i.succ
      ∈ orbSet A.cC A.φ D := by
  have ha' : a ∈ Wmod n k D
      ∧ ∀ κ : Fin (n + 1), ∀ z ∈ Disc, polyPair A.cC A.φ (a κ) z = 0 := ha
  have h2 : ∀ z ∈ Disc, polyPair A.cC A.φ
      ((MvPolynomial.X (i, l) : MvPolynomial (Fin n × Fin k) (Polynomial ℚ)) * a i.succ) z = 0 := by
    intro z hz
    rw [polyPair_mul, ha'.2 i.succ z hz, mul_zero]
  exact ⟨homog_X_mul hD2 ha'.1 i l, h2⟩

/-- **Lifting to `F`.** -/
theorem F_lift {R : Tup n k → ℂ → ℂ}
    (hR : R ∈ Rsp (A.frame D hD).basic ((A.frame D hD).T : Set (Tup n k))) :
    ∃ Y ∈ (A.frame D hD).F, ∀ (G : MvPolynomial (Fin n × Fin k) (Polynomial ℚ)) (z : ℂ),
      Y (tsingle (0 : Fin (n + 1)) G) z = R (tsingle (0 : Fin (n + 1)) G) z := by
  have hR' := (mem_Rsp _ _ R).mp hR
  have hlam : (fun (G : MvPolynomial (Fin n × Fin k) (Polynomial ℚ)) (z : ℂ) =>
      R (tsingle (0 : Fin (n + 1)) G) z) ∈ pairSpan (sBasic A.φ) := A.ts_mem D hD 0 hR'.1
  have hle : pairSpan (sBasic A.φ)
      ≤ (Submodule.span ℂ (Set.range A.Yρ)).map (tsL (0 : Fin (n + 1))) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨ρ, rfl⟩
    show sBasic A.φ ρ ∈ (Submodule.span ℂ (Set.range A.Yρ)).map (tsL (0 : Fin (n + 1)))
    refine Submodule.mem_map.mpr
      ⟨A.Yρ ρ, Submodule.subset_span (Set.mem_range_self ρ), ?_⟩
    funext G z
    exact A.Yρ_tsingle_zero ρ G z
  obtain ⟨Y, hY, hYe⟩ := Submodule.mem_map.mp (hle hlam)
  have hYG : ∀ (G : MvPolynomial (Fin n × Fin k) (Polynomial ℚ)) (z : ℂ),
      Y (tsingle (0 : Fin (n + 1)) G) z = R (tsingle (0 : Fin (n + 1)) G) z :=
    fun G z => congrFun (congrFun hYe G) z
  refine ⟨Y, ?_, hYG⟩
  show Y ∈ Submodule.span ℂ (Set.range A.Yρ) ⊓ vanishAt1 (A.Tset D)
  refine Submodule.mem_inf.mpr ⟨hY, (mem_vanishAt1 _ _).mpr (fun P hP => ?_)⟩
  have hP' : P ∈ Wmod n k D
      ∧ ∀ κ : Fin (n + 1), ∀ z ∈ Disc, polyPair A.cC A.φ (P κ) z = 0 := hP
  have hpair := (A.frame D hD).isPairing (A.Ysp_le_pairSpan D hD hY)
  have hstar : ∀ (i : Fin n) (G : MvPolynomial (Fin n × Fin k) (Polynomial ℚ)),
      Y (tsingle i.succ G) 1
        = ∑ l, A.ξ l * Y (tsingle (0 : Fin (n + 1)) (MvPolynomial.X (i, l) * G)) 1 :=
    A.Ysp_le_star hY
  have hG0 : P 0 ∈ orbSet A.cC A.φ D := ⟨homog_zero hP'.1, hP'.2 0⟩
  have hT0 : tsingle (0 : Fin (n + 1)) (P 0) ∈ (A.frame D hD).T :=
    A.tsingle_mem_T D hD 0 (tdeg_zero D n) hG0
  have hTi : ∀ (i : Fin n) (l : Fin k),
      tsingle (0 : Fin (n + 1))
        ((MvPolynomial.X (i, l) : MvPolynomial (Fin n × Fin k) (Polynomial ℚ)) * P i.succ)
        ∈ (A.frame D hD).T :=
    fun i l => A.tsingle_mem_T D hD 0 (tdeg_zero D n) (A.X_mul_orb D hD i l hP)
  have t0 : Y (tsingle (0 : Fin (n + 1)) (P 0)) 1 = 0 :=
    (hYG (P 0) 1).trans (hR'.2 (tsingle (0 : Fin (n + 1)) (P 0)) hT0)
  have ti : ∀ i : Fin n, Y (tsingle i.succ (P i.succ)) 1 = 0 := by
    intro i
    rw [hstar i (P i.succ)]
    refine Finset.sum_eq_zero (fun l _ => ?_)
    have h3 : Y (tsingle (0 : Fin (n + 1))
        ((MvPolynomial.X (i, l) : MvPolynomial (Fin n × Fin k) (Polynomial ℚ)) * P i.succ)) 1
        = 0 :=
      (hYG _ 1).trans (hR'.2 (tsingle (0 : Fin (n + 1))
        ((MvPolynomial.X (i, l) : MvPolynomial (Fin n × Fin k) (Polynomial ℚ)) * P i.succ))
        (hTi i l))
    rw [h3, mul_zero]
  show Y P 1 = 0
  rw [pair_split hpair P 1, t0, zero_add]
  exact Finset.sum_eq_zero (fun i _ => ti i)

/-- **The dual family in `F`.** -/
theorem F_dual {θ : ℕ} (C0 : Fin θ → Tup n k) (hC0 : ∀ b, C0 b ∈ A.N0 D hD)
    (hD1 : ∀ w : Fin θ → ℂ, ∃ R ∈ Rsp (A.frame D hD).basic ((A.frame D hD).T : Set (Tup n k)),
      ∀ b, R (C0 b) 1 = w b) (w : Fin θ → ℂ) :
    ∃ Y ∈ (A.frame D hD).F, ∀ b, Y (C0 b) 1 = w b := by
  obtain ⟨R, hR, hRw⟩ := hD1 w
  obtain ⟨Y, hY, hYG⟩ := A.F_lift D hD hR
  refine ⟨Y, hY, fun b => ?_⟩
  exact ((A.val_N0 D hD (A.frame_hF D hD hY) (C0 b) (hC0 b)).trans (hYG (C0 b 0) 1)).trans
    ((A.val_N0 D hD hR (C0 b) (hC0 b)).symm.trans (hRw b))

/-- **Separation.** An element of `F` which vanishes at `1` on generators of `N0` modulo `T`
vanishes on `W`. -/
theorem F_sep {θ : ℕ} (C0 : Fin θ → Tup n k)
    (hgen : ∀ a ∈ A.N0 D hD, ∃ p : Fin θ → Polynomial ℚ,
      a - ∑ b, p b • C0 b ∈ (A.frame D hD).T)
    {Y : Tup n k → ℂ → ℂ} (hY : Y ∈ (A.frame D hD).F) (h0 : ∀ b, Y (C0 b) 1 = 0) :
    ∀ a ∈ (A.frame D hD).W, ∀ z ∈ Disc, Y a z = 0 := by
  have hYR := A.frame_hF D hD hY
  have hYR' := (mem_Rsp _ _ Y).mp hYR
  have hpair := (A.frame D hD).isPairing hYR'.1
  have hY' : Y ∈ Submodule.span ℂ (Set.range A.Yρ) ⊓ vanishAt1 (A.Tset D) := hY
  have hstar : ∀ (i : Fin n) (G : MvPolynomial (Fin n × Fin k) (Polynomial ℚ)),
      Y (tsingle i.succ G) 1
        = ∑ l, A.ξ l * Y (tsingle (0 : Fin (n + 1)) (MvPolynomial.X (i, l) * G)) 1 :=
    A.Ysp_le_star (Submodule.mem_inf.mp hY').1
  have step1 : ∀ G : MvPolynomial (Fin n × Fin k) (Polynomial ℚ), G.IsHomogeneous D →
      Y (tsingle (0 : Fin (n + 1)) G) 1 = 0 := by
    intro G hG
    obtain ⟨p, hp⟩ := hgen _ (A.tsingle0_mem_N0 D hD G hG)
    have h1 : Y (tsingle (0 : Fin (n + 1)) G - ∑ b, p b • C0 b) 1 = 0 :=
      hYR'.2 (tsingle (0 : Fin (n + 1)) G - ∑ b, p b • C0 b) hp
    have h2 := hpair.add (tsingle (0 : Fin (n + 1)) G - ∑ b, p b • C0 b) (∑ b, p b • C0 b) 1
    rw [sub_add_cancel, h1, zero_add, hpair.sum_smul p C0 1] at h2
    rw [h2]
    exact Finset.sum_eq_zero (fun b _ => by rw [h0 b, mul_zero])
  have step2 : ∀ a ∈ Wmod n k D, Y a 1 = 0 := by
    intro a ha
    rw [pair_split hpair a 1, step1 (a 0) (homog_zero ha), zero_add]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [hstar i (a i.succ)]
    exact Finset.sum_eq_zero (fun l _ => by
      rw [step1 _ (homog_X_mul hD ha i l), mul_zero])
  have hR3 : Y ∈ Rsp (A.frame D hD).basic ((A.frame D hD).W : Set (Tup n k)) := by
    refine (mem_Rsp _ _ Y).mpr ⟨hYR'.1, fun a ha => ?_⟩
    have ha' : a ∈ Wmod n k D := by
      rw [← A.frame_W D hD]
      exact ha
    exact step2 a ha'
  exact (A.frame D hD).vanish_of_mem_Rsp (le_refl _) (A.frame D hD).hWδ hR3

end CData

end EFun

end
