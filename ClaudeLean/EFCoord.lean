-- Formula (5.1).  For the data with the E-functions f:
--   for Y in the span of the Y_ρ and z in the disc,
--       Y(0,…,G,…,0)(z)  [G in the component i ≥ 1]  =  ∑_l f_l(z) · Y(t^(i)_l G, 0, …, 0)(z);
--   with C0_b a basis of N0 modulo T:  for P in W there are series e_b in the class EG with
--       Y(P)(z) = ∑_b e_b(z) · Y(C0_b)(z)      for all Y in F, z in the disc.
import Mathlib
import ClaudeLean.EFN0
import ClaudeLean.EFBridge
import ClaudeLean.EFSiegelB

set_option linter.deprecated false

noncomputable section

namespace EFun

/-! ### Sums of two series -/

theorem cc_add (g1 g2 : PowerSeries ℚ) (N : ℕ) : cc (g1 + g2) N = cc g1 N + cc g2 N := by
  unfold cc
  rw [map_add, Rat.cast_add]

theorem AbsConv.add {g1 g2 : PowerSeries ℚ} (h1 : AbsConv g1) (h2 : AbsConv g2) :
    AbsConv (g1 + g2) := by
  intro z
  have hs : Summable fun N : ℕ => ‖cc g1 N * z ^ N‖ + ‖cc g2 N * z ^ N‖ := (h1 z).add (h2 z)
  refine Summable.of_nonneg_of_le (fun N => norm_nonneg _) (fun N => ?_) hs
  rw [cc_add, add_mul]
  exact norm_add_le _ _

theorem efun_add {g1 g2 : PowerSeries ℚ} (h1 : AbsConv g1) (h2 : AbsConv g2) (z : ℂ) :
    efun (g1 + g2) z = efun g1 z + efun g2 z := by
  have h : HasSum (fun N : ℕ => cc g1 N * z ^ N + cc g2 N * z ^ N) (efun g1 z + efun g2 z) :=
    (h1.hasSum z).add (h2.hasSum z)
  have e : (fun N : ℕ => cc (g1 + g2) N * z ^ N)
      = fun N : ℕ => cc g1 N * z ^ N + cc g2 N * z ^ N := by
    funext N
    rw [cc_add, add_mul]
  have h3 : HasSum (fun N : ℕ => cc (g1 + g2) N * z ^ N) (efun g1 z + efun g2 z) := by
    rw [e]
    exact h
  exact h3.tsum_eq

/-- A rearrangement of finite sums. -/
theorem sum_rearrange {θ n k : ℕ} (a0 : Fin θ → ℂ) (a : Fin n → Fin k → Fin θ → ℂ)
    (φ : Fin k → ℂ) (y : Fin θ → ℂ) :
    ∑ b, a0 b * y b + ∑ i, ∑ l, φ l * ∑ b, a i l b * y b
      = ∑ b, (a0 b + ∑ i, ∑ l, a i l b * φ l) * y b := by
  have e1 : ∀ b, (a0 b + ∑ i, ∑ l, a i l b * φ l) * y b
      = a0 b * y b + ∑ i, ∑ l, φ l * (a i l b * y b) := by
    intro b
    rw [add_mul, Finset.sum_mul]
    refine congrArg (fun t => a0 b * y b + t) (Finset.sum_congr rfl (fun i _ => ?_))
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun l _ => by ring)
  have eR : ∑ b, (a0 b + ∑ i, ∑ l, a i l b * φ l) * y b
      = ∑ b, a0 b * y b + ∑ b, ∑ i, ∑ l, φ l * (a i l b * y b) :=
    (Finset.sum_congr rfl (fun b _ => e1 b)).trans Finset.sum_add_distrib
  have s1 : ∑ b, ∑ i, ∑ l, φ l * (a i l b * y b) = ∑ i, ∑ b, ∑ l, φ l * (a i l b * y b) :=
    Finset.sum_comm
  have s2 : ∀ i, ∑ b, ∑ l, φ l * (a i l b * y b) = ∑ l, ∑ b, φ l * (a i l b * y b) :=
    fun i => Finset.sum_comm
  have s3 : ∀ i l, ∑ b, φ l * (a i l b * y b) = φ l * ∑ b, a i l b * y b :=
    fun i l => (Finset.mul_sum _ _ _).symm
  have s4 : ∑ i, ∑ l, φ l * ∑ b, a i l b * y b = ∑ b, ∑ i, ∑ l, φ l * (a i l b * y b) :=
    (Finset.sum_congr rfl (fun i _ =>
      (Finset.sum_congr rfl (fun l _ => (s3 i l).symm)).trans (s2 i).symm)).trans s1.symm
  exact (congrArg (fun t => ∑ b, a0 b * y b + t) s4).trans eR.symm

namespace SData

variable {n m : ℕ} (B : SData n m)

/-- `φ(z) f(z) = ξ` on the disc. -/
theorem phi_f {z : ℂ} (hz : z ∈ Disc) (j : Fin (m + 1)) :
    ∑ l, B.A.φ z j l * efun (B.f l) z = B.A.ξ j := by
  have h := phi_mulVec_fvec B.f B.hf B.A.S0 B.A.i0 B.hS B.A.φ B.A.hφ1 B.A.hφ hz
  have h2 : (B.A.φ z).mulVec (fvec B.f z) j = fvec B.f 1 j := congrFun h j
  rw [B.hξ j]
  exact h2

/-- The functions `Y` with
`Y(0,…,G,…,0)(z) = ∑_l f_l(z) Y(t^(i)_l G, 0, …, 0)(z)` on the disc. -/
def starSubZ : Submodule ℂ (Tup n (m + 1) → ℂ → ℂ) where
  carrier := {Y | ∀ z ∈ Disc, ∀ (i : Fin n)
    (G : MvPolynomial (Fin n × Fin (m + 1)) (Polynomial ℚ)),
    Y (tsingle i.succ G) z
      = ∑ l, efun (B.f l) z * Y (tsingle (0 : Fin (n + 1)) (MvPolynomial.X (i, l) * G)) z}
  add_mem' := by
    intro Y1 Y2 h1 h2 z hz i G
    have h1' : ∀ z ∈ Disc, ∀ (i : Fin n)
        (G : MvPolynomial (Fin n × Fin (m + 1)) (Polynomial ℚ)),
        Y1 (tsingle i.succ G) z
          = ∑ l, efun (B.f l) z
              * Y1 (tsingle (0 : Fin (n + 1)) (MvPolynomial.X (i, l) * G)) z := h1
    have h2' : ∀ z ∈ Disc, ∀ (i : Fin n)
        (G : MvPolynomial (Fin n × Fin (m + 1)) (Polynomial ℚ)),
        Y2 (tsingle i.succ G) z
          = ∑ l, efun (B.f l) z
              * Y2 (tsingle (0 : Fin (n + 1)) (MvPolynomial.X (i, l) * G)) z := h2
    show Y1 (tsingle i.succ G) z + Y2 (tsingle i.succ G) z
      = ∑ l, efun (B.f l) z
          * (Y1 (tsingle (0 : Fin (n + 1)) (MvPolynomial.X (i, l) * G)) z
            + Y2 (tsingle (0 : Fin (n + 1)) (MvPolynomial.X (i, l) * G)) z)
    rw [h1' z hz i G, h2' z hz i G, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun l _ => (mul_add _ _ _).symm)
  zero_mem' := by
    intro z _ i G
    show (0 : ℂ) = ∑ l, efun (B.f l) z * (0 : ℂ)
    exact (Finset.sum_eq_zero (fun l _ => mul_zero _)).symm
  smul_mem' := by
    intro a Y h z hz i G
    have h' : ∀ z ∈ Disc, ∀ (i : Fin n)
        (G : MvPolynomial (Fin n × Fin (m + 1)) (Polynomial ℚ)),
        Y (tsingle i.succ G) z
          = ∑ l, efun (B.f l) z
              * Y (tsingle (0 : Fin (n + 1)) (MvPolynomial.X (i, l) * G)) z := h
    show a * Y (tsingle i.succ G) z
      = ∑ l, efun (B.f l) z
          * (a * Y (tsingle (0 : Fin (n + 1)) (MvPolynomial.X (i, l) * G)) z)
    rw [h' z hz i G, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun l _ => mul_left_comm _ _ _)

theorem Ysp_le_starZ : Submodule.span ℂ (Set.range B.A.Yρ) ≤ B.starSubZ := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨ρ, rfl⟩
  show ∀ z ∈ Disc, ∀ (i : Fin n) (G : MvPolynomial (Fin n × Fin (m + 1)) (Polynomial ℚ)),
    B.A.Yρ ρ (tsingle i.succ G) z
      = ∑ l, efun (B.f l) z
          * B.A.Yρ ρ (tsingle (0 : Fin (n + 1)) (MvPolynomial.X (i, l) * G)) z
  intro z hz i G
  have e : ∀ l, B.A.Yρ ρ (tsingle (0 : Fin (n + 1)) (MvPolynomial.X (i, l) * G)) z
      = curve2 ρ B.A.φ z (i, l) * polyPair ρ B.A.φ G z := fun l => by
    rw [B.A.Yρ_tsingle_zero ρ _ z, polyPair_mul, polyPair_X]
  have e2 : ∑ l, efun (B.f l) z
        * B.A.Yρ ρ (tsingle (0 : Fin (n + 1)) (MvPolynomial.X (i, l) * G)) z
      = (∑ l, efun (B.f l) z * curve2 ρ B.A.φ z (i, l)) * polyPair ρ B.A.φ G z := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun l _ => by rw [e l]; ring)
  have e3 : ∑ l, efun (B.f l) z * curve2 ρ B.A.φ z (i, l) = ∑ j, ρ i j * B.A.ξ j := by
    have e4 : ∑ l, efun (B.f l) z * curve2 ρ B.A.φ z (i, l)
        = ∑ l, ∑ j, ρ i j * (B.A.φ z j l * efun (B.f l) z) :=
      Finset.sum_congr rfl (fun l _ => by
        show efun (B.f l) z * ∑ j, ρ i j * B.A.φ z j l
          = ∑ j, ρ i j * (B.A.φ z j l * efun (B.f l) z)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring))
    have e5 : ∑ l, ∑ j, ρ i j * (B.A.φ z j l * efun (B.f l) z)
        = ∑ j, ∑ l, ρ i j * (B.A.φ z j l * efun (B.f l) z) := Finset.sum_comm
    have e6 : ∑ j, ∑ l, ρ i j * (B.A.φ z j l * efun (B.f l) z) = ∑ j, ρ i j * B.A.ξ j :=
      Finset.sum_congr rfl (fun j _ => by rw [← Finset.mul_sum, B.phi_f hz j])
    exact e4.trans (e5.trans e6)
  rw [B.A.Yρ_tsingle_succ ρ i G z, e2, e3]

/-- **Formula (5.1).** -/
theorem exists_coords (D : ℕ) (hD : 2 ≤ D) (hc : ∃ i l, B.A.c i l ≠ 0) :
    ∃ (θ : ℕ) (C0 : Fin θ → Tup n (m + 1)),
      (∀ b, C0 b ∈ (B.A.frame D hD).W) ∧
      (∀ w : Fin θ → ℂ, ∃ Y ∈ (B.A.frame D hD).F, ∀ b, Y (C0 b) 1 = w b) ∧
      (∀ Y ∈ (B.A.frame D hD).F, (∀ b, Y (C0 b) 1 = 0) →
        ∀ a ∈ (B.A.frame D hD).W, ∀ z ∈ Disc, Y a z = 0) ∧
      (∀ P ∈ (B.A.frame D hD).W, ∃ e : Fin θ → PowerSeries ℚ, (∀ b, EG (e b)) ∧
        ∀ Y ∈ (B.A.frame D hD).F, ∀ z ∈ Disc,
          Y P z = ∑ b, efun (e b) z * Y (C0 b) z) := by
  have hadm := B.A.N0_adm D hD hc
  obtain ⟨S0⟩ := (B.A.frame D hD).exists_quo hadm
  have hD1 := B.A.frame_d1 D hD S0 hadm
  refine ⟨S0.r, S0.C, fun b => (Frame.IsAdm.le_W (B.A.frame D hD) hadm) (S0.hC b),
    fun w => B.A.F_dual D hD S0.C S0.hC hD1 w,
    fun Y hY h0 => B.A.F_sep D hD S0.C S0.hgen hY h0, ?_⟩
  intro P hP
  have hPW : P ∈ Wmod n (m + 1) D := by
    rw [← B.A.frame_W D hD]
    exact hP
  obtain ⟨x0, hx0⟩ := S0.hgen _ (B.A.tsingle0_mem_N0 D hD (P 0) (homog_zero hPW))
  choose x hx using fun (i : Fin n) (l : Fin (m + 1)) =>
    S0.hgen _ (B.A.tsingle0_mem_N0 D hD
      ((MvPolynomial.X (i, l) : MvPolynomial (Fin n × Fin (m + 1)) (Polynomial ℚ)) * P i.succ)
      (homog_X_mul hD hPW i l))
  have hac : ∀ (b : Fin S0.r) (i : Fin n) (l : Fin (m + 1)),
      AbsConv ((x i l b : PowerSeries ℚ) * B.f l) :=
    fun b i l => (absConv_poly _).mul (absConv_of_isEFunction _ (B.hf l))
  have haci : ∀ (b : Fin S0.r) (i : Fin n),
      AbsConv (∑ l, (x i l b : PowerSeries ℚ) * B.f l) :=
    fun b i => AbsConv.sum _ _ (fun l _ => hac b i l)
  have hacall : ∀ b : Fin S0.r, AbsConv (∑ i, ∑ l, (x i l b : PowerSeries ℚ) * B.f l) :=
    fun b => AbsConv.sum _ _ (fun i _ => haci b i)
  refine ⟨fun b => (x0 b : PowerSeries ℚ) + ∑ i, ∑ l, (x i l b : PowerSeries ℚ) * B.f l,
    fun b => (EG.poly _).add (EG.sum _ _ (fun i _ => EG.sum _ _
      (fun l _ => EG.poly_mul _ (B.hf l).eg))), ?_⟩
  intro Y hY z hz
  have hYR := B.A.frame_hF D hD hY
  have hYR' := (mem_Rsp _ _ Y).mp hYR
  have hpair := (B.A.frame D hD).isPairing hYR'.1
  have hvan : ∀ a ∈ (B.A.frame D hD).T, Y a z = 0 := fun a ha =>
    (B.A.frame D hD).vanish_of_mem_Rsp (B.A.frame D hD).T_le_W (B.A.frame D hD).T_stable hYR
      a ha z hz
  have key : ∀ (G : MvPolynomial (Fin n × Fin (m + 1)) (Polynomial ℚ))
      (p : Fin S0.r → Polynomial ℚ),
      tsingle (0 : Fin (n + 1)) G - ∑ b, p b • S0.C b ∈ (B.A.frame D hD).T →
      Y (tsingle (0 : Fin (n + 1)) G) z
        = ∑ b, Polynomial.eval₂ (algebraMap ℚ ℂ) z (p b) * Y (S0.C b) z := by
    intro G p hp
    have h0 := hvan _ hp
    have h1 := hpair.add (tsingle (0 : Fin (n + 1)) G - ∑ b, p b • S0.C b)
      (∑ b, p b • S0.C b) z
    rw [sub_add_cancel, h0, zero_add] at h1
    exact h1.trans (hpair.sum_smul p S0.C z)
  have hY' : Y ∈ Submodule.span ℂ (Set.range B.A.Yρ) ⊓ vanishAt1 (B.A.Tset D) := hY
  have hstar : ∀ z ∈ Disc, ∀ (i : Fin n)
      (G : MvPolynomial (Fin n × Fin (m + 1)) (Polynomial ℚ)),
      Y (tsingle i.succ G) z
        = ∑ l, efun (B.f l) z
            * Y (tsingle (0 : Fin (n + 1)) (MvPolynomial.X (i, l) * G)) z :=
    B.Ysp_le_starZ (Submodule.mem_inf.mp hY').1
  have he : ∀ b : Fin S0.r,
      efun ((x0 b : PowerSeries ℚ) + ∑ i, ∑ l, (x i l b : PowerSeries ℚ) * B.f l) z
        = Polynomial.eval₂ (algebraMap ℚ ℂ) z (x0 b)
          + ∑ i, ∑ l, Polynomial.eval₂ (algebraMap ℚ ℂ) z (x i l b) * efun (B.f l) z := by
    intro b
    have h1 : efun ((x0 b : PowerSeries ℚ) + ∑ i, ∑ l, (x i l b : PowerSeries ℚ) * B.f l) z
        = efun (x0 b : PowerSeries ℚ) z
          + efun (∑ i, ∑ l, (x i l b : PowerSeries ℚ) * B.f l) z :=
      efun_add (absConv_poly _) (hacall b) z
    have h2 : efun (∑ i, ∑ l, (x i l b : PowerSeries ℚ) * B.f l) z
        = ∑ i, efun (∑ l, (x i l b : PowerSeries ℚ) * B.f l) z :=
      efun_sum Finset.univ (fun i => ∑ l, (x i l b : PowerSeries ℚ) * B.f l)
        (fun i _ => haci b i) z
    have h3 : ∀ i : Fin n, efun (∑ l, (x i l b : PowerSeries ℚ) * B.f l) z
        = ∑ l, Polynomial.eval₂ (algebraMap ℚ ℂ) z (x i l b) * efun (B.f l) z := by
      intro i
      have h4 : efun (∑ l, (x i l b : PowerSeries ℚ) * B.f l) z
          = ∑ l, efun ((x i l b : PowerSeries ℚ) * B.f l) z :=
        efun_sum Finset.univ (fun l => (x i l b : PowerSeries ℚ) * B.f l)
          (fun l _ => hac b i l) z
      refine h4.trans (Finset.sum_congr rfl (fun l _ => ?_))
      rw [efun_mul (absConv_poly _) (absConv_of_isEFunction _ (B.hf l)), efun_poly]
    rw [h1, efun_poly, h2]
    exact congrArg (fun t => Polynomial.eval₂ (algebraMap ℚ ℂ) z (x0 b) + t)
      (Finset.sum_congr rfl (fun i _ => h3 i))
  have t0 : Y (tsingle (0 : Fin (n + 1)) (P 0)) z
      = ∑ b, Polynomial.eval₂ (algebraMap ℚ ℂ) z (x0 b) * Y (S0.C b) z := key (P 0) x0 hx0
  have ti : ∀ i : Fin n, Y (tsingle i.succ (P i.succ)) z
      = ∑ l, efun (B.f l) z
          * ∑ b, Polynomial.eval₂ (algebraMap ℚ ℂ) z (x i l b) * Y (S0.C b) z := by
    intro i
    refine (hstar z hz i (P i.succ)).trans (Finset.sum_congr rfl (fun l _ => ?_))
    rw [key _ (x i l) (hx i l)]
  have hsplit := pair_split hpair P z
  rw [hsplit, t0, Finset.sum_congr rfl (fun i _ => ti i)]
  refine (sum_rearrange (fun b => Polynomial.eval₂ (algebraMap ℚ ℂ) z (x0 b))
    (fun i l b => Polynomial.eval₂ (algebraMap ℚ ℂ) z (x i l b)) (fun l => efun (B.f l) z)
    (fun b => Y (S0.C b) z)).trans (Finset.sum_congr rfl (fun b _ => ?_))
  exact congrArg (fun t => t * Y (S0.C b) z) (he b).symm

end SData

end EFun

end
