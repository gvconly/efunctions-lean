-- The end of the proof.
--   Frame.Quo.vanish_of_C : a pairing vanishing on T and at 1 on the C_i vanishes on N* (on the disc);
--   SData.forms : the package of linear forms for the frame of the construction (no frames in the statement);
--   measure_of_forms : dichotomy (the forms span ℚ^(n+1)) and the final choice of the parameter;
--   measure_pos, measure_zero, main_goal : `MainGoal`.
import Mathlib
import ClaudeLean.EFForms
import ClaudeLean.EFAnal
import ClaudeLean.EFEnd0
import ClaudeLean.EFCoord
import ClaudeLean.EFSlopeB
import ClaudeLean.EFFrame4

set_option linter.deprecated false

noncomputable section

namespace EFun

theorem SmallForms.mono {d r T : ℕ} {ϑ : Fin d → ℂ} {m : Fin r → Fin d → ℚ}
    {b : Fin T → Fin d → ℤ} {H ε H' ε' : ℝ} (h : SmallForms d ϑ r m T b H ε) (hH : H ≤ H')
    (hε : ε ≤ ε') : SmallForms d ϑ r m T b H' ε' :=
  ⟨h.mem, h.span, fun k ι => (h.size k ι).trans hH, fun k => (h.small k).trans hε⟩

namespace Frame

namespace Quo

variable {M : Type} [AddCommGroup M] [Module (Polynomial ℚ) M] {X : Frame M}
variable {Ns : Submodule (Polynomial ℚ) M} (S : X.Quo Ns)

theorem vanish_of_C (hN : X.IsAdm Ns) {R : M → ℂ → ℂ} (hR : R ∈ Rsp X.basic (X.T : Set M))
    (hC : ∀ i, R (S.C i) 1 = 0) : ∀ a ∈ Ns, ∀ z ∈ Disc, R a z = 0 :=
  X.vanish_of_mem_Rsp (IsAdm.le_W X hN) (IsAdm.stable X hN) (S.mem_Rsp_Ns hR hC)

end Quo

end Frame

namespace SData

variable {n m : ℕ} (B : SData n m)

/-- **The linear forms of the construction** (the frame does not appear in the statement). -/
theorem forms (hθ : B.A.Indep) (hc : ∃ i l, B.A.c i l ≠ 0) (hM : MultiplicityInput)
    (ε0 : ℝ) (hε0 : 0 < ε0) :
    ∃ (r e s c1 : ℕ) (Mq : Fin (n + 1) → Fin r → ℚ), 1 ≤ e ∧ 1 ≤ s ∧
      (1 + (n : ℝ) * (1 - ε0)) * (e : ℝ) ≤ (r : ℝ) ∧ (∃ i, (fun κ => Mq κ i) ≠ 0) ∧
      ∃ (c2 dB dβ C0s C1 : ℕ) (ρ A1 A2 : ℝ), 0 < ρ ∧ ρ < 1 ∧ 1 ≤ dB ∧ 1 ≤ dβ ∧ 1 ≤ C0s ∧
        1 ≤ C1 ∧ 0 ≤ A1 ∧ 0 ≤ A2 ∧
        ∀ (M0 K Q : ℕ), 1 ≤ M0 → 1 ≤ K → 1 ≤ Q →
          e * K * Q + e * M0 ≤ r * M0 * Q →
          M0 * r * s + (c1 + 1) * e * s + e * s * c2 ≤ e * s * K + M0 →
          M0 * r + e * c2 + c1 + 1 ≤ e * K + M0 →
          ∃ (T : ℕ) (b : Fin T → Fin (n + 1) → ℤ),
            T + e * K ≤ M0 * r + e * c2 + c1 ∧
            SmallForms (n + 1) B.A.θ r (fun i κ => Mq κ i) T b
              ((((M0 - 1).factorial * dB ^ T * dβ : ℕ) : ℝ)
                * ((T.factorial : ℝ) * (A1 * ((C0s ^ (M0 * Q) : ℕ) : ℝ)) / ρ ^ T))
              ((((M0 - 1).factorial * dB ^ T * dβ : ℕ) : ℝ)
                * ((T.factorial : ℝ) * (A2 * ((M0 * C0s ^ (M0 * Q) : ℕ) : ℝ)
                    * ((C1 : ℝ) ^ K / (K.factorial : ℝ))) / ρ ^ T)) := by
  obtain ⟨D, hD, Ns, S, c1, hN, _, _, hZ, he, hslope⟩ :=
    B.A.system_slope hθ hc B.hφN hM ε0 hε0
  have hX := B.A.frame_ok D hD hθ hc
  have hNil := B.A.frame_nil D hD B.hφN
  obtain ⟨θ0, C0, _, hdual, hsep, hcoord⟩ := B.exists_coords D hD hc
  have hNW := Frame.IsAdm.le_W (B.A.frame D hD) hN
  have hNT : ¬ Ns ≤ (B.A.frame D hD).T := hN.2
  obtain ⟨Mq, hMqdef⟩ : ∃ Mq : Fin (n + 1) → Fin S.r → ℚ,
      Mq = fun κ i => MvPolynomial.eval (fun x : Fin n × Fin (m + 1) => B.A.c x.1 x.2)
        (MvPolynomial.map (Polynomial.evalRingHom 1) (S.C i κ)) := ⟨_, rfl⟩
  have hMq : ∀ κ i, B.A.β κ (S.C i) 1 = algebraMap ℚ ℂ (Mq κ i) := by
    intro κ i
    rw [hMqdef]
    exact polyPair_rat B.A.c B.A.φ B.A.hφ1 (S.C i κ)
  have hYcβ : ∀ i, B.A.Yρ B.A.cC (S.C i) 1 = ∑ κ, B.A.θ κ * B.A.β κ (S.C i) 1 := by
    intro i
    have h1 : B.A.Yρ B.A.cC (S.C i) 1
        = B.A.β 0 (S.C i) 1 + ∑ j : Fin n, B.A.θ j.succ * B.A.β j.succ (S.C i) 1 := rfl
    exact h1.trans (by rw [Fin.sum_univ_succ, B.A.θ_zero, one_mul])
  have hm : ∃ i, (fun κ => Mq κ i) ≠ 0 := by
    by_contra hall
    have hzero : ∀ κ i, Mq κ i = 0 := by
      intro κ i
      by_contra hne
      exact hall ⟨i, fun h0 => hne (congrFun h0 κ)⟩
    have hβC : ∀ κ i, B.A.β κ (S.C i) 1 = 0 := by
      intro κ i
      rw [hMq κ i, hzero κ i, map_zero]
    apply hNT
    intro a ha
    have hW : a ∈ Wmod n (m + 1) D := by
      have h5 : a ∈ (B.A.frame D hD).W := hNW ha
      rw [B.A.frame_W D hD] at h5
      exact h5
    have hT : a ∈ Wmod n (m + 1) D
        ∧ ∀ κ : Fin (n + 1), ∀ z ∈ Disc, polyPair B.A.cC B.A.φ (a κ) z = 0 :=
      ⟨hW, fun κ z hz => S.vanish_of_C hN (B.A.β_mem_Rsp D hD κ) (hβC κ) a ha z hz⟩
    exact (B.A.mem_frame_T D hD a).mpr hT
  have hs : 1 ≤ (B.A.frame D hD).s := le_trans he ((B.A.frame D hD).eN_le Ns)
  exact ⟨S.r, (B.A.frame D hD).eN Ns, (B.A.frame D hD).s, c1, Mq, he, hs, hslope, hm,
    (B.A.frame D hD).forms_package hX hNil S hN c1 hZ he C0 hdual hsep hcoord
      (fun κ => B.A.β κ) (fun κ => B.A.β_mem_Rsp D hD κ) B.A.θ (B.A.Yρ B.A.cC)
      (B.A.Yc_mem_F D hD) hYcβ Mq hMq⟩

end SData

/-- **The dichotomy and the end**, from the package of linear forms. -/
theorem measure_of_forms {n : ℕ} (hn : 1 ≤ n) (θ : Fin (n + 1) → ℂ) (hθ : IndepQ θ) (ε : ℝ)
    (hε : 0 < ε)
    (hforms : ∀ ε0 : ℝ, 0 < ε0 →
      ∃ (r e s c1 : ℕ) (Mq : Fin (n + 1) → Fin r → ℚ), 1 ≤ e ∧ 1 ≤ s ∧
        (1 + (n : ℝ) * (1 - ε0)) * (e : ℝ) ≤ (r : ℝ) ∧ (∃ i, (fun κ => Mq κ i) ≠ 0) ∧
        ∃ (c2 dB dβ C0s C1 : ℕ) (ρ A1 A2 : ℝ), 0 < ρ ∧ ρ < 1 ∧ 1 ≤ dB ∧ 1 ≤ dβ ∧ 1 ≤ C0s ∧
          1 ≤ C1 ∧ 0 ≤ A1 ∧ 0 ≤ A2 ∧
          ∀ (M0 K Q : ℕ), 1 ≤ M0 → 1 ≤ K → 1 ≤ Q →
            e * K * Q + e * M0 ≤ r * M0 * Q →
            M0 * r * s + (c1 + 1) * e * s + e * s * c2 ≤ e * s * K + M0 →
            M0 * r + e * c2 + c1 + 1 ≤ e * K + M0 →
            ∃ (T : ℕ) (b : Fin T → Fin (n + 1) → ℤ),
              T + e * K ≤ M0 * r + e * c2 + c1 ∧
              SmallForms (n + 1) θ r (fun i κ => Mq κ i) T b
                ((((M0 - 1).factorial * dB ^ T * dβ : ℕ) : ℝ)
                  * ((T.factorial : ℝ) * (A1 * ((C0s ^ (M0 * Q) : ℕ) : ℝ)) / ρ ^ T))
                ((((M0 - 1).factorial * dB ^ T * dβ : ℕ) : ℝ)
                  * ((T.factorial : ℝ) * (A2 * ((M0 * C0s ^ (M0 * Q) : ℕ) : ℝ)
                      * ((C1 : ℝ) ^ K / (K.factorial : ℝ))) / ρ ^ T))) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Fin (n + 1) → ℤ, x ≠ 0 → ∀ X : ℝ, 1 ≤ X →
      (∀ i, |((x i : ℤ) : ℝ)| ≤ X) →
      C * X ^ (-((n : ℝ) + ε)) ≤ ‖∑ i, ((x i : ℤ) : ℂ) * θ i‖ := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by
    intro h
    rw [h] at hnR
    norm_num at hnR
  -- the choice of δ
  have p1 : 0 ≤ ((n : ℝ) + 1) * (n : ℝ) := mul_nonneg (by linarith) (by linarith)
  have p2 : 0 ≤ ((n : ℝ) + 1) * ε := mul_nonneg (by linarith) hε.le
  obtain ⟨Den, hDen⟩ : ∃ Den : ℝ,
      Den = 3 * (n : ℝ) + ((n : ℝ) + 1) * (n : ℝ) + ((n : ℝ) + 1) * ε + 1 := ⟨_, rfl⟩
  have hDenpos : 0 < Den := by
    rw [hDen]
    linarith
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = ε / Den := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    rw [hδdef]
    exact div_pos hε hDenpos
  have hδDen : δ * Den = ε := by
    rw [hδdef, div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hDenpos.ne', mul_one]
  have hδDen' : δ * (3 * (n : ℝ) + ((n : ℝ) + 1) * (n : ℝ) + ((n : ℝ) + 1) * ε + 1) = ε := by
    rw [← hDen]
    exact hδDen
  have hnδ : ((n : ℝ) + 1) * δ < 1 := by
    by_contra h
    have h1 : 1 ≤ ((n : ℝ) + 1) * δ := not_lt.mp h
    have h2 := mul_le_mul_of_nonneg_right h1 hDenpos.le
    have h3 : ((n : ℝ) + 1) * δ * Den = ((n : ℝ) + 1) * ε := by rw [mul_assoc, hδDen]
    rw [h3, hDen] at h2
    linarith
  have hδhalf : δ ≤ 1 / 2 := by
    have h : 2 * δ ≤ ((n : ℝ) + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
    linarith
  have hE : (1 + δ) * (1 + δ) * (n : ℝ) ≤ ((n : ℝ) + ε) * (1 - ((n : ℝ) + 1) * δ) :=
    delta_ineq (n : ℝ) ε δ hnR hδ (by linarith) hδDen'
  -- the forms for ε0 = δ/n
  obtain ⟨r, e, s, c1, Mq, he, hs, hslope, hm, c2, dB, dβ, C0s, C1, ρ, A1, A2, hρ0, hρ1, hdB,
    hdβ, hC0s, hC1, hA1, hA2, hpkg⟩ := hforms (δ / (n : ℝ)) (div_pos hδ (by linarith))
  have hslope' : (1 + (n : ℝ) - δ) * (e : ℝ) ≤ (r : ℝ) := by
    have e6 : (n : ℝ) * (δ / (n : ℝ)) = δ := by
      rw [div_eq_mul_inv, mul_comm δ, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
    have e5 : 1 + (n : ℝ) * (1 - δ / (n : ℝ)) = 1 + (n : ℝ) - δ := by
      have e7 : 1 + (n : ℝ) * (1 - δ / (n : ℝ)) = 1 + (n : ℝ) - (n : ℝ) * (δ / (n : ℝ)) := by
        ring
      rw [e7, e6]
    rw [e5] at hslope
    exact hslope
  obtain ⟨Q, M1, hQ, hnum⟩ := numerics n e r s c1 c2 dB dβ C0s C1 ρ A1 A2 δ hn he hs hdB hdβ
    hC0s hC1 hρ0 hρ1 hA1 hA2 hδ hδhalf hslope'
  have key : ∀ M : ℕ, M1 ≤ M → ∃ (T : ℕ) (b : Fin T → Fin (n + 1) → ℤ),
      SmallForms (n + 1) θ r (fun i κ => Mq κ i) T b (((M : ℝ) ^ M) ^ (1 + δ))
        (((M : ℝ) ^ M) ^ (-((n : ℝ) - 2 * δ))) := by
    intro M hM
    obtain ⟨K, hM1, hK1, hc1, hc2, hc3, hbnd⟩ := hnum M hM
    obtain ⟨T, b, hT, hS⟩ := hpkg M K Q hM1 hK1 hQ hc1 hc2 hc3
    obtain ⟨hH, hε'⟩ := hbnd T hT
    exact ⟨T, b, hS.mono hH hε'⟩
  -- the dichotomy
  have hfull : ∀ u : Fin (n + 1) → ℚ, (∀ i, ∑ κ, u κ * Mq κ i = 0) → u = 0 := by
    by_contra hnot
    have hex : ∃ u : Fin (n + 1) → ℚ, u ≠ 0
        ∧ ∀ i, ∑ κ, u κ * (fun i κ => Mq κ i) i κ = 0 := by
      by_contra hcon
      apply hnot
      intro u hu
      by_contra hne
      exact hcon ⟨u, hne, hu⟩
    obtain ⟨c, hc, hcb⟩ := transfer_sub (n + 1) θ hθ r (fun i κ => Mq κ i) hm hex
    have hγ : 0 < 1 - ((n : ℝ) + 1) * δ := by linarith
    have hc' : 0 < 1 / c := one_div_pos.mpr hc
    obtain ⟨H0, hH0⟩ := ExpAlpha.const_pow_le (1 / c + 2) (1 - ((n : ℝ) + 1) * δ)
      (by linarith) hγ
    obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = M1 + H0 + 1 := ⟨_, rfl⟩
    have hMM1 : M1 ≤ M := by omega
    have hMH0 : H0 ≤ M := by omega
    have hM1' : 1 ≤ M := by omega
    obtain ⟨T, b, hS⟩ := key M hMM1
    have h2 := hH0 M hMH0
    have h3 : 1 / c + 2 ≤ (1 / c + 2) ^ M := ExpAlpha.le_pow_self' _ (by linarith) M hM1'
    have hMR1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1'
    have hL1' : 1 ≤ (M : ℝ) ^ M := one_le_pow₀ hMR1
    obtain ⟨L, hL⟩ : ∃ L : ℝ, L = (M : ℝ) ^ M := ⟨_, rfl⟩
    rw [← hL] at hS h2 hL1'
    have hLpos : 0 < L := by linarith
    have hH1 : 1 ≤ L ^ (1 + δ) := Real.one_le_rpow hL1' (by linarith)
    have hε0' : 0 ≤ L ^ (-((n : ℝ) - 2 * δ)) := Real.rpow_nonneg hLpos.le _
    have h1 := hcb T b (L ^ (1 + δ)) (L ^ (-((n : ℝ) - 2 * δ))) hH1 hε0' hS
    have hcast : ((n + 1 - 2 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have h : n + 1 - 2 = n - 1 := by omega
      rw [h, Nat.cast_sub hn, Nat.cast_one]
    have e1 : (L ^ (1 + δ)) ^ (n + 1 - 2) = L ^ ((1 + δ) * ((n : ℝ) - 1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le, hcast]
    have e3 : -((n : ℝ) - 2 * δ) + (1 + δ) * ((n : ℝ) - 1) = -(1 - ((n : ℝ) + 1) * δ) := by ring
    have e2 : L ^ (-((n : ℝ) - 2 * δ)) * L ^ ((1 + δ) * ((n : ℝ) - 1))
        = (L ^ (1 - ((n : ℝ) + 1) * δ))⁻¹ := by
      rw [← Real.rpow_add hLpos, e3, Real.rpow_neg hLpos.le]
    rw [e1, e2] at h1
    have hLγ0 : 0 < L ^ (1 - ((n : ℝ) + 1) * δ) := Real.rpow_pos_of_pos hLpos _
    have hA : c * L ^ (1 - ((n : ℝ) + 1) * δ) ≤ 1 := by
      have h5 := mul_le_mul_of_nonneg_right h1 hLγ0.le
      rw [inv_mul_cancel₀ hLγ0.ne'] at h5
      exact h5
    have hB : c * (1 / c + 2) ≤ c * L ^ (1 - ((n : ℝ) + 1) * δ) :=
      mul_le_mul_of_nonneg_left (h3.trans h2) hc.le
    have hcc : c * (1 / c) = 1 := by
      rw [one_div]
      exact mul_inv_cancel₀ hc.ne'
    have hC : c * (1 / c + 2) = 1 + 2 * c := by
      have e7 : c * (1 / c + 2) = c * (1 / c) + 2 * c := by ring
      rw [e7, hcc]
    rw [hC] at hB
    linarith
  -- the endgame
  have hθ0 : θ 0 ≠ 0 := hθ.ne_zero 0
  have hn2 : 2 ≤ n + 1 := by omega
  have hcastN : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by rw [Nat.cast_add, Nat.cast_one]
  have hδn' : ((n + 1 : ℕ) : ℝ) * δ < 1 := by
    rw [hcastN]
    exact hnδ
  have hE' : (1 + δ) * (1 + δ) * (((n + 1 : ℕ) : ℝ) - 1)
      ≤ (((n + 1 : ℕ) : ℝ) - 1 + ε) * (1 - ((n + 1 : ℕ) : ℝ) * δ) := by
    have e5 : (n : ℝ) + 1 - 1 = (n : ℝ) := by ring
    rw [hcastN, e5]
    exact hE
  have hpk : ∀ H : ℕ, M1 + 1 ≤ H → ∃ (T : ℕ) (q : Fin T → Fin (n + 1) → ℤ),
      (∀ u : Fin (n + 1) → ℚ, (∀ k, ∑ i, u i * ((q k i : ℤ) : ℚ) = 0) → u = 0) ∧
      (∀ k i, |((q k i : ℤ) : ℝ)| ≤ ((H : ℝ) ^ H) ^ (1 + δ)) ∧
      (∀ k, ‖∑ i, ((q k i : ℤ) : ℂ) * θ i‖
        ≤ ((H : ℝ) ^ H) ^ (-(((n + 1 : ℕ) : ℝ) - 1 - 2 * δ))) := by
    intro H hH
    obtain ⟨T, b, hS⟩ := key H (by omega)
    have e5 : -(((n + 1 : ℕ) : ℝ) - 1 - 2 * δ) = -((n : ℝ) - 2 * δ) := by
      rw [hcastN]
      ring
    refine ⟨T, b, fun u hu => hfull u (hS.span u hu), hS.size, fun k => ?_⟩
    rw [e5]
    exact hS.small k
  obtain ⟨C, hC, hmeas⟩ := endgame_int hn2 θ 0 hθ0 δ ε hδ hδn' hE' (M1 + 1) hpk
  refine ⟨C, hC, fun x hx X hX hxX => ?_⟩
  have h := hmeas x hx X hX hxX
  have e5 : -(((n + 1 : ℕ) : ℝ) - 1 + ε) = -((n : ℝ) + ε) := by
    rw [hcastN]
    ring
  rw [e5] at h
  exact h

/-! ### The theorem -/

theorem abs_intCast_eq (z : ℤ) : |((z : ℤ) : ℝ)| = ((z.natAbs : ℕ) : ℝ) := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

theorem measure_pos (hSys : SystemInput) (hM : MultiplicityInput) {n : ℕ} (hn : 1 ≤ n) :
    Measure n := by
  intro g hg hInd ε hε
  obtain ⟨m, B, hθ, hc, hθval⟩ := exists_sdata hSys hn g hg hInd
  have hIndQ : IndepQ B.A.θ := fun q hq => hθ q
    ((Finset.sum_congr rfl (fun κ _ =>
      congrArg (fun t => B.A.θ κ * t) (eq_ratCast (algebraMap ℚ ℂ) (q κ)))).trans hq)
  obtain ⟨C, hC, hmeas⟩ := measure_of_forms hn B.A.θ hIndQ ε hε
    (fun ε0 hε0 => B.forms hθ hc hM ε0 hε0)
  refine ⟨C, hC, fun h hh => ?_⟩
  have hX1 : 1 ≤ height h := le_max_left _ _
  have hxX : ∀ i, |((h i : ℤ) : ℝ)| ≤ height h := by
    intro i
    have hsup : (((h i).natAbs : ℕ) : ℝ)
        ≤ ((Finset.univ.sup fun i => (h i).natAbs : ℕ) : ℝ) := by
      exact_mod_cast Finset.le_sup (f := fun i => (h i).natAbs) (Finset.mem_univ i)
    exact (le_of_eq (abs_intCast_eq (h i))).trans (hsup.trans (le_max_right _ _))
  have h1 := hmeas h hh (height h) hX1 hxX
  have e_sum : ∑ i, ((h i : ℤ) : ℂ) * B.A.θ i
      = (((((h 0 : ℤ) : ℝ) + ∑ i : Fin n, ((h i.succ : ℤ) : ℝ) * val1 (g i) : ℝ)) : ℂ) := by
    rw [Fin.sum_univ_succ, B.A.θ_zero, mul_one, Complex.ofReal_add, Complex.ofReal_sum,
      Complex.ofReal_intCast]
    exact congrArg (fun t => ((h 0 : ℤ) : ℂ) + t) (Finset.sum_congr rfl (fun i _ => by
      rw [Complex.ofReal_mul, Complex.ofReal_intCast, hθval i]))
  have e_exp : -((n : ℝ) + ε) = -(n : ℝ) - ε := by ring
  rw [e_sum, Complex.norm_real, Real.norm_eq_abs, e_exp] at h1
  exact h1

theorem measure_zero : Measure 0 := by
  intro g _ _ ε hε
  refine ⟨1, one_pos, fun h hh => ?_⟩
  have h0 : h 0 ≠ 0 := by
    intro h0
    apply hh
    funext i
    have hi : i = 0 := Fin.fin_one_eq_zero i
    rw [hi]
    exact h0
  have h1 : (1 : ℝ) ≤ |((h 0 : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs h0
  have hH : 1 ≤ height h := le_max_left _ _
  rw [Fin.sum_univ_zero, add_zero, one_mul]
  refine le_trans (Real.rpow_le_one_of_one_le_of_nonpos hH ?_) h1
  have h5 : ((0 : ℕ) : ℝ) = 0 := Nat.cast_zero
  linarith

/-- **The main theorem**: the measure of linear independence, from the two quoted inputs. -/
theorem main_goal : MainGoal := by
  intro hSys hM n
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    exact measure_zero
  · exact measure_pos hSys hM h

end EFun

end
