-- The auxiliary construction, in a frame with coordinates as in formula (5.1).
-- There are series E_{i,j} (i ≤ r, j ≤ e), constants c2, C1 and a radius ρ such that for every integer
-- family π (p_i = ∑_ν π_{i,ν} z^ν/ν!) for which the series ψ_j = ∑_i p_i E_{i,j} vanish to order K at 0:
--   (b) Y(P) has order ≥ K - c2 at 0 for all Y in F,           P = ∑ p_i C_i;
--   (c) |Y(P)(z)| ≤ C_Y · M·B · C1^K / K!  for |z - 1| ≤ ρ      (B a bound for the |π|).
-- (Siegel's lemma `siegel_eg` then provides π.)
import Mathlib
import ClaudeLean.EFBound
import ClaudeLean.EFReduce

set_option linter.deprecated false

noncomputable section

namespace EFun

namespace Frame

variable {M : Type} [AddCommGroup M] [Module (Polynomial ℚ) M] (X : Frame M)

theorem exists_aux (hX : X.Ok) (hNil : X.Nil) {Ns : Submodule (Polynomial ℚ) M} (S : X.Quo Ns)
    (hN : X.IsAdm Ns) {θ : ℕ} (C0 : Fin θ → M)
    (hdual : ∀ w : Fin θ → ℂ, ∃ Y ∈ X.F, ∀ b, Y (C0 b) 1 = w b)
    (hsep : ∀ Y ∈ X.F, (∀ b, Y (C0 b) 1 = 0) → ∀ a ∈ X.W, ∀ z ∈ Disc, Y a z = 0)
    (hcoord : ∀ P ∈ X.W, ∃ e : Fin θ → PowerSeries ℚ, (∀ b, EG (e b)) ∧
      ∀ Y ∈ X.F, ∀ z ∈ Disc, Y P z = ∑ b, efun (e b) z * Y (C0 b) z) :
    ∃ (E : Fin S.r → Fin (X.eN Ns) → PowerSeries ℚ) (c2 : ℕ) (ρ : ℝ) (C1 : ℕ),
      (∀ i j, EG (E i j)) ∧ 0 < ρ ∧ ρ < 1 ∧ 1 ≤ C1 ∧
      (∀ (M0 : ℕ) (π : Fin S.r × Fin M0 → ℤ) (K : ℕ),
        (∀ j, ∀ N : ℕ, N < K → PowerSeries.coeff N (psiS E π j) = 0) →
        ∀ Y ∈ X.F, NilssonGE (Y (∑ i, polS π i • S.C i)) ((K : ℝ) - (c2 : ℝ))) ∧
      (∀ Y ∈ X.F, ∃ CY : ℝ, 0 ≤ CY ∧
        ∀ (M0 : ℕ) (π : Fin S.r × Fin M0 → ℤ) (B K : ℕ),
          (∀ x, |((π x : ℤ) : ℝ)| ≤ (B : ℝ)) →
          (∀ j, ∀ N : ℕ, N < K → PowerSeries.coeff N (psiS E π j) = 0) →
          ∀ z : ℂ, ‖z - 1‖ ≤ ρ →
            ‖Y (∑ i, polS π i • S.C i) z‖
              ≤ CY * ((M0 * B : ℕ) : ℝ) * ((C1 : ℝ) ^ K / (K.factorial : ℝ))) := by
  obtain ⟨E, I0, δ0, α, hE, hδ, hδ1, hα, hid⟩ :=
    X.exists_reduction hX S hN C0 hdual hsep hcoord
  obtain ⟨c2r, hb⟩ := X.order_of_reduction hX hNil S hN E I0 δ0 α hδ hδ1 hα hid
  obtain ⟨ρ, hρ0, hρ1, hc⟩ := X.bound_of_reduction hX S E I0 δ0 α hδ hδ1 hα hid
  obtain ⟨C, hC1, hψ⟩ := psiS_bound E hE
  have e4 : ((2 * C : ℕ) : ℝ) * 2 = ((4 * C : ℕ) : ℝ) := by
    push_cast
    ring
  refine ⟨E, ⌈c2r⌉₊, ρ, 4 * C, hE, hρ0, hρ1, by omega, ?_, ?_⟩
  · intro M0 π K hK Y hY
    have hψN : ∀ j, NilssonGE
        (fun z => ∑ i, Polynomial.eval₂ (algebraMap ℚ ℂ) z (polS π i) * efun (E i j) z)
        (K : ℝ) := by
      intro j
      have hg : EGrow (psiS E π j) :=
        (EG.sum Finset.univ (fun i => (polS π i : PowerSeries ℚ) * E i j)
          (fun i _ => EG.poly_mul (polS π i) (hE i j))).grow
      exact (nilssonGE_efun_of_coeff_zero hg K (hK j)).congr
        (fun z _ => (efun_psiS E hE π j z).symm)
    have h1 : NilssonGE (Y (∑ i, polS π i • S.C i)) ((K : ℝ) - c2r) :=
      hb Y hY (fun i => polS π i) (K : ℝ) hψN
    exact h1.mono (sub_le_sub_left (Nat.le_ceil c2r) _)
  · intro Y hY
    obtain ⟨CY, hCY0, hCY⟩ := hc Y hY
    refine ⟨CY * (((X.eN Ns) * (S.r * C) : ℕ) : ℝ) * expSum ((4 * C : ℕ) : ℝ),
      mul_nonneg (mul_nonneg hCY0 (Nat.cast_nonneg _)) (expSum_nonneg (Nat.cast_nonneg _)), ?_⟩
    intro M0 π B K hB hK z hz
    have hz2 : ‖z‖ ≤ 2 := by
      have h1 : ‖(z - 1) + 1‖ ≤ ‖z - 1‖ + ‖(1 : ℂ)‖ := norm_add_le (z - 1) 1
      rw [sub_add_cancel, norm_one] at h1
      linarith
    have hj : ∀ j, ‖∑ i, Polynomial.eval₂ (algebraMap ℚ ℂ) z (polS π i) * efun (E i j) z‖
        ≤ ((S.r * M0 * B * C : ℕ) : ℝ)
          * (((4 * C : ℕ) : ℝ) ^ K / (K.factorial : ℝ)) * expSum ((4 * C : ℕ) : ℝ) := by
      intro j
      have h := hψ M0 π B hB j K (hK j) z 2 hz2
      rw [e4] at h
      exact (le_of_eq (congrArg (fun t : ℂ => ‖t‖) (efun_psiS E hE π j z).symm)).trans h
    have h1 : ‖Y (∑ i, polS π i • S.C i) z‖
        ≤ CY * ∑ j, ‖∑ i, Polynomial.eval₂ (algebraMap ℚ ℂ) z (polS π i) * efun (E i j) z‖ :=
      hCY (fun i => polS π i) z hz
    have h2 : ∑ j, ‖∑ i, Polynomial.eval₂ (algebraMap ℚ ℂ) z (polS π i) * efun (E i j) z‖
        ≤ ((X.eN Ns : ℕ) : ℝ) * (((S.r * M0 * B * C : ℕ) : ℝ)
          * (((4 * C : ℕ) : ℝ) ^ K / (K.factorial : ℝ)) * expSum ((4 * C : ℕ) : ℝ)) :=
      (Finset.sum_le_sum (fun j _ => hj j)).trans (le_of_eq (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
    refine (h1.trans (mul_le_mul_of_nonneg_left h2 hCY0)).trans (le_of_eq ?_)
    push_cast
    ring

end Frame

end EFun

end
