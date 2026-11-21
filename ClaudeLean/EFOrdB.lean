-- The order at 0 of Y(P), from the identity of the rank step:
-- if δ·Y(∑ p_i C_i) = ∑_j ψ_j · ∑_s α_{j,s} Y(C_{I0 s}) with δ entire, δ(1) ≠ 0, α entire, and the
-- ψ_j = ∑_i p_i E_{i,j} have order ≥ κ at 0, then Y(∑ p_i C_i) has order ≥ κ - c2 for all Y in F,
-- with c2 independent of Y and of the p_i.
import Mathlib
import ClaudeLean.EFYfam
import ClaudeLean.EFOrd

set_option linter.deprecated false

noncomputable section

namespace EFun

namespace Frame

variable {M : Type} [AddCommGroup M] [Module (Polynomial ℚ) M] (X : Frame M)

theorem order_of_reduction (hX : X.Ok) (hNil : X.Nil) {Ns : Submodule (Polynomial ℚ) M}
    (S : X.Quo Ns) (hN : X.IsAdm Ns) {e : ℕ} (E : Fin S.r → Fin e → PowerSeries ℚ)
    (I0 : Fin e → Fin S.r) (δ0 : ℂ → ℂ) (α : Fin e → Fin e → ℂ → ℂ)
    (hδ : Differentiable ℂ δ0) (hδ1 : δ0 1 ≠ 0) (hα : ∀ j s, Differentiable ℂ (α j s))
    (hid : ∀ Y ∈ X.F, ∀ (p : Fin S.r → Polynomial ℚ), ∀ z ∈ Disc,
      δ0 z * Y (∑ i, p i • S.C i) z
        = ∑ j, (∑ i, Polynomial.eval₂ (algebraMap ℚ ℂ) z (p i) * efun (E i j) z)
            * ∑ s, α j s z * Y (S.C (I0 s)) z) :
    ∃ c2 : ℝ, ∀ Y ∈ X.F, ∀ (p : Fin S.r → Polynomial ℚ) (κ : ℝ),
      (∀ j, NilssonGE
        (fun z => ∑ i, Polynomial.eval₂ (algebraMap ℚ ℂ) z (p i) * efun (E i j) z) κ) →
      NilssonGE (Y (∑ i, p i • S.C i)) (κ - c2) := by
  have hFsp : ∀ Y ∈ X.F, Y ∈ pairSpan X.basic :=
    fun Y hY => ((mem_Rsp X.basic _ Y).mp (hX.hF hY)).1
  obtain ⟨a, hinv, r0, hr0, hne⟩ := exists_order_zero δ0 hδ hδ1
  obtain ⟨Yj, hYjF, _, hYspan⟩ := X.exists_Yfam hX hN
  obtain ⟨κ1, hκ1⟩ := nilsson_common
    (fun x : Fin (X.eN Ns) × Fin S.r => Yj x.1 (S.C x.2))
    (fun x => hNil (Yj x.1) (hFsp (Yj x.1) (hYjF x.1)) (S.C x.2))
  have hκ1' : ∀ (j : Fin (X.eN Ns)) (i : Fin S.r), NilssonGE (Yj j (S.C i)) κ1 :=
    fun j i => hκ1 (j, i)
  have hαa : ∀ j s, AnalyticAt ℂ (α j s) 0 :=
    fun j s => ((hα j s).differentiableOn.analyticOnNhd isOpen_univ) 0 (Set.mem_univ 0)
  refine ⟨(a : ℝ) - κ1, fun Y hY p κ hψ => ?_⟩
  obtain ⟨a', ha'⟩ := hYspan Y hY
  have hYκ : ∀ i : Fin S.r, NilssonGE (Y (S.C i)) κ1 := by
    intro i
    have h1 : NilssonGE (fun z => ∑ j, Yj j (S.C i) z * a' j) κ1 :=
      NilssonGE.finset_sum Finset.univ (fun j z => Yj j (S.C i) z * a' j) κ1
        (fun j _ => (hκ1' j i).mul_const (a' j))
    exact h1.congr (fun z hz => (ha' (S.C i) (S.hC i) z hz).trans
      (Finset.sum_congr rfl (fun j _ => mul_comm _ _)))
  have hL : ∀ j, NilssonGE (fun z => ∑ s, α j s z * Y (S.C (I0 s)) z) (0 + κ1) :=
    fun j => NilssonGE.finset_sum Finset.univ (fun s z => α j s z * Y (S.C (I0 s)) z) (0 + κ1)
      (fun s _ => (nilssonGE_of_analyticAt (hαa j s)).mul (hYκ (I0 s)))
  have hT : ∀ j, NilssonGE
      (fun z => (∑ i, Polynomial.eval₂ (algebraMap ℚ ℂ) z (p i) * efun (E i j) z)
        * ∑ s, α j s z * Y (S.C (I0 s)) z) (κ + (0 + κ1)) :=
    fun j => (hψ j).mul (hL j)
  have hR : NilssonGE
      (fun z => ∑ j, (∑ i, Polynomial.eval₂ (algebraMap ℚ ℂ) z (p i) * efun (E i j) z)
        * ∑ s, α j s z * Y (S.C (I0 s)) z) (κ + (0 + κ1)) :=
    NilssonGE.finset_sum Finset.univ
      (fun j z => (∑ i, Polynomial.eval₂ (algebraMap ℚ ℂ) z (p i) * efun (E i j) z)
        * ∑ s, α j s z * Y (S.C (I0 s)) z) (κ + (0 + κ1)) (fun j _ => hT j)
  have hQ : NilssonGE
      (fun z => (δ0 z)⁻¹
        * ∑ j, (∑ i, Polynomial.eval₂ (algebraMap ℚ ℂ) z (p i) * efun (E i j) z)
          * ∑ s, α j s z * Y (S.C (I0 s)) z) (-(a : ℝ) + (κ + (0 + κ1))) :=
    hinv.mul hR
  refine (hQ.congr_near r0 hr0 (fun z hz hzr => ?_)).mono (le_of_eq (by ring))
  have h1 := hid Y hY p z hz
  have h2 : Y (∑ i, p i • S.C i) z = (δ0 z)⁻¹ * (δ0 z * Y (∑ i, p i • S.C i) z) :=
    (inv_mul_cancel_left₀ (hne z hz hzr) _).symm
  rw [h1] at h2
  exact h2

end Frame

end EFun

end
