-- Paper, Proposition 3.11 (final form): the polynomials Q_i are linearly independent.
import Mathlib
import ClaudeLean.Prop311
import ClaudeLean.Growth
open Polynomial Module

namespace ExpAlpha
variable {K : Type*} [Field K] [CharZero K]
open Classical
set_option linter.unusedSectionVars false

variable {𝔅 : Type*} [Fintype 𝔅]

/-- the sumset `J B`, where `B = {b_β}` -/
noncomputable def sumB (b : 𝔅 → K) : ℕ → Finset K
  | 0 => {0}
  | J + 1 => (Finset.univ ×ˢ sumB b J).image (fun p : 𝔅 × K => b p.1 + p.2)

theorem sumB_zero (b : 𝔅 → K) : sumB b 0 = {0} := rfl

theorem sumB_succ (b : 𝔅 → K) (J : ℕ) :
    sumB b (J + 1) = (Finset.univ ×ˢ sumB b J).image (fun p : 𝔅 × K => b p.1 + p.2) := rfl

theorem sumB_succ_mem (b : 𝔅 → K) (J : ℕ) (s : K) (hs : s ∈ sumB b J) (β : 𝔅) :
    b β + s ∈ sumB b (J + 1) := by
  rw [sumB_succ]
  exact Finset.mem_image.mpr ⟨(β, s), Finset.mem_product.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩

theorem sumB_nonempty [Nonempty 𝔅] (b : 𝔅 → K) (J : ℕ) : (sumB b J).Nonempty := by
  induction J with
  | zero =>
    rw [sumB_zero]
    exact Finset.singleton_nonempty 0
  | succ J ih =>
    obtain ⟨s, hs⟩ := ih
    exact ⟨_, sumB_succ_mem b J s hs (Classical.arbitrary 𝔅)⟩

theorem sumB_repr (b : 𝔅 → K) (J : ℕ) :
    ∀ s ∈ sumB b J, ∃ m : 𝔅 → ℕ, (∀ β, m β ≤ J) ∧ s = ∑ β, (m β : K) * b β := by
  induction J with
  | zero =>
    intro s hs
    rw [sumB_zero, Finset.mem_singleton] at hs
    exact ⟨fun _ => 0, fun _ => le_refl 0, by simp [hs]⟩
  | succ J ih =>
    intro s hs
    rw [sumB_succ, Finset.mem_image] at hs
    obtain ⟨p, hp, rfl⟩ := hs
    obtain ⟨m, hm, hms⟩ := ih p.2 (Finset.mem_product.mp hp).2
    refine ⟨fun β => m β + if β = p.1 then 1 else 0, ?_, ?_⟩
    · intro β
      show m β + (if β = p.1 then 1 else 0) ≤ J + 1
      have := hm β
      split_ifs <;> omega
    · have e : ∀ β, (((m β + if β = p.1 then 1 else 0 : ℕ)) : K) * b β
          = (m β : K) * b β + (if β = p.1 then b β else 0) := by
        intro β
        split_ifs <;> push_cast <;> ring
      show b p.1 + p.2 = ∑ β, (((m β + if β = p.1 then 1 else 0 : ℕ)) : K) * b β
      rw [Finset.sum_congr rfl (fun β _ => e β), Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [hms, add_comm]

theorem card_sumB_le (b : 𝔅 → K) (J : ℕ) : (sumB b J).card ≤ (J + 1) ^ Fintype.card 𝔅 := by
  have hsub : sumB b J ⊆ (Finset.univ : Finset (𝔅 → Fin (J + 1))).image
      (fun m => ∑ β, ((m β : ℕ) : K) * b β) := by
    intro s hs
    obtain ⟨m, hm, hms⟩ := sumB_repr b J s hs
    exact Finset.mem_image.mpr
      ⟨fun β => ⟨m β, Nat.lt_succ_of_le (hm β)⟩, Finset.mem_univ _, hms.symm⟩
  have h1 := Finset.card_le_card hsub
  have h2 : ((Finset.univ : Finset (𝔅 → Fin (J + 1))).image
      (fun m => ∑ β, ((m β : ℕ) : K) * b β)).card
      ≤ (Finset.univ : Finset (𝔅 → Fin (J + 1))).card := Finset.card_image_le
  have h3 : (Finset.univ : Finset (𝔅 → Fin (J + 1))).card = (J + 1) ^ Fintype.card 𝔅 := by
    rw [Finset.card_univ]
    simp
  omega

/-- **Proposition 3.11.**  Let `f_i = ∑_β c_{iβ} exp(b_β x)` be linearly independent, let `Q_i` be
polynomials of degree `≤ H`, not all zero, and let `R = ∑ Q_i f_i` vanish at `0` to order `T`.
For every `η ∈ (0,1)` there is `c0` depending only on `B` and `η` such that
`(n-1) H < (1-η)(T - n c0)` forces the `Q_i` to be linearly independent. -/
theorem prop311 (b : 𝔅 → K) (hb : Function.Injective b) (η : ℝ) (hη : 0 < η) (hη1 : η < 1) :
    ∃ c0 : ℕ, ∀ (n : ℕ) (c : Fin n → 𝔅 → K),
      (∀ v : Fin n → K, (∀ β, ∑ i, v i * c i β = 0) → v = 0) →
      ∀ (Qp : Fin n → K[X]) (H : ℕ), (∀ i, (Qp i).natDegree ≤ H) → Qp ≠ 0 → ∀ T : ℕ,
      c1 c ∈ vanishG (om1 n b) (P1 𝔅 Qp) 0 T →
      ((n : ℝ) - 1) * (H : ℝ) < (1 - η) * ((T : ℝ) - (n : ℝ) * (c0 : ℝ)) →
      finrank K (LinearMap.range (QL Qp)) = n := by
  obtain ⟨J, hJ1, hJ⟩ := exists_ratio_close (fun J => (sumB b J).card) (Fintype.card 𝔅)
    (by show 0 < (sumB b 0).card
        rw [sumB_zero]
        simp) (fun N => card_sumB_le b N) η hη
  have hJ' : (1 - η) * ((sumB b J).card : ℝ) ≤ ((sumB b (J - 1)).card : ℝ) := hJ
  refine ⟨(sumB b J).card, ?_⟩
  intro n c hc Qp H hdeg hQ T hR hyp
  by_contra hne
  have hrank := LinearMap.finrank_range_add_finrank_ker (QL Qp)
  rw [Module.finrank_fin_fun] at hrank
  have hn1 : 1 ≤ n := by omega
  have hne𝔅 : Nonempty 𝔅 := by
    by_contra hE
    rw [not_nonempty_iff] at hE
    have h0 := hc (fun _ => 1) (fun β => (hE.false β).elim)
    have h1 : (1 : K) = 0 := congrFun h0 ⟨0, by omega⟩
    exact one_ne_zero h1
  haveI := hne𝔅
  have hBpos : 0 < (sumB b J).card := Finset.card_pos.mpr (sumB_nonempty b J)
  have hS : ∀ s ∈ sumB b (J - 1), ∀ β, b β + s ∈ sumB b J := by
    intro s hs β
    have h := sumB_succ_mem b (J - 1) s hs β
    have e : J - 1 + 1 = J := by omega
    rwa [e] at h
  have hineq := prop311_ineq b hb c hc Qp H hdeg hQ T hR (sumB b (J - 1)) (sumB b J) hS
  obtain ⟨l, hl⟩ : ∃ l, l = finrank K (LinearMap.range (QL Qp)) := ⟨_, rfl⟩
  obtain ⟨Bc, hBc⟩ : ∃ Bc, Bc = (sumB b J).card := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = (sumB b (J - 1)).card := ⟨_, rfl⟩
  rw [← hl, ← hBc, ← hA] at hineq
  rw [← hl] at hrank hne
  rw [← hBc] at hyp hBpos
  rw [← hBc, ← hA] at hJ'
  obtain ⟨t, ht⟩ : ∃ t, t = T - (l * Bc - 1) := ⟨_, rfl⟩
  rw [← ht] at hineq
  have hln : l + 1 ≤ n := by omega
  have hT : T ≤ t + l * Bc := by omega
  have hlr : (l : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hln
  have hTr : (T : ℝ) ≤ (t : ℝ) + (l : ℝ) * (Bc : ℝ) := by exact_mod_cast hT
  have hNr : (A : ℝ) * (t : ℝ) ≤ (l : ℝ) * (Bc : ℝ) * (H : ℝ) := by exact_mod_cast hineq
  have hB0 : (0 : ℝ) < (Bc : ℝ) := by exact_mod_cast hBpos
  have hA0 : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg _
  have hH0 : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg _
  have h1η : (0 : ℝ) ≤ 1 - η := by linarith
  have p0 : (0 : ℝ) ≤ ((n : ℝ) - (l : ℝ)) * (Bc : ℝ) := mul_nonneg (by linarith) hB0.le
  by_cases hx : (T : ℝ) - (l : ℝ) * (Bc : ℝ) ≤ 0
  · have p1 : (0 : ℝ) ≤ (1 - η) * ((n : ℝ) * (Bc : ℝ) - (T : ℝ)) :=
      mul_nonneg h1η (by linarith)
    have p2 : (0 : ℝ) ≤ ((n : ℝ) - 1) * (H : ℝ) := mul_nonneg (by linarith) hH0
    linarith
  · have hx' : (0 : ℝ) ≤ (T : ℝ) - (l : ℝ) * (Bc : ℝ) := (not_le.mp hx).le
    have q1 := mul_le_mul_of_nonneg_right hJ' hx'
    have q2 := mul_le_mul_of_nonneg_left
      (show (T : ℝ) - (l : ℝ) * (Bc : ℝ) ≤ (t : ℝ) by linarith) hA0
    have q3 : (Bc : ℝ) * ((1 - η) * ((T : ℝ) - (l : ℝ) * (Bc : ℝ)))
        ≤ (Bc : ℝ) * ((l : ℝ) * (H : ℝ)) := by linarith
    have q4 := le_of_mul_le_mul_left q3 hB0
    have q5 := mul_le_mul_of_nonneg_right (show (l : ℝ) ≤ (n : ℝ) - 1 by linarith) hH0
    have q6 := mul_le_mul_of_nonneg_left
      (show (T : ℝ) - (n : ℝ) * (Bc : ℝ) ≤ (T : ℝ) - (l : ℝ) * (Bc : ℝ) by linarith) h1η
    linarith

#print axioms prop311
end ExpAlpha
