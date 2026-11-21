-- Bounds near z = 1.
--   Frame.bound_of_reduction : from the identity of the rank step, on a closed ball |z - 1| ≤ ρ,
--       |Y(∑ p_i C_i)(z)| ≤ C_Y · ∑_j |∑_i p_i(z) E_{i,j}(z)|       (Y in F; C_Y independent of p);
--   Frame.pair_bound : |R(∑ p_i C_i)(z)| ≤ C_R · ∑_i |p_i(z)| for any pairing R;
--   Frame.iteratedDeriv_le : Cauchy's inequalities at z = 1 for a pairing.
import Mathlib
import ClaudeLean.EFOrdB

set_option linter.deprecated false

noncomputable section

namespace EFun

theorem expSum_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ expSum x :=
  tsum_nonneg (fun n => div_nonneg (pow_nonneg hx n) (Nat.cast_nonneg _))

theorem norm_sum_mul_le {e : ℕ} (d : ℂ) (ψ L : Fin e → ℂ) (Cb : Fin e → ℝ)
    (hL : ∀ j, ‖d * L j‖ ≤ Cb j) :
    ‖d * ∑ j, ψ j * L j‖ ≤ (∑ j, |Cb j|) * ∑ j, ‖ψ j‖ := by
  have e0 : d * ∑ j, ψ j * L j = ∑ j, ψ j * (d * L j) :=
    (Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl (fun j _ => mul_left_comm _ _ _))
  have e2 : (∑ j, |Cb j|) * ∑ j, ‖ψ j‖ = ∑ j, ‖ψ j‖ * ∑ j', |Cb j'| :=
    (Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl (fun j _ => mul_comm _ _))
  rw [e0, e2]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
  show ‖ψ j * (d * L j)‖ ≤ ‖ψ j‖ * ∑ j', |Cb j'|
  have h4 : Cb j ≤ ∑ j', |Cb j'| :=
    (le_abs_self _).trans
      (Finset.single_le_sum (f := fun j' => |Cb j'|) (fun j' _ => abs_nonneg _) (Finset.mem_univ j))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hL j).trans h4) (norm_nonneg _)

theorem continuousOn_sum_fin {e : ℕ} (f : Fin e → ℂ → ℂ) (t : Set ℂ)
    (h : ∀ s, ContinuousOn (f s) t) : ContinuousOn (fun z => ∑ s, f s z) t := by
  have key : ∀ u : Finset (Fin e), ContinuousOn (fun z => ∑ s ∈ u, f s z) t := by
    intro u
    refine Finset.induction_on u ?_ ?_
    · exact (continuousOn_const (c := (0 : ℂ))).congr (fun z _ => Finset.sum_empty)
    · intro a u ha ih
      exact ((h a).add ih).congr (fun z _ => Finset.sum_insert ha)
  exact key Finset.univ

namespace Frame

variable {M : Type} [AddCommGroup M] [Module (Polynomial ℚ) M] (X : Frame M)

theorem differentiableOn_pair {R : M → ℂ → ℂ} (hR : R ∈ pairSpan X.basic) (a : M) :
    DifferentiableOn ℂ (R a) Disc :=
  fun z hz => ((X.isPairing hR).deriv a z hz).differentiableAt.differentiableWithinAt

theorem continuousOn_pair {R : M → ℂ → ℂ} (hR : R ∈ pairSpan X.basic) (a : M) {ρ : ℝ}
    (hρ1 : ρ < 1) : ContinuousOn (R a) (Metric.closedBall (1 : ℂ) ρ) := by
  have hsub : Metric.closedBall (1 : ℂ) ρ ⊆ Disc := Metric.closedBall_subset_ball hρ1
  exact (X.differentiableOn_pair hR a).continuousOn.mono hsub

/-- **The bound near `1`**, from the identity of the rank step. -/
theorem bound_of_reduction (hX : X.Ok) {Ns : Submodule (Polynomial ℚ) M}
    (S : X.Quo Ns) {e : ℕ} (E : Fin S.r → Fin e → PowerSeries ℚ)
    (I0 : Fin e → Fin S.r) (δ0 : ℂ → ℂ) (α : Fin e → Fin e → ℂ → ℂ)
    (hδ : Differentiable ℂ δ0) (hδ1 : δ0 1 ≠ 0) (hα : ∀ j s, Differentiable ℂ (α j s))
    (hid : ∀ Y ∈ X.F, ∀ (p : Fin S.r → Polynomial ℚ), ∀ z ∈ Disc,
      δ0 z * Y (∑ i, p i • S.C i) z
        = ∑ j, (∑ i, Polynomial.eval₂ (algebraMap ℚ ℂ) z (p i) * efun (E i j) z)
            * ∑ s, α j s z * Y (S.C (I0 s)) z) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ Y ∈ X.F, ∃ CY : ℝ, 0 ≤ CY ∧
      ∀ (p : Fin S.r → Polynomial ℚ) (z : ℂ), ‖z - 1‖ ≤ ρ →
        ‖Y (∑ i, p i • S.C i) z‖
          ≤ CY * ∑ j, ‖∑ i, Polynomial.eval₂ (algebraMap ℚ ℂ) z (p i) * efun (E i j) z‖ := by
  have hFsp : ∀ Y ∈ X.F, Y ∈ pairSpan X.basic :=
    fun Y hY => ((mem_Rsp X.basic _ Y).mp (hX.hF hY)).1
  obtain ⟨ρ, hρ0, hρ1, hne⟩ := exists_ball_ne_zero δ0 hδ hδ1
  refine ⟨ρ, hρ0, hρ1, fun Y hY => ?_⟩
  have hδc : ContinuousOn δ0 (Metric.closedBall (1 : ℂ) ρ) := hδ.continuous.continuousOn
  have hinv : ContinuousOn (fun z => (δ0 z)⁻¹) (Metric.closedBall (1 : ℂ) ρ) :=
    hδc.inv₀ (fun z hz => hne z (mem_closedBall_iff_norm.mp hz))
  have hYc : ∀ a : M, ContinuousOn (Y a) (Metric.closedBall (1 : ℂ) ρ) :=
    fun a => X.continuousOn_pair (hFsp Y hY) a hρ1
  have hLc : ∀ j, ContinuousOn
      (fun z => (δ0 z)⁻¹ * ∑ s, α j s z * Y (S.C (I0 s)) z) (Metric.closedBall (1 : ℂ) ρ) := by
    intro j
    have hs : ContinuousOn (fun z => ∑ s, α j s z * Y (S.C (I0 s)) z)
        (Metric.closedBall (1 : ℂ) ρ) :=
      continuousOn_sum_fin (fun s z => α j s z * Y (S.C (I0 s)) z) _
        (fun s => ((hα j s).continuous.continuousOn).mul (hYc (S.C (I0 s))))
    exact hinv.mul hs
  have hbd : ∀ j, ∃ Cb : ℝ, ∀ z ∈ Metric.closedBall (1 : ℂ) ρ,
      ‖(δ0 z)⁻¹ * ∑ s, α j s z * Y (S.C (I0 s)) z‖ ≤ Cb :=
    fun j => (isCompact_closedBall (1 : ℂ) ρ).exists_bound_of_continuousOn (hLc j)
  choose Cb hCb using hbd
  refine ⟨∑ j, |Cb j|, Finset.sum_nonneg (fun j _ => abs_nonneg _), fun p z hz => ?_⟩
  have hzB : z ∈ Metric.closedBall (1 : ℂ) ρ := mem_closedBall_iff_norm.mpr hz
  have hzD : z ∈ Disc := mem_Disc_of_norm_sub_le hρ1 hz
  have h1 := hid Y hY p z hzD
  have h2 : Y (∑ i, p i • S.C i) z = (δ0 z)⁻¹ * (δ0 z * Y (∑ i, p i • S.C i) z) :=
    (inv_mul_cancel_left₀ (hne z hz) _).symm
  rw [h1] at h2
  have h3 := norm_sum_mul_le (δ0 z)⁻¹
    (fun j => ∑ i, Polynomial.eval₂ (algebraMap ℚ ℂ) z (p i) * efun (E i j) z)
    (fun j => ∑ s, α j s z * Y (S.C (I0 s)) z) Cb (fun j => hCb j z hzB)
  exact (le_of_eq (congrArg (fun t : ℂ => ‖t‖) h2)).trans h3

/-- A pairing is bounded on a closed ball around `1`, linearly in the values of the `p_i`. -/
theorem pair_bound {R : M → ℂ → ℂ} (hR : R ∈ pairSpan X.basic)
    {Ns : Submodule (Polynomial ℚ) M} (S : X.Quo Ns) (ρ : ℝ) (hρ1 : ρ < 1) :
    ∃ CR : ℝ, 0 ≤ CR ∧ ∀ (p : Fin S.r → Polynomial ℚ) (z : ℂ), ‖z - 1‖ ≤ ρ →
      ‖R (∑ i, p i • S.C i) z‖
        ≤ CR * ∑ i, ‖Polynomial.eval₂ (algebraMap ℚ ℂ) z (p i)‖ := by
  have hbd : ∀ i, ∃ Cb : ℝ, ∀ z ∈ Metric.closedBall (1 : ℂ) ρ, ‖R (S.C i) z‖ ≤ Cb :=
    fun i => (isCompact_closedBall (1 : ℂ) ρ).exists_bound_of_continuousOn
      (X.continuousOn_pair hR (S.C i) hρ1)
  choose Cb hCb using hbd
  refine ⟨∑ i, |Cb i|, Finset.sum_nonneg (fun i _ => abs_nonneg _), fun p z hz => ?_⟩
  have hzB : z ∈ Metric.closedBall (1 : ℂ) ρ := mem_closedBall_iff_norm.mpr hz
  have h2 : R (∑ i, p i • S.C i) z
      = 1 * ∑ i, Polynomial.eval₂ (algebraMap ℚ ℂ) z (p i) * R (S.C i) z :=
    ((X.isPairing hR).sum_smul p S.C z).trans (one_mul _).symm
  have h3 := norm_sum_mul_le (1 : ℂ)
    (fun i => Polynomial.eval₂ (algebraMap ℚ ℂ) z (p i)) (fun i => R (S.C i) z) Cb
    (fun i => (le_of_eq (congrArg (fun t : ℂ => ‖t‖) (one_mul (R (S.C i) z)))).trans
      (hCb i z hzB))
  exact (le_of_eq (congrArg (fun t : ℂ => ‖t‖) h2)).trans h3

/-- **Cauchy's inequalities** at `z = 1` for the function `R(a)` of a pairing. -/
theorem iteratedDeriv_le {R : M → ℂ → ℂ} (hR : R ∈ pairSpan X.basic) (a : M) (ρ C : ℝ)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hC : ∀ z : ℂ, ‖z - 1‖ ≤ ρ → ‖R a z‖ ≤ C) (k : ℕ) :
    ‖iteratedDeriv k (R a) 1‖ ≤ (k.factorial : ℝ) * C / ρ ^ k := by
  have hsub : Metric.closedBall (1 : ℂ) ρ ⊆ Disc := Metric.closedBall_subset_ball hρ1
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hρ0
    ((X.differentiableOn_pair hR a).diffContOnCl_ball hsub)
    (fun z hz => hC z (le_of_eq (mem_sphere_iff_norm.mp hz)))

end Frame

end EFun

end
