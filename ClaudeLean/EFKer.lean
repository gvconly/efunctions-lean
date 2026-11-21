-- The kernel of a pairing: the elements a with R a ≡ 0 on the disc.
-- It is a submodule, stable under δ, and saturated (p • a in the kernel, p ≠ 0  ⇒  a in the kernel).
import Mathlib
import ClaudeLean.EFPair

noncomputable section

namespace EFun

/-- If `R a` vanishes on the disc, so does `R (δ a)`. -/
theorem IsPairing.kernel_stable {M : Type*} [AddCommGroup M] [Module (Polynomial ℚ) M]
    {δ : M → M} {i0 : ℕ} {R : M → ℂ → ℂ} (hR : IsPairing δ i0 R) {a : M}
    (ha : ∀ z ∈ Disc, R a z = 0) : ∀ z ∈ Disc, R (δ a) z = 0 := by
  intro z hz
  have hd := hR.deriv a z hz
  have heq : (fun _ : ℂ => (0 : ℂ)) =ᶠ[nhds z] R a :=
    Filter.eventuallyEq_of_mem (isOpen_Disc.mem_nhds hz) (fun w hw => (ha w hw).symm)
  have h0 : HasDerivAt (fun _ : ℂ => (0 : ℂ)) ((z ^ i0)⁻¹ * R (δ a) z) z :=
    hd.congr_of_eventuallyEq heq
  have h1 : (z ^ i0)⁻¹ * R (δ a) z = 0 := h0.unique (hasDerivAt_const z 0)
  have hz0 : (z ^ i0)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero i0 (ne_zero_of_mem_Disc hz))
  exact (mul_eq_zero.mp h1).resolve_left hz0

/-- If `R (p • a)` vanishes on the disc and `p ≠ 0`, then `R a` vanishes on the disc. -/
theorem IsPairing.saturated {M : Type*} [AddCommGroup M] [Module (Polynomial ℚ) M]
    {δ : M → M} {i0 : ℕ} {R : M → ℂ → ℂ} (hR : IsPairing δ i0 R) {p : Polynomial ℚ}
    (hp : p ≠ 0) {a : M} (ha : ∀ z ∈ Disc, R (p • a) z = 0) : ∀ z ∈ Disc, R a z = 0 := by
  intro z₀ hz₀
  have hq : p.map (algebraMap ℚ ℂ) ≠ 0 := by
    intro h
    exact hp ((Polynomial.map_eq_zero_iff (algebraMap ℚ ℂ).injective).mp h)
  have hprod : ∀ z ∈ Disc, (p.map (algebraMap ℚ ℂ)).eval z * R a z = 0 := by
    intro z hz
    have h := ha z hz
    rw [hR.smul, ← Polynomial.eval_map] at h
    exact h
  have han : AnalyticAt ℂ (fun z => (p.map (algebraMap ℚ ℂ)).eval z) z₀ :=
    (Polynomial.differentiable _).analyticAt z₀
  have hne : ∀ᶠ z in nhdsWithin z₀ {z₀}ᶜ, (p.map (algebraMap ℚ ℂ)).eval z ≠ 0 := by
    rcases han.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact absurd (Polynomial.eq_zero_of_infinite_isRoot _ (infinite_of_mem_nhds z₀ h)) hq
    · exact h
  have hD : ∀ᶠ z in nhdsWithin z₀ {z₀}ᶜ, z ∈ Disc :=
    nhdsWithin_le_nhds (isOpen_Disc.mem_nhds hz₀)
  have hev : ∀ᶠ z in nhdsWithin z₀ {z₀}ᶜ, R a z = 0 := by
    filter_upwards [hne, hD] with z h1 h2
    exact (mul_eq_zero.mp (hprod z h2)).resolve_left h1
  have hcont : ContinuousAt (R a) z₀ := (hR.deriv a z₀ hz₀).continuousAt
  have ht1 : Filter.Tendsto (R a) (nhdsWithin z₀ {z₀}ᶜ) (nhds (R a z₀)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have heq : (fun _ : ℂ => (0 : ℂ)) =ᶠ[nhdsWithin z₀ {z₀}ᶜ] R a :=
    hev.mono (fun z hz => hz.symm)
  have ht2 : Filter.Tendsto (R a) (nhdsWithin z₀ {z₀}ᶜ) (nhds 0) :=
    Filter.Tendsto.congr' heq tendsto_const_nhds
  exact tendsto_nhds_unique ht1 ht2

/-- The kernel of a pairing, as a submodule. -/
def pairKer {M : Type*} [AddCommGroup M] [Module (Polynomial ℚ) M] {δ : M → M} {i0 : ℕ}
    {R : M → ℂ → ℂ} (hR : IsPairing δ i0 R) : Submodule (Polynomial ℚ) M where
  carrier := {a | ∀ z ∈ Disc, R a z = 0}
  add_mem' := by
    intro a b ha hb z hz
    have ha' : ∀ z ∈ Disc, R a z = 0 := ha
    have hb' : ∀ z ∈ Disc, R b z = 0 := hb
    rw [hR.add, ha' z hz, hb' z hz, add_zero]
  zero_mem' := by
    intro z _
    exact hR.zero z
  smul_mem' := by
    intro p a ha z hz
    have ha' : ∀ z ∈ Disc, R a z = 0 := ha
    rw [hR.smul, ha' z hz, mul_zero]

theorem mem_pairKer {M : Type*} [AddCommGroup M] [Module (Polynomial ℚ) M] {δ : M → M} {i0 : ℕ}
    {R : M → ℂ → ℂ} (hR : IsPairing δ i0 R) (a : M) :
    a ∈ pairKer hR ↔ ∀ z ∈ Disc, R a z = 0 :=
  Iff.rfl

theorem pairKer_stable {M : Type*} [AddCommGroup M] [Module (Polynomial ℚ) M] {δ : M → M}
    {i0 : ℕ} {R : M → ℂ → ℂ} (hR : IsPairing δ i0 R) (a : M) (ha : a ∈ pairKer hR) :
    δ a ∈ pairKer hR :=
  (mem_pairKer hR (δ a)).mpr (hR.kernel_stable ((mem_pairKer hR a).mp ha))

theorem pairKer_saturated {M : Type*} [AddCommGroup M] [Module (Polynomial ℚ) M] {δ : M → M}
    {i0 : ℕ} {R : M → ℂ → ℂ} (hR : IsPairing δ i0 R) {p : Polynomial ℚ} (hp : p ≠ 0) (a : M)
    (ha : p • a ∈ pairKer hR) : a ∈ pairKer hR :=
  (mem_pairKer hR a).mpr (hR.saturated hp ((mem_pairKer hR (p • a)).mp ha))

end EFun

end
