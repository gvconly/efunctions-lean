-- The numerical side of the end of the proof (no frames, no forms).
-- Every arithmetic step is a separate small lemma over real variables (num_*), so that no heavy
-- arithmetic tactic runs in a large context.  All of them are proved by `linarith` from explicitly
-- multiplied hypotheses.
-- For the constants of the package of linear forms and δ ∈ (0, 1/2] with (1 + n - δ)·e ≤ r:
-- there are Q and M1 such that for every M ≥ M1 there is K satisfying the three conditions of the
-- package, and for every T with T + e·K ≤ M·r + e·c2 + c1 the two bounds of the package are
--     ≤ (M^M)^(1+δ)        and        ≤ (M^M)^(-(n - 2δ)) .
import Mathlib
import ClaudeLean.Analysis2

set_option linter.deprecated false

noncomputable section

namespace EFun

theorem rpow_assemble2 (L : ℝ) (hL : 1 ≤ L) (a b x W : ℝ) (hW : W ≤ L ^ b) (hx : a + b ≤ x) :
    L ^ a * W ≤ L ^ x := by
  have hLpos : 0 < L := by linarith
  have h1 : L ^ a * W ≤ L ^ a * L ^ b :=
    mul_le_mul_of_nonneg_left hW (Real.rpow_nonneg hLpos.le a)
  have h2 : L ^ a * L ^ b = L ^ (a + b) := (Real.rpow_add hLpos a b).symm
  rw [h2] at h1
  exact h1.trans (Real.rpow_le_rpow_of_exponent_le hL hx)

theorem rpow_assemble (L : ℝ) (hL : 1 ≤ L) (a b c x W : ℝ) (hW : W ≤ L ^ b)
    (hx : a + b - c ≤ x) : L ^ a * W * (L ^ c)⁻¹ ≤ L ^ x := by
  have hLpos : 0 < L := by linarith
  have h1 : L ^ a * W * (L ^ c)⁻¹ ≤ L ^ a * L ^ b * (L ^ c)⁻¹ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW (Real.rpow_nonneg hLpos.le a))
      (inv_nonneg.mpr (Real.rpow_nonneg hLpos.le c))
  have h2 : L ^ (a + b - c) = L ^ a * L ^ b * (L ^ c)⁻¹ := by
    rw [Real.rpow_sub hLpos, Real.rpow_add hLpos, div_eq_mul_inv]
  rw [← h2] at h1
  exact h1.trans (Real.rpow_le_rpow_of_exponent_le hL hx)

/-- The common part of the two bounds. -/
theorem bound_first (M T dB dβ : ℕ) (y t Z : ℝ) (hM : 1 ≤ M) (hTM : T ≤ M)
    (hTt : (T : ℝ) ≤ t * (M : ℝ)) (hdB : 1 ≤ dB) (hy : 1 ≤ y) (hZ : 0 ≤ Z) :
    (((M - 1).factorial * dB ^ T * dβ : ℕ) : ℝ) * ((T.factorial : ℝ) * Z * y ^ T)
      ≤ ((M : ℝ) ^ M) ^ (1 + t) * (((dB : ℝ) * y) ^ M * ((dβ : ℝ) * Z)) := by
  have hMR1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hLpos : 0 < (M : ℝ) ^ M := pow_pos (by linarith) M
  have h1 : ((M - 1).factorial : ℝ) ≤ (M : ℝ) ^ M := by
    have h : ((M - 1).factorial : ℝ) ≤ (M.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.sub_le M 1)
    exact h.trans (ExpAlpha.factorial_le_self_pow M)
  have h2 : (T.factorial : ℝ) ≤ ((M : ℝ) ^ M) ^ t := by
    have ha : (T.factorial : ℝ) ≤ (T : ℝ) ^ T := ExpAlpha.factorial_le_self_pow T
    have hTMR : (T : ℝ) ≤ (M : ℝ) := by exact_mod_cast hTM
    have hb : (T : ℝ) ^ T ≤ (M : ℝ) ^ T := pow_le_pow_left₀ (Nat.cast_nonneg T) hTMR T
    have hc : (M : ℝ) ^ T ≤ ((M : ℝ) ^ t) ^ M := ExpAlpha.pow_le_const_pow (M : ℝ) hMR1 t T M hTt
    have hd : ((M : ℝ) ^ t) ^ M = ((M : ℝ) ^ M) ^ t := ExpAlpha.pow_pow_comm_rpow M t
    rw [hd] at hc
    exact ha.trans (hb.trans hc)
  have hdBR : (1 : ℝ) ≤ (dB : ℝ) := by exact_mod_cast hdB
  have hbase : 1 ≤ (dB : ℝ) * y := one_le_mul_of_one_le_of_one_le hdBR hy
  have h3 : ((dB : ℝ) * y) ^ T ≤ ((dB : ℝ) * y) ^ M := pow_le_pow_right₀ hbase hTM
  have e0 : (((M - 1).factorial * dB ^ T * dβ : ℕ) : ℝ) * ((T.factorial : ℝ) * Z * y ^ T)
      = (((M - 1).factorial : ℝ) * (T.factorial : ℝ)) * (((dB : ℝ) * y) ^ T * ((dβ : ℝ) * Z)) := by
    push_cast
    ring
  have e1 : ((M : ℝ) ^ M) ^ (1 + t) = (M : ℝ) ^ M * ((M : ℝ) ^ M) ^ t := by
    rw [Real.rpow_add hLpos, Real.rpow_one]
  have hdβZ : 0 ≤ (dβ : ℝ) * Z := mul_nonneg (Nat.cast_nonneg _) hZ
  have hW : 0 ≤ ((dB : ℝ) * y) ^ T * ((dβ : ℝ) * Z) :=
    mul_nonneg (pow_nonneg (by linarith) T) hdβZ
  rw [e0, e1]
  exact mul_le_mul (mul_le_mul h1 h2 (Nat.cast_nonneg _) hLpos.le)
    (mul_le_mul_of_nonneg_right h3 hdβZ) hW
    (mul_nonneg hLpos.le (Real.rpow_nonneg hLpos.le t))

theorem cast_pow_mul (C M Q : ℕ) : ((C ^ (M * Q) : ℕ) : ℝ) = ((C : ℝ) ^ Q) ^ M := by
  rw [Nat.cast_pow, Nat.mul_comm M Q, pow_mul]

theorem div_rho (x ρ : ℝ) (T : ℕ) : x / ρ ^ T = x * ρ⁻¹ ^ T := by
  rw [div_eq_mul_inv, inv_pow]

/-! ### Small arithmetic lemmas -/

theorem real_le_of_mul (a b c : ℝ) (ha : 0 < a) (h : a * b ≤ a * c) : b ≤ c :=
  not_lt.mp (fun hlt => by
    have h2 := mul_lt_mul_of_pos_left hlt ha
    linarith)

theorem real_lt_of_mul (a b c : ℝ) (ha : 0 < a) (h : a * b < a * c) : b < c :=
  not_le.mp (fun hle => by
    have h2 := mul_le_mul_of_nonneg_left hle ha.le
    linarith)

theorem num_er (n e r δ : ℝ) (hn : 1 ≤ n) (he : 1 ≤ e) (hδ1 : δ ≤ 1 / 2)
    (hslope : (1 + n - δ) * e ≤ r) : e ≤ r := by
  have h0 : 0 ≤ (n - δ) * e := mul_nonneg (by linarith) (by linarith)
  linarith

/-- The inequality behind the choice of `δ` in the last step. -/
theorem delta_ineq (n ε δ : ℝ) (hn : 1 ≤ n) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hD : δ * (3 * n + (n + 1) * n + (n + 1) * ε + 1) = ε) :
    (1 + δ) * (1 + δ) * n ≤ (n + ε) * (1 - (n + 1) * δ) := by
  have hδδ : δ * δ ≤ δ := by
    have h := mul_le_mul_of_nonneg_left hδ1 hδ0.le
    rw [mul_one] at h
    exact h
  have p : n * (δ * δ) ≤ n * δ := mul_le_mul_of_nonneg_left hδδ (by linarith)
  linarith

/-- The choice of `Q`. -/
theorem num_Q (e s : ℕ) (δ : ℝ) (he : 1 ≤ e) (hs : 1 ≤ s) (hδ0 : 0 < δ) :
    ∃ Q : ℕ, 1 ≤ Q ∧ 2 * (e : ℝ) * (s : ℝ) ≤ (Q : ℝ) ∧ 2 * (e : ℝ) ≤ (Q : ℝ) ∧
      2 * ((e : ℝ) + 1) ≤ (Q : ℝ) * δ := by
  have heR : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
  have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hee : (e : ℝ) ≤ (e : ℝ) * (s : ℝ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr heR) (sub_nonneg.mpr hsR)]
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℕ, Q = 2 * e * s + ⌈2 * ((e : ℝ) + 1) / δ⌉₊ := ⟨_, rfl⟩
  have hQcast : (Q : ℝ) = 2 * (e : ℝ) * (s : ℝ) + ((⌈2 * ((e : ℝ) + 1) / δ⌉₊ : ℕ) : ℝ) := by
    rw [hQdef]
    push_cast
    ring
  have hceil : 2 * ((e : ℝ) + 1) / δ ≤ ((⌈2 * ((e : ℝ) + 1) / δ⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have hceil0 : (0 : ℝ) ≤ ((⌈2 * ((e : ℝ) + 1) / δ⌉₊ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hQR : 2 * (e : ℝ) * (s : ℝ) ≤ (Q : ℝ) := by linarith
  have hQe : 2 * (e : ℝ) ≤ (Q : ℝ) := by linarith
  have hQ1R : (1 : ℝ) ≤ (Q : ℝ) := by linarith
  have hQ1 : 1 ≤ Q := by exact_mod_cast hQ1R
  have hQδ' : 2 * ((e : ℝ) + 1) / δ ≤ (Q : ℝ) := by
    have h5 : (0 : ℝ) ≤ 2 * (e : ℝ) * (s : ℝ) := by linarith
    linarith
  exact ⟨Q, hQ1, hQR, hQe, (div_le_iff₀ hδ0).mp hQδ'⟩

/-- The two exponents `t` (for the factorial of `T`) and `ν` (for the factorial of `K`). -/
theorem num_exps (n e Q δ : ℝ) (hn : 1 ≤ n) (he : 1 ≤ e) (hQ : 0 < Q) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) (hQδ : 2 * (e + 1) ≤ Q * δ) :
    ∃ t ν : ℝ, Q * t = e + Q * δ / 8 ∧ Q * ν = Q * (1 + n - δ - δ / 8) - 1 ∧ 1 ≤ ν ∧
      1 + t + δ / 8 ≤ 1 + δ ∧ 1 + t + δ / 8 - ν ≤ -(n - 2 * δ) := by
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = Q⁻¹ := ⟨_, rfl⟩
  have hQw : Q * w = 1 := by
    rw [hw]
    exact mul_inv_cancel₀ hQ.ne'
  have hw0 : 0 ≤ w := by
    rw [hw]
    exact inv_nonneg.mpr hQ.le
  have h1 : Q * (e * w + w) ≤ Q * (δ / 2) := by
    have e1 : Q * (e * w + w) = (Q * w) * (e + 1) := by ring
    rw [e1, hQw]
    linarith
  have hfrac : e * w + w ≤ δ / 2 := real_le_of_mul Q _ _ hQ h1
  have hew0 : 0 ≤ e * w := mul_nonneg (by linarith) hw0
  refine ⟨e * w + δ / 8, 1 + n - δ - w - δ / 8, ?_, ?_, ?_, ?_, ?_⟩
  · have e1 : Q * (e * w + δ / 8) = (Q * w) * e + Q * δ / 8 := by ring
    rw [e1, hQw, one_mul]
  · have e1 : Q * (1 + n - δ - w - δ / 8) = Q * (1 + n - δ - δ / 8) - Q * w := by ring
    rw [e1, hQw]
  · linarith
  · linarith
  · linarith

theorem num_cond2 (e s r M Q K c1 c2 : ℝ) (hQ : 0 < Q) (hs : 0 < s) (hM : 0 ≤ M)
    (hQR : 2 * e * s ≤ Q) (hMc4 : 2 * (c1 + 2 + c2) * e * s ≤ M)
    (hK2 : r * M * Q - e * M < e * Q * (K + 1)) :
    M * r * s + (c1 + 1) * e * s + e * s * c2 ≤ e * s * K + M := by
  have hKs : (r * M * Q - e * M) * s < e * Q * (K + 1) * s := mul_lt_mul_of_pos_right hK2 hs
  have ha : 2 * e * s * M ≤ Q * M := mul_le_mul_of_nonneg_right hQR hM
  have hb : 2 * (c1 + 2 + c2) * e * s * Q ≤ M * Q := mul_le_mul_of_nonneg_right hMc4 hQ.le
  have key : Q * (M * r * s + (c1 + 1) * e * s + e * s * c2) ≤ Q * (e * s * K + M) := by
    linarith
  exact real_le_of_mul Q _ _ hQ key

theorem num_cond3 (e r M Q K c1 c2 : ℝ) (hQ : 0 < Q) (hM : 0 ≤ M) (hQe : 2 * e ≤ Q)
    (hMc3 : 2 * (e + e * c2 + c1 + 1) ≤ M) (hK2 : r * M * Q - e * M < e * Q * (K + 1)) :
    M * r + e * c2 + c1 + 1 ≤ e * K + M := by
  have ha : 2 * e * M ≤ Q * M := mul_le_mul_of_nonneg_right hQe hM
  have hb : 2 * (e + e * c2 + c1 + 1) * Q ≤ M * Q := mul_le_mul_of_nonneg_right hMc3 hQ.le
  have key : Q * (M * r + e * c2 + c1 + 1) ≤ Q * (e * K + M) := by
    linarith
  exact real_le_of_mul Q _ _ hQ key

/-- The bounds for the number `T` of forms. -/
theorem num_T (e r M Q K c1 c2 T δ t : ℝ) (hQ : 0 < Q) (hM : 0 ≤ M) (hQe : 2 * e ≤ Q)
    (hMc3 : 2 * (e + e * c2 + c1 + 1) ≤ M) (hMδ : 8 * (e + e * c2 + c1 + 1) ≤ M * δ)
    (htQ : Q * t = e + Q * δ / 8) (hK2 : r * M * Q - e * M < e * Q * (K + 1))
    (hT : T + e * K ≤ M * r + e * c2 + c1) : T < M ∧ T ≤ t * M := by
  have hTQ' : Q * (T + e * K) ≤ Q * (M * r + e * c2 + c1) := mul_le_mul_of_nonneg_left hT hQ.le
  have hTQ : Q * T < e * M + Q * (e + e * c2 + c1 + 1) := by
    linarith
  have ha : 2 * e * M ≤ Q * M := mul_le_mul_of_nonneg_right hQe hM
  have hb : 2 * (e + e * c2 + c1 + 1) * Q ≤ M * Q := mul_le_mul_of_nonneg_right hMc3 hQ.le
  have hlt : Q * T < Q * M := by
    linarith
  have hc : Q * (8 * (e + e * c2 + c1 + 1)) ≤ Q * (M * δ) := mul_le_mul_of_nonneg_left hMδ hQ.le
  have key : Q * T ≤ Q * (t * M) := by
    have e5 : Q * (t * M) = (Q * t) * M := by ring
    rw [e5, htQ]
    linarith
  exact ⟨real_lt_of_mul Q _ _ hQ hlt, real_le_of_mul Q _ _ hQ key⟩

/-- The lower bound for `K`. -/
theorem num_nu (n e r M Q K δ ν : ℝ) (he : 1 ≤ e) (hQ : 0 < Q) (hM : 0 ≤ M)
    (hslope : (1 + n - δ) * e ≤ r) (hMδ : 8 ≤ M * δ)
    (hνQ : Q * ν = Q * (1 + n - δ - δ / 8) - 1)
    (hK2 : r * M * Q - e * M < e * Q * (K + 1)) : ν * M ≤ K := by
  have hsl : (1 + n - δ) * e * (M * Q) ≤ r * (M * Q) :=
    mul_le_mul_of_nonneg_right hslope (mul_nonneg hM hQ.le)
  have heQ : 0 < e * Q := mul_pos (by linarith) hQ
  have h8 : e * Q * 8 ≤ e * Q * (M * δ) := mul_le_mul_of_nonneg_left hMδ heQ.le
  have key : (e * Q) * (ν * M) ≤ (e * Q) * K := by
    have e5 : (e * Q) * (ν * M) = e * (Q * ν) * M := by ring
    rw [e5, hνQ]
    linarith
  exact real_le_of_mul (e * Q) _ _ heQ key

/-- The choice of `K`: the three conditions of the package. -/
theorem num_K (e r s c1 c2 Q M : ℕ) (he : 1 ≤ e) (hre : e ≤ r) (hs : 1 ≤ s) (hQ : 1 ≤ Q)
    (hQR : 2 * (e : ℝ) * (s : ℝ) ≤ (Q : ℝ)) (hQe : 2 * (e : ℝ) ≤ (Q : ℝ))
    (hMc4 : 2 * (c1 + 2 + c2) * e * s ≤ M) (hMc3 : 2 * (e + e * c2 + c1 + 1) ≤ M) :
    ∃ K : ℕ, 1 ≤ K ∧ K ≤ r * M ∧
      e * K * Q + e * M ≤ r * M * Q ∧
      M * r * s + (c1 + 1) * e * s + e * s * c2 ≤ e * s * K + M ∧
      M * r + e * c2 + c1 + 1 ≤ e * K + M ∧
      (r : ℝ) * (M : ℝ) * (Q : ℝ) - (e : ℝ) * (M : ℝ) < (e : ℝ) * (Q : ℝ) * ((K : ℝ) + 1) := by
  have hQpos : 0 < Q := hQ
  have hrpos : 0 < r := lt_of_lt_of_le he hre
  have hQ1R : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hQposR : (0 : ℝ) < (Q : ℝ) := by linarith
  have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hsposR : (0 : ℝ) < (s : ℝ) := by linarith
  have hMR0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hMc4R : 2 * ((c1 : ℝ) + 2 + (c2 : ℝ)) * (e : ℝ) * (s : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast hMc4
  have hMc3R : 2 * ((e : ℝ) + (e : ℝ) * (c2 : ℝ) + (c1 : ℝ) + 1) ≤ (M : ℝ) := by
    exact_mod_cast hMc3
  obtain ⟨K, hKdef⟩ : ∃ K : ℕ, K = (r * M * Q - e * M) / (e * Q) := ⟨_, rfl⟩
  have heQpos : 0 < e * Q := Nat.mul_pos he hQpos
  have hsub : e * M ≤ r * M * Q :=
    le_trans (Nat.mul_le_mul_right M hre) (Nat.le_mul_of_pos_right _ hQpos)
  have hK1 : K * (e * Q) ≤ r * M * Q - e * M := by
    rw [hKdef]
    exact Nat.div_mul_le_self _ _
  have hK2 : r * M * Q - e * M < e * Q * (K + 1) := by
    rw [hKdef]
    exact Nat.lt_mul_div_succ _ heQpos
  have hK2R : (r : ℝ) * (M : ℝ) * (Q : ℝ) - (e : ℝ) * (M : ℝ)
      < (e : ℝ) * (Q : ℝ) * ((K : ℝ) + 1) := by
    have h5 : ((r * M * Q - e * M : ℕ) : ℝ) < ((e * Q * (K + 1) : ℕ) : ℝ) := by
      exact_mod_cast hK2
    rw [Nat.cast_sub hsub] at h5
    push_cast at h5
    exact h5
  have hcond1 : e * K * Q + e * M ≤ r * M * Q := by
    have e1 : e * K * Q = K * (e * Q) := by ring
    rw [e1]
    exact Nat.add_le_of_le_sub hsub hK1
  have hcond2 : M * r * s + (c1 + 1) * e * s + e * s * c2 ≤ e * s * K + M := by
    have h5 := num_cond2 (e : ℝ) (s : ℝ) (r : ℝ) (M : ℝ) (Q : ℝ) (K : ℝ) (c1 : ℝ) (c2 : ℝ)
      hQposR hsposR hMR0 hQR hMc4R hK2R
    exact_mod_cast h5
  have hcond3 : M * r + e * c2 + c1 + 1 ≤ e * K + M := by
    have h5 := num_cond3 (e : ℝ) (r : ℝ) (M : ℝ) (Q : ℝ) (K : ℝ) (c1 : ℝ) (c2 : ℝ)
      hQposR hMR0 hQe hMc3R hK2R
    exact_mod_cast h5
  have hKpos : 1 ≤ K := by
    refine Nat.pos_of_ne_zero (fun hK0 => ?_)
    rw [hK0] at hcond3
    have h5 : M ≤ M * r := Nat.le_mul_of_pos_right M hrpos
    omega
  have hKrM : K ≤ r * M := by
    have h5 : K * Q ≤ r * M * Q :=
      le_trans (Nat.mul_le_mul_right Q (Nat.le_mul_of_pos_left K he))
        (le_trans (Nat.le_add_right _ _) hcond1)
    exact Nat.le_of_mul_le_mul_right h5 hQpos
  exact ⟨K, hKpos, hKrM, hcond1, hcond2, hcond3, hK2R⟩

/-- The bound for the sizes. -/
theorem num_size (M T Q dB dβ C0s : ℕ) (ρ y A1 δ t g1 : ℝ) (hM1 : 1 ≤ M) (hTM : T ≤ M)
    (hTt : (T : ℝ) ≤ t * (M : ℝ)) (hdB : 1 ≤ dB) (hyρ : y = ρ⁻¹) (hy1 : 1 ≤ y) (hA1 : 0 ≤ A1)
    (hg1 : 1 ≤ g1) (hg : (dβ : ℝ) * A1 ≤ g1)
    (hHa : ((dB : ℝ) * y * g1 * (C0s : ℝ) ^ Q) ^ M ≤ ((M : ℝ) ^ M) ^ (δ / 8))
    (hex : 1 + t + δ / 8 ≤ 1 + δ) :
    (((M - 1).factorial * dB ^ T * dβ : ℕ) : ℝ)
        * ((T.factorial : ℝ) * (A1 * ((C0s ^ (M * Q) : ℕ) : ℝ)) / ρ ^ T)
      ≤ ((M : ℝ) ^ M) ^ (1 + δ) := by
  have hMR1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hL1 : 1 ≤ (M : ℝ) ^ M := one_le_pow₀ hMR1
  have hX0 : (0 : ℝ) ≤ ((C0s : ℝ) ^ Q) ^ M :=
    pow_nonneg (pow_nonneg (Nat.cast_nonneg C0s) Q) M
  have hZ : 0 ≤ A1 * ((C0s : ℝ) ^ Q) ^ M := mul_nonneg hA1 hX0
  have eH : (T.factorial : ℝ) * (A1 * ((C0s ^ (M * Q) : ℕ) : ℝ)) / ρ ^ T
      = (T.factorial : ℝ) * (A1 * ((C0s : ℝ) ^ Q) ^ M) * y ^ T := by
    rw [div_rho, cast_pow_mul, hyρ]
  rw [eH]
  refine (bound_first M T dB dβ y t (A1 * ((C0s : ℝ) ^ Q) ^ M) hM1 hTM hTt hdB hy1 hZ).trans ?_
  have hgM : (dβ : ℝ) * A1 ≤ g1 ^ M := hg.trans (ExpAlpha.le_pow_self' g1 hg1 M hM1)
  have hbase0 : (0 : ℝ) ≤ (dB : ℝ) * y := mul_nonneg (Nat.cast_nonneg dB) (by linarith)
  have hW : ((dB : ℝ) * y) ^ M * ((dβ : ℝ) * (A1 * ((C0s : ℝ) ^ Q) ^ M))
      ≤ ((dB : ℝ) * y * g1 * (C0s : ℝ) ^ Q) ^ M := by
    have e5 : ((dB : ℝ) * y * g1 * (C0s : ℝ) ^ Q) ^ M
        = ((dB : ℝ) * y) ^ M * (g1 ^ M * ((C0s : ℝ) ^ Q) ^ M) := by ring
    have e6 : (dβ : ℝ) * (A1 * ((C0s : ℝ) ^ Q) ^ M) = ((dβ : ℝ) * A1) * ((C0s : ℝ) ^ Q) ^ M := by
      ring
    rw [e5, e6]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgM hX0) (pow_nonneg hbase0 M)
  exact rpow_assemble2 ((M : ℝ) ^ M) hL1 (1 + t) (δ / 8) (1 + δ) _ (hW.trans hHa) hex

/-- The bound for the small forms. -/
theorem num_small (M T Q K r dB dβ C0s C1 : ℕ) (ρ y A2 δ n t ν g2 : ℝ) (hM1 : 1 ≤ M)
    (hTM : T ≤ M) (hTt : (T : ℝ) ≤ t * (M : ℝ)) (hdB : 1 ≤ dB) (hC1 : 1 ≤ C1)
    (hyρ : y = ρ⁻¹) (hy1 : 1 ≤ y) (hA2 : 0 ≤ A2) (hg2 : 1 ≤ g2) (hg : (dβ : ℝ) * A2 ≤ g2)
    (hν1 : 1 ≤ ν) (hνK : ν * (M : ℝ) ≤ (K : ℝ)) (hKrM : K ≤ r * M)
    (hHb : ((dB : ℝ) * y * g2 * (2 * (C0s : ℝ) ^ Q) * ((C1 : ℝ) ^ r * Real.exp (r : ℝ))) ^ M
      ≤ ((M : ℝ) ^ M) ^ (δ / 8))
    (hex : 1 + t + δ / 8 - ν ≤ -(n - 2 * δ)) :
    (((M - 1).factorial * dB ^ T * dβ : ℕ) : ℝ)
        * ((T.factorial : ℝ) * (A2 * ((M * C0s ^ (M * Q) : ℕ) : ℝ)
            * ((C1 : ℝ) ^ K / (K.factorial : ℝ))) / ρ ^ T)
      ≤ ((M : ℝ) ^ M) ^ (-(n - 2 * δ)) := by
  have hMR1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hMR0 : (0 : ℝ) ≤ (M : ℝ) := by linarith
  have hC1R : (1 : ℝ) ≤ (C1 : ℝ) := by exact_mod_cast hC1
  have hC1R0 : (0 : ℝ) ≤ (C1 : ℝ) := by linarith
  have hLpos : 0 < (M : ℝ) ^ M := pow_pos (by linarith) M
  have hL1 : 1 ≤ (M : ℝ) ^ M := one_le_pow₀ hMR1
  have hKrMR : (K : ℝ) ≤ (M : ℝ) * (r : ℝ) := by
    have h5 : (K : ℝ) ≤ (r : ℝ) * (M : ℝ) := by exact_mod_cast hKrM
    exact h5.trans (le_of_eq (mul_comm _ _))
  obtain ⟨Linv, hLinv⟩ : ∃ Linv : ℝ, Linv = (((M : ℝ) ^ M) ^ ν)⁻¹ := ⟨_, rfl⟩
  have hfac : 1 / (K.factorial : ℝ) ≤ Real.exp (r : ℝ) ^ M * Linv := by
    have h5 := ExpAlpha.inv_factorial_le K ν M hν1 hM1 hνK
    have h6 : Real.exp (K : ℝ) ≤ Real.exp (r : ℝ) ^ M := by
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr hKrMR
    rw [hLinv]
    exact h5.trans (mul_le_mul_of_nonneg_right h6
      (inv_nonneg.mpr (Real.rpow_nonneg hLpos.le ν)))
  have hC1K : (C1 : ℝ) ^ K ≤ ((C1 : ℝ) ^ r) ^ M := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hC1R hKrM
  have hM2 : (M : ℝ) ≤ 2 ^ M := by
    have h5 := ExpAlpha.succ_le_two_pow M
    linarith
  have hfac0 : (0 : ℝ) ≤ 1 / (K.factorial : ℝ) :=
    div_nonneg zero_le_one (Nat.cast_nonneg _)
  have hX0 : (0 : ℝ) ≤ ((C0s : ℝ) ^ Q) ^ M :=
    pow_nonneg (pow_nonneg (Nat.cast_nonneg C0s) Q) M
  have hCK0 : (0 : ℝ) ≤ (C1 : ℝ) ^ K * (1 / (K.factorial : ℝ)) :=
    mul_nonneg (pow_nonneg hC1R0 K) hfac0
  have hZ : 0 ≤ A2 * ((M : ℝ) * ((C0s : ℝ) ^ Q) ^ M) * ((C1 : ℝ) ^ K * (1 / (K.factorial : ℝ))) :=
    mul_nonneg (mul_nonneg hA2 (mul_nonneg hMR0 hX0)) hCK0
  have hcastMC : ((M * C0s ^ (M * Q) : ℕ) : ℝ) = (M : ℝ) * ((C0s : ℝ) ^ Q) ^ M := by
    rw [Nat.cast_mul, cast_pow_mul]
  have eE : (T.factorial : ℝ) * (A2 * ((M * C0s ^ (M * Q) : ℕ) : ℝ)
        * ((C1 : ℝ) ^ K / (K.factorial : ℝ))) / ρ ^ T
      = (T.factorial : ℝ) * (A2 * ((M : ℝ) * ((C0s : ℝ) ^ Q) ^ M)
        * ((C1 : ℝ) ^ K * (1 / (K.factorial : ℝ)))) * y ^ T := by
    rw [div_rho, hcastMC, mul_one_div, hyρ]
  rw [eE]
  refine (bound_first M T dB dβ y t _ hM1 hTM hTt hdB hy1 hZ).trans ?_
  have hP1 : (dβ : ℝ) * A2 ≤ g2 ^ M := hg.trans (ExpAlpha.le_pow_self' g2 hg2 M hM1)
  have hP2 : (M : ℝ) * ((C0s : ℝ) ^ Q) ^ M ≤ 2 ^ M * ((C0s : ℝ) ^ Q) ^ M :=
    mul_le_mul_of_nonneg_right hM2 hX0
  have hP3 : (C1 : ℝ) ^ K * (1 / (K.factorial : ℝ))
      ≤ ((C1 : ℝ) ^ r) ^ M * (Real.exp (r : ℝ) ^ M * Linv) :=
    mul_le_mul hC1K hfac hfac0 (pow_nonneg (pow_nonneg hC1R0 r) M)
  have hg2M0 : (0 : ℝ) ≤ g2 ^ M := pow_nonneg (by linarith) M
  have hZb : (dβ : ℝ) * (A2 * ((M : ℝ) * ((C0s : ℝ) ^ Q) ^ M)
        * ((C1 : ℝ) ^ K * (1 / (K.factorial : ℝ))))
      ≤ g2 ^ M * (2 ^ M * ((C0s : ℝ) ^ Q) ^ M)
        * (((C1 : ℝ) ^ r) ^ M * (Real.exp (r : ℝ) ^ M * Linv)) := by
    have e6 : (dβ : ℝ) * (A2 * ((M : ℝ) * ((C0s : ℝ) ^ Q) ^ M)
          * ((C1 : ℝ) ^ K * (1 / (K.factorial : ℝ))))
        = ((dβ : ℝ) * A2) * ((M : ℝ) * ((C0s : ℝ) ^ Q) ^ M)
          * ((C1 : ℝ) ^ K * (1 / (K.factorial : ℝ))) := by ring
    rw [e6]
    exact mul_le_mul
      (mul_le_mul hP1 hP2 (mul_nonneg hMR0 hX0) hg2M0) hP3 hCK0
      (mul_nonneg hg2M0 (mul_nonneg (pow_nonneg (by norm_num) M) hX0))
  have hbase0 : (0 : ℝ) ≤ (dB : ℝ) * y := mul_nonneg (Nat.cast_nonneg dB) (by linarith)
  have eG : ((dB : ℝ) * y) ^ M * (g2 ^ M * (2 ^ M * ((C0s : ℝ) ^ Q) ^ M)
        * (((C1 : ℝ) ^ r) ^ M * (Real.exp (r : ℝ) ^ M * Linv)))
      = ((dB : ℝ) * y * g2 * (2 * (C0s : ℝ) ^ Q) * ((C1 : ℝ) ^ r * Real.exp (r : ℝ))) ^ M
        * Linv := by ring
  have hfin : ((dB : ℝ) * y) ^ M * ((dβ : ℝ) * (A2 * ((M : ℝ) * ((C0s : ℝ) ^ Q) ^ M)
        * ((C1 : ℝ) ^ K * (1 / (K.factorial : ℝ)))))
      ≤ ((dB : ℝ) * y * g2 * (2 * (C0s : ℝ) ^ Q) * ((C1 : ℝ) ^ r * Real.exp (r : ℝ))) ^ M
        * Linv :=
    (mul_le_mul_of_nonneg_left hZb (pow_nonneg hbase0 M)).trans (le_of_eq eG)
  have h9 : ((M : ℝ) ^ M) ^ (1 + t)
        * (((dB : ℝ) * y * g2 * (2 * (C0s : ℝ) ^ Q) * ((C1 : ℝ) ^ r * Real.exp (r : ℝ))) ^ M
          * Linv)
      = ((M : ℝ) ^ M) ^ (1 + t)
        * ((dB : ℝ) * y * g2 * (2 * (C0s : ℝ) ^ Q) * ((C1 : ℝ) ^ r * Real.exp (r : ℝ))) ^ M
        * (((M : ℝ) ^ M) ^ ν)⁻¹ := by
    rw [hLinv]
    exact (mul_assoc _ _ _).symm
  refine (mul_le_mul_of_nonneg_left hfin (Real.rpow_nonneg hLpos.le (1 + t))).trans ?_
  rw [h9]
  exact rpow_assemble ((M : ℝ) ^ M) hL1 (1 + t) (δ / 8) ν (-(n - 2 * δ)) _ hHb hex

set_option maxHeartbeats 400000 in
/-- **The numerical lemma.** -/
theorem numerics (n e r s c1 c2 dB dβ C0s C1 : ℕ) (ρ A1 A2 δ : ℝ) (hn : 1 ≤ n) (he : 1 ≤ e)
    (hs : 1 ≤ s) (hdB : 1 ≤ dB) (hdβ : 1 ≤ dβ) (hC0s : 1 ≤ C0s) (hC1 : 1 ≤ C1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hslope : (1 + (n : ℝ) - δ) * (e : ℝ) ≤ (r : ℝ)) :
    ∃ Q M1 : ℕ, 1 ≤ Q ∧ ∀ M : ℕ, M1 ≤ M → ∃ K : ℕ, 1 ≤ M ∧ 1 ≤ K ∧
      e * K * Q + e * M ≤ r * M * Q ∧
      M * r * s + (c1 + 1) * e * s + e * s * c2 ≤ e * s * K + M ∧
      M * r + e * c2 + c1 + 1 ≤ e * K + M ∧
      ∀ T : ℕ, T + e * K ≤ M * r + e * c2 + c1 →
        (((M - 1).factorial * dB ^ T * dβ : ℕ) : ℝ)
            * ((T.factorial : ℝ) * (A1 * ((C0s ^ (M * Q) : ℕ) : ℝ)) / ρ ^ T)
          ≤ ((M : ℝ) ^ M) ^ (1 + δ) ∧
        (((M - 1).factorial * dB ^ T * dβ : ℕ) : ℝ)
            * ((T.factorial : ℝ) * (A2 * ((M * C0s ^ (M * Q) : ℕ) : ℝ)
                * ((C1 : ℝ) ^ K / (K.factorial : ℝ))) / ρ ^ T)
          ≤ ((M : ℝ) ^ M) ^ (-((n : ℝ) - 2 * δ)) := by
  -- the hypotheses in ℝ
  have heR : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hdβR : (1 : ℝ) ≤ (dβ : ℝ) := by exact_mod_cast hdβ
  have hdBR : (1 : ℝ) ≤ (dB : ℝ) := by exact_mod_cast hdB
  have hC0R : (1 : ℝ) ≤ (C0s : ℝ) := by exact_mod_cast hC0s
  have hC1R : (1 : ℝ) ≤ (C1 : ℝ) := by exact_mod_cast hC1
  have her : (e : ℝ) ≤ (r : ℝ) := num_er (n : ℝ) (e : ℝ) (r : ℝ) δ hnR heR hδ1 hslope
  have hre : e ≤ r := by exact_mod_cast her
  -- the choice of Q, and the exponents
  obtain ⟨Q, hQ1, hQR, hQe, hQδ⟩ := num_Q e s δ he hs hδ0
  have hQ1R : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
  have hQposR : (0 : ℝ) < (Q : ℝ) := by linarith
  obtain ⟨t, ν, htQ, hνQ, hν1, hex1, hex2⟩ :=
    num_exps (n : ℝ) (e : ℝ) (Q : ℝ) δ hnR heR hQposR hδ0 hδ1 hQδ
  -- the constants
  have hy1 : 1 ≤ ρ⁻¹ := by
    rw [← one_div, le_div_iff₀ hρ0]
    linarith
  obtain ⟨g1, hg1def⟩ : ∃ g1 : ℝ, g1 = (dβ : ℝ) * (A1 + 1) := ⟨_, rfl⟩
  obtain ⟨g2, hg2def⟩ : ∃ g2 : ℝ, g2 = (dβ : ℝ) * (A2 + 1) := ⟨_, rfl⟩
  have hg1 : 1 ≤ g1 := by
    rw [hg1def]
    exact one_le_mul_of_one_le_of_one_le hdβR (by linarith)
  have hg2 : 1 ≤ g2 := by
    rw [hg2def]
    exact one_le_mul_of_one_le_of_one_le hdβR (by linarith)
  have hgA1 : (dβ : ℝ) * A1 ≤ g1 := by
    rw [hg1def]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hgA2 : (dβ : ℝ) * A2 ≤ g2 := by
    rw [hg2def]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hCQ : 1 ≤ (C0s : ℝ) ^ Q := one_le_pow₀ hC0R
  have hC1r : 1 ≤ (C1 : ℝ) ^ r := one_le_pow₀ hC1R
  have hexp : 1 ≤ Real.exp (r : ℝ) := by
    have h := Real.add_one_le_exp (r : ℝ)
    have h' : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith
  have hG1 : 1 ≤ (dB : ℝ) * ρ⁻¹ * g1 * (C0s : ℝ) ^ Q :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hdBR hy1) hg1) hCQ
  have hG3 : 1 ≤ (dB : ℝ) * ρ⁻¹ * g2 * (2 * (C0s : ℝ) ^ Q)
      * ((C1 : ℝ) ^ r * Real.exp (r : ℝ)) :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hdBR hy1) hg2)
        (by linarith))
      (one_le_mul_of_one_le_of_one_le hC1r hexp)
  obtain ⟨Ha, hHa⟩ := ExpAlpha.const_pow_le _ (δ / 8) hG1 (by linarith)
  obtain ⟨Hb, hHb⟩ := ExpAlpha.const_pow_le _ (δ / 8) hG3 (by linarith)
  obtain ⟨c3, hc3def⟩ : ∃ c3 : ℕ, c3 = e + e * c2 + c1 + 1 := ⟨_, rfl⟩
  have hc3R : (c3 : ℝ) = (e : ℝ) + (e : ℝ) * (c2 : ℝ) + (c1 : ℝ) + 1 := by
    rw [hc3def]
    push_cast
    ring
  have hc3one : (1 : ℝ) ≤ (c3 : ℝ) := by
    have h5 : (0 : ℝ) ≤ (e : ℝ) * (c2 : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h6 : (0 : ℝ) ≤ (c1 : ℝ) := Nat.cast_nonneg _
    linarith
  obtain ⟨c4, hc4def⟩ : ∃ c4 : ℕ, c4 = 2 * (c1 + 2 + c2) * e * s := ⟨_, rfl⟩
  refine ⟨Q, Ha + Hb + c4 + 2 * c3 + ⌈8 * (c3 : ℝ) / δ⌉₊ + 2, hQ1, ?_⟩
  intro M hM
  have hMa : Ha ≤ M := by omega
  have hMb : Hb ≤ M := by omega
  have hM1 : 1 ≤ M := by omega
  have hMc4 : c4 ≤ M := by omega
  have hMc3 : 2 * c3 ≤ M := by omega
  have hMceil : ⌈8 * (c3 : ℝ) / δ⌉₊ ≤ M := by omega
  have hMR0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hMδ : 8 * (c3 : ℝ) ≤ (M : ℝ) * δ := by
    have h5 : 8 * (c3 : ℝ) / δ ≤ ((⌈8 * (c3 : ℝ) / δ⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have h6 : ((⌈8 * (c3 : ℝ) / δ⌉₊ : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMceil
    exact (div_le_iff₀ hδ0).mp (h5.trans h6)
  have hMδ8 : (8 : ℝ) ≤ (M : ℝ) * δ := by linarith
  rw [hc3R] at hMδ
  rw [hc4def] at hMc4
  rw [hc3def] at hMc3
  have hMc3R : 2 * ((e : ℝ) + (e : ℝ) * (c2 : ℝ) + (c1 : ℝ) + 1) ≤ (M : ℝ) := by
    exact_mod_cast hMc3
  -- the choice of K
  obtain ⟨K, hKpos, hKrM, hcond1, hcond2, hcond3, hK2R⟩ :=
    num_K e r s c1 c2 Q M he hre hs hQ1 hQR hQe hMc4 hMc3
  refine ⟨K, hM1, hKpos, hcond1, hcond2, hcond3, ?_⟩
  intro T hT
  have hTR : (T : ℝ) + (e : ℝ) * (K : ℝ) ≤ (M : ℝ) * (r : ℝ) + (e : ℝ) * (c2 : ℝ) + (c1 : ℝ) := by
    exact_mod_cast hT
  obtain ⟨hTMR, hTt⟩ := num_T (e : ℝ) (r : ℝ) (M : ℝ) (Q : ℝ) (K : ℝ) (c1 : ℝ) (c2 : ℝ) (T : ℝ)
    δ t hQposR hMR0 hQe hMc3R hMδ htQ hK2R hTR
  have hTM : T ≤ M := by exact_mod_cast hTMR.le
  have hνK : ν * (M : ℝ) ≤ (K : ℝ) :=
    num_nu (n : ℝ) (e : ℝ) (r : ℝ) (M : ℝ) (Q : ℝ) (K : ℝ) δ ν heR hQposR hMR0 hslope hMδ8
      hνQ hK2R
  exact ⟨num_size M T Q dB dβ C0s ρ ρ⁻¹ A1 δ t g1 hM1 hTM hTt hdB rfl hy1 hA1 hg1 hgA1
      (hHa M hMa) hex1,
    num_small M T Q K r dB dβ C0s C1 ρ ρ⁻¹ A2 δ (n : ℝ) t ν g2 hM1 hTM hTt hdB hC1 rfl hy1 hA2
      hg2 hgA2 hν1 hνK hKrM (hHb M hMb) hex2⟩

end EFun

end
