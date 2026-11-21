-- Arithmetic of small integer forms (no frames here).
--   transfer_full : integer vectors b_k spanning ℚ^l, |b_k| ≤ H, |∑ b_{k,ι} ϑ_ι| ≤ ε
--                   ⇒ |ϑ_ι0| ≤ l! · ε · H^(l-1)       (Cramer, and |det| ≥ 1 for a nonzero integer);
--   transfer_sub  : if the b_k span (over ℚ) the same space as given rational vectors m_i ≠ 0, and
--                   this space is not everything, and the ϑ_ι are ℚ-linearly independent, then
--                   c ≤ ε · H^(d-2) with c > 0 depending only on ϑ and the m_i
--                   (elimination of one coordinate at a time).
import Mathlib
import ClaudeLean.DetArg
import ClaudeLean.EFRank

set_option linter.deprecated false

noncomputable section

namespace EFun

/-! ### The full rank case -/

/-- The matrix of the selected forms, over `ℤ`. -/
def selI {l T : ℕ} (b : Fin T → Fin l → ℤ) (B0 : Fin l → Fin T) : Matrix (Fin l) (Fin l) ℤ :=
  Matrix.of fun s ι => b (B0 s) ι

/-- The same matrix over `ℂ`. -/
def selC {l T : ℕ} (b : Fin T → Fin l → ℤ) (B0 : Fin l → Fin T) : Matrix (Fin l) (Fin l) ℂ :=
  (selI b B0).map (fun x : ℤ => (x : ℂ))

theorem cramer_col {l : ℕ} (F : Matrix (Fin l) (Fin l) ℂ) (ϑ : Fin l → ℂ) (ι0 : Fin l) :
    F.det * ϑ ι0 = (F.updateCol ι0 (F.mulVec ϑ)).det := by
  have hc : F.cramer (F.mulVec ϑ) = F.det • ϑ := by
    rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have h2 := congrFun hc ι0
  rw [Matrix.cramer_apply] at h2
  have h3 : (F.det • ϑ) ι0 = F.det * ϑ ι0 := rfl
  exact h3.symm.trans h2.symm

theorem transfer_full {l T : ℕ} (ϑ : Fin l → ℂ) (b : Fin T → Fin l → ℤ)
    (hspan : ∀ u : Fin l → ℚ, (∀ k, ∑ ι, u ι * ((b k ι : ℤ) : ℚ) = 0) → u = 0)
    (H ε : ℝ) (hb : ∀ k ι, |((b k ι : ℤ) : ℝ)| ≤ H)
    (hε : ∀ k, ‖∑ ι, ((b k ι : ℤ) : ℂ) * ϑ ι‖ ≤ ε) (ι0 : Fin l) :
    ‖ϑ ι0‖ ≤ (l.factorial : ℝ) * (ε * H ^ (l - 1)) := by
  obtain ⟨B0, hB0⟩ := exists_minor (fun (ι : Fin l) (k : Fin T) => ((b k ι : ℤ) : ℚ)) hspan
  have hB0' : (Matrix.of fun (j j' : Fin l) => ((b (B0 j') j : ℤ) : ℚ)).det ≠ 0 := hB0
  have e1 : (Matrix.of fun (j j' : Fin l) => ((b (B0 j') j : ℤ) : ℚ))
      = ((selI b B0).map (fun x : ℤ => (x : ℚ))).transpose := by
    ext j j'
    rfl
  have e2 : (Matrix.of fun (j j' : Fin l) => ((b (B0 j') j : ℤ) : ℚ)).det
      = (((selI b B0).det : ℤ) : ℚ) := by
    rw [e1, Matrix.det_transpose]
    exact (Int.cast_det (selI b B0)).symm
  have hI : (selI b B0).det ≠ 0 := by
    intro h0
    apply hB0'
    rw [e2, h0, Int.cast_zero]
  have hdetF : (selC b B0).det = (((selI b B0).det : ℤ) : ℂ) := (Int.cast_det (selI b B0)).symm
  have h1 : 1 ≤ ‖(selC b B0).det‖ := by
    rw [hdetF, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hI
  have hcr := cramer_col (selC b B0) ϑ ι0
  have hentry : ∀ s ι, ‖((selC b B0).updateCol ι0 ((selC b B0).mulVec ϑ)) s ι‖
      ≤ (fun _ : Fin l => (1 : ℝ)) s * (fun ι : Fin l => if ι = ι0 then ε else H) ι := by
    intro s ι
    show ‖((selC b B0).updateCol ι0 ((selC b B0).mulVec ϑ)) s ι‖
      ≤ 1 * (if ι = ι0 then ε else H)
    rw [Matrix.updateCol_apply, one_mul]
    by_cases hi : ι = ι0
    · rw [if_pos hi, if_pos hi]
      have hv : (selC b B0).mulVec ϑ s = ∑ ι', ((b (B0 s) ι' : ℤ) : ℂ) * ϑ ι' := rfl
      rw [hv]
      exact hε (B0 s)
    · rw [if_neg hi, if_neg hi]
      show ‖((b (B0 s) ι : ℤ) : ℂ)‖ ≤ H
      rw [Complex.norm_intCast]
      exact hb (B0 s) ι
  have hfin : ‖ϑ ι0‖ ≤ ‖(selC b B0).det * ϑ ι0‖ := by
    rw [norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) h1
  rw [hcr] at hfin
  refine hfin.trans ((ExpAlpha.norm_det_le_rank_one _ (fun _ : Fin l => (1 : ℝ))
    (fun ι : Fin l => if ι = ι0 then ε else H) hentry).trans (le_of_eq ?_))
  rw [Finset.prod_const_one, one_mul, ExpAlpha.prod_ite_single ι0 ε H]

/-! ### Elimination of one coordinate -/

theorem exists_succAbove_of_ne {d : ℕ} (κ0 ι : Fin (d + 1)) (h : ι ≠ κ0) :
    ∃ j, κ0.succAbove j = ι := by
  exact Fin.exists_succAbove_eq h

/-- A vector with one more coordinate. -/
def insZ {d : ℕ} (κ0 : Fin (d + 1)) (a : ℚ) (q : Fin d → ℚ) : Fin (d + 1) → ℚ :=
  Fin.insertNth (α := fun _ => ℚ) κ0 a q

theorem insZ_same {d : ℕ} (κ0 : Fin (d + 1)) (a : ℚ) (q : Fin d → ℚ) : insZ κ0 a q κ0 = a := by
  exact Fin.insertNth_apply_same (α := fun _ => ℚ) κ0 a q

theorem insZ_succAbove {d : ℕ} (κ0 : Fin (d + 1)) (a : ℚ) (q : Fin d → ℚ) (j : Fin d) :
    insZ κ0 a q (κ0.succAbove j) = q j := by
  exact Fin.insertNth_apply_succAbove (α := fun _ => ℚ) κ0 a q j

theorem sum_insZ {d : ℕ} (κ0 : Fin (d + 1)) (a : ℚ) (q : Fin d → ℚ) (f : Fin (d + 1) → ℚ) :
    ∑ ι, insZ κ0 a q ι * f ι = a * f κ0 + ∑ j, q j * f (κ0.succAbove j) := by
  rw [Fin.sum_univ_succAbove _ κ0, insZ_same]
  exact congrArg (fun t => a * f κ0 + t)
    (Finset.sum_congr rfl (fun j _ => by rw [insZ_succAbove]))

/-- The new numbers after the elimination of the coordinate `κ0` by the relation `u`. -/
def elimϑ {d : ℕ} (κ0 : Fin (d + 1)) (u : Fin (d + 1) → ℚ) (ϑ : Fin (d + 1) → ℂ) : Fin d → ℂ :=
  fun j => ϑ (κ0.succAbove j) - ϑ κ0 * (((u (κ0.succAbove j) / u κ0 : ℚ)) : ℂ)

theorem elim_identity {d : ℕ} (κ0 : Fin (d + 1)) (u : Fin (d + 1) → ℚ) (hu : u κ0 ≠ 0)
    (ϑ x : Fin (d + 1) → ℂ) (hx : ∑ ι, ((u ι : ℚ) : ℂ) * x ι = 0) :
    ∑ ι, x ι * ϑ ι = ∑ j, x (κ0.succAbove j) * elimϑ κ0 u ϑ j := by
  have hU : ((u κ0 : ℚ) : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hu
  rw [Fin.sum_univ_succAbove _ κ0] at hx
  have hx0 : x κ0 = -(∑ j, ((u (κ0.succAbove j) : ℚ) : ℂ) * x (κ0.succAbove j))
      / ((u κ0 : ℚ) : ℂ) := by
    rw [eq_div_iff hU]
    linear_combination hx
  have t1 : ∑ j, x (κ0.succAbove j) * elimϑ κ0 u ϑ j
      = ∑ j, (x (κ0.succAbove j) * ϑ (κ0.succAbove j)
          - ϑ κ0 * (((u (κ0.succAbove j) : ℚ) : ℂ) * x (κ0.succAbove j) / ((u κ0 : ℚ) : ℂ))) :=
    Finset.sum_congr rfl (fun j _ => by
      unfold elimϑ
      rw [Rat.cast_div]
      ring)
  have t2 : ∑ j, (x (κ0.succAbove j) * ϑ (κ0.succAbove j)
          - ϑ κ0 * (((u (κ0.succAbove j) : ℚ) : ℂ) * x (κ0.succAbove j) / ((u κ0 : ℚ) : ℂ)))
      = ∑ j, x (κ0.succAbove j) * ϑ (κ0.succAbove j)
        - ∑ j, ϑ κ0 * (((u (κ0.succAbove j) : ℚ) : ℂ) * x (κ0.succAbove j)
            / ((u κ0 : ℚ) : ℂ)) := by
    rw [Finset.sum_sub_distrib]
  have t3 : ∑ j, ϑ κ0 * (((u (κ0.succAbove j) : ℚ) : ℂ) * x (κ0.succAbove j) / ((u κ0 : ℚ) : ℂ))
      = ϑ κ0 * ((∑ j, ((u (κ0.succAbove j) : ℚ) : ℂ) * x (κ0.succAbove j))
          / ((u κ0 : ℚ) : ℂ)) := by
    rw [Finset.sum_div, Finset.mul_sum]
  rw [Fin.sum_univ_succAbove _ κ0, t1, t2, t3, hx0]
  ring

/-- The data of the problem: the integer vectors `b_k` lie in the `ℚ`-span of the `m_i`, span it,
have size `≤ H`, and the form `∑ ϑ_ι x_ι` is `≤ ε` on them. -/
structure SmallForms (d : ℕ) (ϑ : Fin d → ℂ) (r : ℕ) (m : Fin r → Fin d → ℚ) (T : ℕ)
    (b : Fin T → Fin d → ℤ) (H ε : ℝ) : Prop where
  mem : ∀ u : Fin d → ℚ, (∀ i, ∑ ι, u ι * m i ι = 0) →
    ∀ k, ∑ ι, u ι * ((b k ι : ℤ) : ℚ) = 0
  span : ∀ u : Fin d → ℚ, (∀ k, ∑ ι, u ι * ((b k ι : ℤ) : ℚ) = 0) →
    ∀ i, ∑ ι, u ι * m i ι = 0
  size : ∀ k ι, |((b k ι : ℤ) : ℝ)| ≤ H
  small : ∀ k, ‖∑ ι, ((b k ι : ℤ) : ℂ) * ϑ ι‖ ≤ ε

/-- `ϑ` is linearly independent over `ℚ`. -/
def IndepQ {d : ℕ} (ϑ : Fin d → ℂ) : Prop :=
  ∀ q : Fin d → ℚ, ∑ ι, ϑ ι * ((q ι : ℚ) : ℂ) = 0 → q = 0

theorem IndepQ.ne_zero {d : ℕ} {ϑ : Fin d → ℂ} (h : IndepQ ϑ) (ι0 : Fin d) : ϑ ι0 ≠ 0 := by
  intro h0
  have h1 : ∑ ι, ϑ ι * (((if ι = ι0 then (1 : ℚ) else 0 : ℚ)) : ℂ) = 0 := by
    refine Finset.sum_eq_zero (fun ι _ => ?_)
    by_cases hι : ι = ι0
    · rw [hι, h0, zero_mul]
    · rw [if_neg hι, Rat.cast_zero, mul_zero]
  have h2 := congrFun (h (fun ι => if ι = ι0 then (1 : ℚ) else 0) h1) ι0
  have h3 : (if ι0 = ι0 then (1 : ℚ) else 0) = 0 := h2
  rw [if_pos rfl] at h3
  exact one_ne_zero h3

theorem transfer_full' {d r T : ℕ} (ϑ : Fin d → ℂ) (m : Fin r → Fin d → ℚ)
    (hfull : ∀ u : Fin d → ℚ, (∀ i, ∑ ι, u ι * m i ι = 0) → u = 0)
    (b : Fin T → Fin d → ℤ) (H ε : ℝ) (hS : SmallForms d ϑ r m T b H ε) (ι0 : Fin d) :
    ‖ϑ ι0‖ ≤ (d.factorial : ℝ) * (ε * H ^ (d - 1)) := by
  obtain ⟨_, h2, h3, h4⟩ := hS
  exact transfer_full ϑ b (fun u hu => hfull u (h2 u hu)) H ε h3 h4 ι0

theorem elim_indep {d : ℕ} (κ0 : Fin (d + 1)) (u : Fin (d + 1) → ℚ) (ϑ : Fin (d + 1) → ℂ)
    (hϑ : IndepQ ϑ) : IndepQ (elimϑ κ0 u ϑ) := by
  intro q' hq'
  have t : ∀ j, elimϑ κ0 u ϑ j * ((q' j : ℚ) : ℂ)
      = ϑ (κ0.succAbove j) * ((q' j : ℚ) : ℂ)
        - ϑ κ0 * (((q' j * (u (κ0.succAbove j) / u κ0) : ℚ)) : ℂ) := by
    intro j
    unfold elimϑ
    rw [Rat.cast_mul]
    ring
  have t2 : ∑ j, elimϑ κ0 u ϑ j * ((q' j : ℚ) : ℂ)
      = ∑ j, ϑ (κ0.succAbove j) * ((q' j : ℚ) : ℂ)
        - ϑ κ0 * ∑ j, (((q' j * (u (κ0.succAbove j) / u κ0) : ℚ)) : ℂ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => t j)
  have ha : (((-∑ j, q' j * (u (κ0.succAbove j) / u κ0) : ℚ)) : ℂ)
      = -∑ j, (((q' j * (u (κ0.succAbove j) / u κ0) : ℚ)) : ℂ) := by
    rw [Rat.cast_neg, Rat.cast_sum]
  have h1 : ∑ ι, ϑ ι * ((insZ κ0 (-∑ j, q' j * (u (κ0.succAbove j) / u κ0)) q' ι : ℚ) : ℂ)
      = 0 := by
    rw [Fin.sum_univ_succAbove _ κ0, insZ_same, ha]
    have e3 : ∑ j, ϑ (κ0.succAbove j)
          * ((insZ κ0 (-∑ j, q' j * (u (κ0.succAbove j) / u κ0)) q' (κ0.succAbove j) : ℚ) : ℂ)
        = ∑ j, ϑ (κ0.succAbove j) * ((q' j : ℚ) : ℂ) :=
      Finset.sum_congr rfl (fun j _ => by rw [insZ_succAbove])
    rw [e3]
    rw [t2] at hq'
    linear_combination hq'
  have h2 := hϑ _ h1
  funext j
  have h3 := congrFun h2 (κ0.succAbove j)
  rw [insZ_succAbove] at h3
  exact h3

theorem elim_ne_zero {d r : ℕ} (κ0 : Fin (d + 1)) (u : Fin (d + 1) → ℚ) (hu : u κ0 ≠ 0)
    (m : Fin r → Fin (d + 1) → ℚ) (hum : ∀ i, ∑ ι, u ι * m i ι = 0) (hm : ∃ i, m i ≠ 0) :
    ∃ i, (fun j : Fin d => m i (κ0.succAbove j)) ≠ 0 := by
  obtain ⟨i, hi⟩ := hm
  refine ⟨i, fun h0 => hi ?_⟩
  have h0' : ∀ j, m i (κ0.succAbove j) = 0 := fun j => congrFun h0 j
  have h1 := hum i
  rw [Fin.sum_univ_succAbove _ κ0] at h1
  have h2 : ∑ j, u (κ0.succAbove j) * m i (κ0.succAbove j) = 0 :=
    Finset.sum_eq_zero (fun j _ => by rw [h0' j, mul_zero])
  rw [h2, add_zero] at h1
  have h3 : m i κ0 = 0 := (mul_eq_zero.mp h1).resolve_left hu
  funext ι
  by_cases hι : ι = κ0
  · rw [hι]
    exact h3
  · obtain ⟨j, hj⟩ := exists_succAbove_of_ne κ0 ι hι
    rw [← hj]
    exact h0' j

theorem elim_small {d r T : ℕ} (κ0 : Fin (d + 1)) (u : Fin (d + 1) → ℚ) (hu : u κ0 ≠ 0)
    (ϑ : Fin (d + 1) → ℂ) (m : Fin r → Fin (d + 1) → ℚ)
    (hum : ∀ i, ∑ ι, u ι * m i ι = 0) (b : Fin T → Fin (d + 1) → ℤ) (H ε : ℝ)
    (hS : SmallForms (d + 1) ϑ r m T b H ε) :
    SmallForms d (elimϑ κ0 u ϑ) r (fun i j => m i (κ0.succAbove j)) T
      (fun k j => b k (κ0.succAbove j)) H ε := by
  obtain ⟨h1, h2, h3, h4⟩ := hS
  refine ⟨?_, ?_, fun k j => h3 k (κ0.succAbove j), ?_⟩
  · intro u' hu' k
    have hm0 : ∀ i, ∑ ι, insZ κ0 0 u' ι * m i ι = 0 := by
      intro i
      rw [sum_insZ, zero_mul, zero_add]
      exact hu' i
    have hb0 := h1 (insZ κ0 0 u') hm0 k
    rw [sum_insZ κ0 0 u' (fun ι => ((b k ι : ℤ) : ℚ)), zero_mul, zero_add] at hb0
    exact hb0
  · intro u' hu' i
    have hb0 : ∀ k, ∑ ι, insZ κ0 0 u' ι * ((b k ι : ℤ) : ℚ) = 0 := by
      intro k
      rw [sum_insZ κ0 0 u' (fun ι => ((b k ι : ℤ) : ℚ)), zero_mul, zero_add]
      exact hu' k
    have hm0 := h2 (insZ κ0 0 u') hb0 i
    rw [sum_insZ, zero_mul, zero_add] at hm0
    exact hm0
  · intro k
    have hq : ∑ ι, u ι * ((b k ι : ℤ) : ℚ) = 0 := h1 u hum k
    have hx : ∑ ι, ((u ι : ℚ) : ℂ) * ((b k ι : ℤ) : ℂ) = 0 := by
      have h5 := congrArg (fun t : ℚ => (t : ℂ)) hq
      have h6 : ((∑ ι, u ι * ((b k ι : ℤ) : ℚ) : ℚ) : ℂ) = ((0 : ℚ) : ℂ) := h5
      rw [Rat.cast_sum, Rat.cast_zero] at h6
      refine Eq.trans (Finset.sum_congr rfl (fun ι _ => ?_)) h6
      rw [Rat.cast_mul, Rat.cast_intCast]
    have hid := elim_identity κ0 u hu ϑ (fun ι => ((b k ι : ℤ) : ℂ)) hx
    have h7 : ∑ j, ((b k (κ0.succAbove j) : ℤ) : ℂ) * elimϑ κ0 u ϑ j
        = ∑ ι, ((b k ι : ℤ) : ℂ) * ϑ ι := hid.symm
    exact (le_of_eq (congrArg (fun t : ℂ => ‖t‖) h7)).trans (h4 k)

/-! ### The case of a proper subspace -/

theorem transfer_sub : ∀ (d : ℕ) (ϑ : Fin d → ℂ), IndepQ ϑ →
    ∀ (r : ℕ) (m : Fin r → Fin d → ℚ), (∃ i, m i ≠ 0) →
    (∃ u : Fin d → ℚ, u ≠ 0 ∧ ∀ i, ∑ ι, u ι * m i ι = 0) →
    ∃ c : ℝ, 0 < c ∧ ∀ (T : ℕ) (b : Fin T → Fin d → ℤ) (H ε : ℝ), 1 ≤ H → 0 ≤ ε →
      SmallForms d ϑ r m T b H ε → c ≤ ε * H ^ (d - 2) := by
  intro d
  induction d with
  | zero =>
    intro ϑ _ r m hm _
    obtain ⟨i, hi⟩ := hm
    exact absurd (show m i = 0 from funext (fun ι => Fin.elim0 ι)) hi
  | succ d ih =>
    intro ϑ hϑ r m hm hu
    obtain ⟨u, hu0, hum⟩ := hu
    obtain ⟨κ0, hκ0⟩ := Function.ne_iff.mp hu0
    have hκ : u κ0 ≠ 0 := hκ0
    have hϑ' := elim_indep κ0 u ϑ hϑ
    have hm' := elim_ne_zero κ0 u hκ m hum hm
    by_cases hfull : ∀ u' : Fin d → ℚ,
        (∀ i, ∑ j, u' j * (fun i j => m i (κ0.succAbove j)) i j = 0) → u' = 0
    · obtain ⟨i, hi⟩ := hm'
      obtain ⟨j0, _⟩ := Function.ne_iff.mp hi
      have hne : elimϑ κ0 u ϑ j0 ≠ 0 := hϑ'.ne_zero j0
      have hf : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast d.factorial_pos
      refine ⟨‖elimϑ κ0 u ϑ j0‖ / (d.factorial : ℝ), div_pos (norm_pos_iff.mpr hne) hf, ?_⟩
      intro T b H ε _ _ hS
      have h1 := transfer_full' (elimϑ κ0 u ϑ) (fun i j => m i (κ0.succAbove j)) hfull
        (fun k j => b k (κ0.succAbove j)) H ε (elim_small κ0 u hκ ϑ m hum b H ε hS) j0
      have e : d + 1 - 2 = d - 1 := by omega
      rw [e]
      exact (div_le_iff₀ hf).mpr (h1.trans (le_of_eq (mul_comm _ _)))
    · have hex : ∃ u' : Fin d → ℚ, u' ≠ 0
          ∧ ∀ i, ∑ j, u' j * (fun i j => m i (κ0.succAbove j)) i j = 0 := by
        by_contra hcon
        apply hfull
        intro u' hu'
        by_contra hne
        exact hcon ⟨u', hne, hu'⟩
      obtain ⟨c, hc, hcb⟩ := ih (elimϑ κ0 u ϑ) hϑ' r (fun i j => m i (κ0.succAbove j)) hm' hex
      refine ⟨c, hc, ?_⟩
      intro T b H ε hH hε hS
      have h1 := hcb T (fun k j => b k (κ0.succAbove j)) H ε hH hε
        (elim_small κ0 u hκ ϑ m hum b H ε hS)
      have h2 : H ^ (d - 2) ≤ H ^ (d + 1 - 2) := pow_le_pow_right₀ hH (by omega)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hε)

end EFun

end
