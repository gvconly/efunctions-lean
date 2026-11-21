-- Problem 1 in the form of Corollary 1 of the note: the exponent d · n₁(F, α), where n₁(F, α) is the
-- dimension over ℚ of the span of the elementary symmetric functions e_0, …, e_d of the numbers
-- F(α_1), …, F(α_d), the α_j being the conjugates of α (the complex roots of its minimal polynomial).
--   chi_map_roots   : chi = ∏_{r ∈ R} (X - F(r)) for a multiset R of d distinct complex numbers
--                     which are images of θ under ring homomorphisms K → ℂ;
--   chi_coeff_esymm : the coefficients of chi are ± the elementary symmetric functions of the F(r);
--   irr_measure_sym : the measure with the exponent d · dim Span{e_k(F(r))};
--   conjVals, n1    : the definitions for K = ℚ(α);
--   problem1_sym    : |F(α) - p/q| ≥ C q^(-d n₁(F,α) - ε);   n1_le : n₁(F, α) ≤ d + 1.
import Mathlib
import ClaudeLean.EFProb1
import ClaudeLean.EFMatD
import ClaudeLean.EFDim

set_option linter.deprecated false

noncomputable section

namespace EFun

/-! ### The complex roots of a rational polynomial -/

theorem card_aroots_C (p : Polynomial ℚ) : Multiset.card (p.aroots ℂ) = p.natDegree := by
  rw [Polynomial.aroots_def, Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits _),
    Polynomial.natDegree_map]

theorem nodup_aroots_C (p : Polynomial ℚ) (hp : Irreducible p) : (p.aroots ℂ).Nodup :=
  (Polynomial.nodup_aroots_iff_of_splits hp.ne_zero (IsAlgClosed.splits _)).mpr hp.separable

/-! ### From `RepR` to complex numbers -/

theorem rep_to_complex {n : ℕ} (v : Fin n → ℝ) (x : ℝ) (hx : RepR v x) (m : ℕ) :
    ∃ (e : ℤ) (r : Fin (n + 1) → ℤ), e ≠ 0 ∧
      (e : ℂ) * ((-1 : ℂ) ^ m * ((x : ℝ) : ℂ)) = ∑ l, (r l : ℂ) * consC v l := by
  obtain ⟨e, r, he, hr⟩ := hx
  have hc := congrArg (fun t : ℝ => (t : ℂ)) hr
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sum,
    Complex.ofReal_intCast] at hc
  refine ⟨e, fun l => (-1) ^ m * r l, he, ?_⟩
  have e1 : ∑ l, (((-1) ^ m * r l : ℤ) : ℂ) * consC v l
      = (-1 : ℂ) ^ m * ∑ l, (r l : ℂ) * consC v l := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, mul_assoc]
  have e2 : ∑ l, (r l : ℂ) * consC v l
      = (r 0 : ℂ) + ∑ i : Fin n, (r i.succ : ℂ) * ((v i : ℝ) : ℂ) := by
    rw [Fin.sum_univ_succ]
    show (r 0 : ℂ) * 1 + ∑ i : Fin n, (r i.succ : ℂ) * ((v i : ℝ) : ℂ) = _
    rw [mul_one]
  show (e : ℂ) * ((-1 : ℂ) ^ m * ((x : ℝ) : ℂ)) = ∑ l, (((-1) ^ m * r l : ℤ) : ℂ) * consC v l
  rw [e1, e2, ← hc]
  ring

section General

variable {K : Type} [Field K] [Algebra ℚ K]

/-- **`chi = ∏ (X - F(r))`**, the product over a multiset `R` of `d` distinct complex numbers each
of which is the image of `θ` under a ring homomorphism `K → ℂ`. -/
theorem chi_map_roots {d : ℕ} (b : Module.Basis (Fin d) ℚ K) (θ : K)
    (hb : ∀ i, b i = θ ^ (i : ℕ)) (F : PowerSeries ℚ) (hF : IsEFunction F)
    (hU : ∀ i j, IsEFunction (UG b θ F i j)) (R : Multiset ℂ) (hRn : R.Nodup)
    (hRc : Multiset.card R = d) (hlift : ∀ r ∈ R, ∃ φ : K →+* ℂ, φ θ = r) :
    (chi b θ F hU).map Complex.ofRealHom
      = ((R.map (efun F)).map (fun t => Polynomial.X - Polynomial.C t)).prod := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : Finset ℂ, s = R.toFinset := ⟨_, rfl⟩
  have hcard : Fintype.card ↥s = d := by
    rw [Fintype.card_coe, hs, Multiset.toFinset_card_of_nodup hRn, hRc]
  have hmem0 : ∀ y : ℂ, y ∈ s → y ∈ R := by
    intro y hy
    rw [hs] at hy
    exact Multiset.mem_toFinset.mp hy
  have hmem : ∀ x : ↥s, x.1 ∈ R := fun x => hmem0 x.1 x.2
  have hval : s.val = R := by
    rw [hs, Multiset.toFinset_val, hRn.dedup]
  obtain ⟨σ, -⟩ : ∃ σ : ↥s ≃ Fin d, True := ⟨Fintype.equivFinOfCardEq hcard, trivial⟩
  have hex : ∀ j : Fin d, ∃ φ : K →+* ℂ, φ θ = (σ.symm j).1 :=
    fun j => hlift _ (hmem (σ.symm j))
  choose ψ hψ using hex
  have hinj : Function.Injective (fun j => ψ j θ) := by
    intro j j' h
    have h' : (σ.symm j).1 = (σ.symm j').1 := (hψ j).symm.trans (h.trans (hψ j'))
    exact σ.symm.injective (Subtype.val_injective h')
  have e1 : ∏ j, (Polynomial.X - Polynomial.C (efun F (ψ j θ)) : Polynomial ℂ)
      = ∏ j, (fun x : ↥s => (Polynomial.X - Polynomial.C (efun F x.1) : Polynomial ℂ))
          (σ.symm j) :=
    Finset.prod_congr rfl (fun j _ => by rw [hψ j])
  have e2 : ∏ j, (fun x : ↥s => (Polynomial.X - Polynomial.C (efun F x.1) : Polynomial ℂ))
          (σ.symm j)
      = ∏ x : ↥s, (Polynomial.X - Polynomial.C (efun F x.1) : Polynomial ℂ) :=
    Equiv.prod_comp σ.symm
      (fun x : ↥s => (Polynomial.X - Polynomial.C (efun F x.1) : Polynomial ℂ))
  have e3 : ∏ x : ↥s, (Polynomial.X - Polynomial.C (efun F x.1) : Polynomial ℂ)
      = ∏ x ∈ s, (Polynomial.X - Polynomial.C (efun F x) : Polynomial ℂ) :=
    Finset.prod_coe_sort s (fun x => (Polynomial.X - Polynomial.C (efun F x) : Polynomial ℂ))
  have e4 : ∏ x ∈ s, (Polynomial.X - Polynomial.C (efun F x) : Polynomial ℂ)
      = (Multiset.map (fun x => (Polynomial.X - Polynomial.C (efun F x) : Polynomial ℂ))
          s.val).prod :=
    Finset.prod_eq_multiset_prod s _
  have e6 : (Multiset.map (fun x => (Polynomial.X - Polynomial.C (efun F x) : Polynomial ℂ))
        R).prod
      = ((R.map (efun F)).map (fun t => (Polynomial.X - Polynomial.C t : Polynomial ℂ))).prod :=
    congrArg Multiset.prod
      (Multiset.map_map (fun t => (Polynomial.X - Polynomial.C t : Polynomial ℂ)) (efun F) R).symm
  calc (chi b θ F hU).map Complex.ofRealHom
      = ∏ j, (Polynomial.X - Polynomial.C (efun F (ψ j θ)) : Polynomial ℂ) :=
        chi_map_prod b θ hb F hF hU ψ hinj
    _ = ∏ j, (fun x : ↥s => (Polynomial.X - Polynomial.C (efun F x.1) : Polynomial ℂ))
          (σ.symm j) := e1
    _ = ∏ x : ↥s, (Polynomial.X - Polynomial.C (efun F x.1) : Polynomial ℂ) := e2
    _ = ∏ x ∈ s, (Polynomial.X - Polynomial.C (efun F x) : Polynomial ℂ) := e3
    _ = (Multiset.map (fun x => (Polynomial.X - Polynomial.C (efun F x) : Polynomial ℂ))
          s.val).prod := e4
    _ = (Multiset.map (fun x => (Polynomial.X - Polynomial.C (efun F x) : Polynomial ℂ))
          R).prod := by rw [hval]
    _ = ((R.map (efun F)).map (fun t => (Polynomial.X - Polynomial.C t : Polynomial ℂ))).prod :=
        e6

/-- The coefficients of `chi` are, up to sign, the elementary symmetric functions of the `F(r)`. -/
theorem chi_coeff_esymm {d : ℕ} (b : Module.Basis (Fin d) ℚ K) (θ : K)
    (hb : ∀ i, b i = θ ^ (i : ℕ)) (F : PowerSeries ℚ) (hF : IsEFunction F)
    (hU : ∀ i j, IsEFunction (UG b θ F i j)) (R : Multiset ℂ) (hRn : R.Nodup)
    (hRc : Multiset.card R = d) (hlift : ∀ r ∈ R, ∃ φ : K →+* ℂ, φ θ = r)
    (k : ℕ) (hk : k ≤ d) :
    (((chi b θ F hU).coeff k : ℝ) : ℂ)
      = (-1 : ℂ) ^ (d - k) * (R.map (efun F)).esymm (d - k) := by
  have hc : Multiset.card (R.map (efun F)) = d := by rw [Multiset.card_map, hRc]
  have h1 := congrArg (fun p : Polynomial ℂ => p.coeff k)
    (chi_map_roots b θ hb F hF hU R hRn hRc hlift)
  have h2 := Multiset.prod_X_sub_C_coeff (R.map (efun F)) (k := k) (by rw [hc]; exact hk)
  rw [hc] at h2
  have h3 : ((chi b θ F hU).map Complex.ofRealHom).coeff k
      = (((chi b θ F hU).coeff k : ℝ) : ℂ) := Polynomial.coeff_map _ _
  exact h3.symm.trans (h1.trans h2)

theorem esymm_eq_coeff {d : ℕ} (b : Module.Basis (Fin d) ℚ K) (θ : K)
    (hb : ∀ i, b i = θ ^ (i : ℕ)) (F : PowerSeries ℚ) (hF : IsEFunction F)
    (hU : ∀ i j, IsEFunction (UG b θ F i j)) (R : Multiset ℂ) (hRn : R.Nodup)
    (hRc : Multiset.card R = d) (hlift : ∀ r ∈ R, ∃ φ : K →+* ℂ, φ θ = r)
    (j : ℕ) (hj : j ≤ d) :
    (R.map (efun F)).esymm j
      = (-1 : ℂ) ^ j * (((chi b θ F hU).coeff (d - j) : ℝ) : ℂ) := by
  have h := chi_coeff_esymm b θ hb F hF hU R hRn hRc hlift (d - j) (Nat.sub_le d j)
  rw [Nat.sub_sub_self hj] at h
  rw [h, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

set_option maxHeartbeats 1000000 in
/-- **The measure with the exponent `d · dim_ℚ Span{e_k(F(r))}`.** -/
theorem irr_measure_sym {d : ℕ} (b : Module.Basis (Fin d) ℚ K) (θ : K)
    (hb : ∀ i, b i = θ ^ (i : ℕ)) (hM : ∀ n, Measure n) (hd : 1 ≤ d) (hθ : θ ≠ 0)
    (ψ : K →+* ℝ) (F : PowerSeries ℚ) (hF : IsEFunction F)
    (hirr : Irrational (valAt F (ψ θ))) (R : Multiset ℂ) (hRn : R.Nodup)
    (hRc : Multiset.card R = d) (hlift : ∀ r ∈ R, ∃ φ : K →+* ℂ, φ θ = r)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℤ) (q : ℕ), 0 < q →
      C / (q : ℝ) ^ (((d * Module.finrank ℚ (Submodule.span ℚ (Set.range
          fun k : Fin (d + 1) => (R.map (efun F)).esymm (k : ℕ))) : ℕ) : ℝ) + ε)
        ≤ |valAt F (ψ θ) - (p : ℝ) / (q : ℝ)| := by
  have hne : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨n, s, hn, hI, hR, hmeas⟩ :=
    irr_measure_abs b θ hM hθ ψ F hF hirr d (Fintype.card_fin d)
  have hU : ∀ i j, IsEFunction (UG b θ F i j) := isEFunction_UG b θ hθ hF
  have hI' : IndepR (fun i => val1 (gk b θ F hU (s i))) := hI
  have hR' : ∀ k : Fin d, RepR (fun i => val1 (gk b θ F hU (s i)))
      (val1 (gk b θ F hU k)) := hR
  have hfin : Module.finrank ℚ (Submodule.span ℚ (Set.range
      fun k : Fin (d + 1) => (R.map (efun F)).esymm (k : ℕ))) = n + 1 := by
    refine finrank_span_of_rep (fun i => val1 (gk b θ F hU (s i))) hI' _ ?_ ?_
    · intro k
      have hk : (k : ℕ) ≤ d := Fin.is_le k
      have hrep : RepR (fun i => val1 (gk b θ F hU (s i)))
          ((chi b θ F hU).coeff (d - (k : ℕ))) := by
        by_cases h0 : (k : ℕ) = 0
        · have h1 : (chi b θ F hU).coeff d = 1 := by
            have h2 := (chi_monic b θ F hU).coeff_natDegree
            rw [chi_natDegree, Fintype.card_fin] at h2
            exact h2
          rw [h0, Nat.sub_zero, h1]
          exact repR_one _
        · have hlt : d - (k : ℕ) < d := by omega
          have h1 := hR' ⟨d - (k : ℕ), hlt⟩
          rw [chi_coeff]
          exact h1
      show ∃ (e : ℤ) (r : Fin (n + 1) → ℤ), e ≠ 0 ∧
        (e : ℂ) * (R.map (efun F)).esymm (k : ℕ)
          = ∑ l, (r l : ℂ) * consC (fun i => val1 (gk b θ F hU (s i))) l
      rw [esymm_eq_coeff b θ hb F hF hU R hRn hRc hlift (k : ℕ) hk]
      exact rep_to_complex _ _ hrep (k : ℕ)
    · intro l
      induction l using Fin.cases with
      | zero =>
        have hz : ((0 : Fin (d + 1)) : ℕ) = 0 := by simp
        have h0 : (R.map (efun F)).esymm ((0 : Fin (d + 1)) : ℕ) = 1 := by
          rw [hz]
          exact Multiset.esymm_zero _
        have hm : (R.map (efun F)).esymm ((0 : Fin (d + 1)) : ℕ)
            ∈ Submodule.span ℚ (Set.range
              fun k : Fin (d + 1) => (R.map (efun F)).esymm (k : ℕ)) :=
          Submodule.subset_span (Set.mem_range_self (0 : Fin (d + 1)))
        rw [h0] at hm
        exact hm
      | succ i =>
        have hm : (s i : ℕ) ≤ d := (s i).2.le
        have hc := chi_coeff_esymm b θ hb F hF hU R hRn hRc hlift (s i : ℕ) hm
        rw [chi_coeff] at hc
        have hmem : (R.map (efun F)).esymm (d - (s i : ℕ))
            ∈ Submodule.span ℚ (Set.range
              fun k : Fin (d + 1) => (R.map (efun F)).esymm (k : ℕ)) :=
          Submodule.subset_span ⟨⟨d - (s i : ℕ), by omega⟩, rfl⟩
        show ((val1 (gk b θ F hU (s i)) : ℝ) : ℂ) ∈ Submodule.span ℚ (Set.range
              fun k : Fin (d + 1) => (R.map (efun F)).esymm (k : ℕ))
        rw [hc]
        rcases neg_one_pow_eq_or ℂ (d - (s i : ℕ)) with h | h
        · rw [h, one_mul]
          exact hmem
        · rw [h, neg_one_mul]
          exact Submodule.neg_mem _ hmem
  rw [hfin]
  exact hmeas ε hε

end General

/-! ### The case `K = ℚ(α)` -/

/-- The values of `F` at the conjugates of `α` (the complex roots of its minimal polynomial). -/
def conjVals (F : PowerSeries ℚ) (α : ℝ) : Multiset ℂ :=
  ((minpoly ℚ α).aroots ℂ).map (efun F)

/-- `n₁(F, α)`: the dimension over `ℚ` of the span of the elementary symmetric functions
`e_0, …, e_d` of the numbers `F(α_1), …, F(α_d)`. -/
def n1 (F : PowerSeries ℚ) (α : ℝ) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ (Set.range
    fun k : Fin ((minpoly ℚ α).natDegree + 1) => (conjVals F α).esymm (k : ℕ)))

theorem n1_le (F : PowerSeries ℚ) (α : ℝ) : n1 F α ≤ (minpoly ℚ α).natDegree + 1 := by
  have h := finrank_range_le_card (R := ℚ)
    (fun k : Fin ((minpoly ℚ α).natDegree + 1) => (conjVals F α).esymm (k : ℕ))
  rw [Fintype.card_fin] at h
  exact h

/-- `F(α)` is one of the numbers `F(α_j)`. -/
theorem valAt_mem_conjVals (F : PowerSeries ℚ) (α : ℝ) (hα : IsIntegral ℚ α) :
    ((valAt F α : ℝ) : ℂ) ∈ conjVals F α := by
  unfold conjVals
  have hmem : (α : ℂ) ∈ (minpoly ℚ α).aroots ℂ := by
    rw [Polynomial.mem_aroots]
    refine ⟨minpoly.ne_zero hα, ?_⟩
    show Polynomial.aeval (algebraMap ℝ ℂ α) (minpoly ℚ α) = 0
    rw [Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]
  exact Multiset.mem_map.mpr ⟨(α : ℂ), hmem, efun_ofReal F α⟩

set_option maxHeartbeats 1000000 in
/-- **Problem 1 (Corollary 1 of the note).**  Let `F ∈ ℚ[[z]]` be an E-function and `α ≠ 0` a real
algebraic number of degree `d` such that `F(α)` is irrational.  Then for every `ε > 0` there is
`C > 0` with `|F(α) - p/q| ≥ C / q^(d n₁ + ε)` for all integers `p` and `q ≥ 1`, where `n₁ ≤ d + 1`
is the dimension over `ℚ` of the span of the elementary symmetric functions of `F(α_1), …, F(α_d)`,
the `α_j` being the conjugates of `α`:  `μ(F(α)) ≤ d · n₁(F, α)`. -/
theorem problem1_sym (hM : ∀ n, Measure n) (F : PowerSeries ℚ) (hF : IsEFunction F) (α : ℝ)
    (hα : IsIntegral ℚ α) (hα0 : α ≠ 0) (hirr : Irrational (valAt F α)) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℤ) (q : ℕ), 0 < q →
      C / (q : ℝ) ^ ((((minpoly ℚ α).natDegree * n1 F α : ℕ) : ℝ) + ε)
        ≤ |valAt F α - (p : ℝ) / (q : ℝ)| := by
  have hdim : (IntermediateField.adjoin.powerBasis hα).dim = (minpoly ℚ α).natDegree :=
    IntermediateField.adjoin.powerBasis_dim hα
  have hpos : 1 ≤ (IntermediateField.adjoin.powerBasis hα).dim := by
    rw [hdim]
    exact Nat.succ_le_of_lt (minpoly.natDegree_pos hα)
  have hb : ∀ i, (IntermediateField.adjoin.powerBasis hα).basis i
      = IntermediateField.AdjoinSimple.gen ℚ α ^ (i : ℕ) := by
    intro i
    rw [PowerBasis.basis_eq_pow, IntermediateField.adjoin.powerBasis_gen]
  have hcoe : ((IntermediateField.AdjoinSimple.gen ℚ α : IntermediateField.adjoin ℚ ({α} : Set ℝ))
      : ℝ) = α := IntermediateField.AdjoinSimple.coe_gen ℚ α
  have hθ : IntermediateField.AdjoinSimple.gen ℚ α ≠ 0 := by
    intro h
    apply hα0
    rw [h] at hcoe
    simpa using hcoe.symm
  have hψ : (algebraMap (IntermediateField.adjoin ℚ ({α} : Set ℝ)) ℝ)
      (IntermediateField.AdjoinSimple.gen ℚ α) = α :=
    (IntermediateField.algebraMap_apply _ _).trans hcoe
  have hirr' : Irrational (valAt F ((algebraMap (IntermediateField.adjoin ℚ ({α} : Set ℝ)) ℝ)
      (IntermediateField.AdjoinSimple.gen ℚ α))) := by
    rw [hψ]
    exact hirr
  have hRn : ((minpoly ℚ α).aroots ℂ).Nodup := nodup_aroots_C _ (minpoly.irreducible hα)
  have hRc : Multiset.card ((minpoly ℚ α).aroots ℂ)
      = (IntermediateField.adjoin.powerBasis hα).dim := (card_aroots_C _).trans hdim.symm
  have hlift : ∀ r ∈ (minpoly ℚ α).aroots ℂ,
      ∃ φ : (IntermediateField.adjoin ℚ ({α} : Set ℝ)) →+* ℂ,
        φ (IntermediateField.AdjoinSimple.gen ℚ α) = r := by
    intro r hr
    have h0 : Polynomial.aeval r (minpoly ℚ α) = 0 := (Polynomial.mem_aroots.mp hr).2
    have hy : Polynomial.aeval r (minpoly ℚ (IntermediateField.adjoin.powerBasis hα).gen) = 0 := by
      rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen]
      exact h0
    have h1 := (IntermediateField.adjoin.powerBasis hα).lift_gen r hy
    rw [IntermediateField.adjoin.powerBasis_gen] at h1
    exact ⟨((IntermediateField.adjoin.powerBasis hα).lift r hy).toRingHom, h1⟩
  have h := irr_measure_sym (IntermediateField.adjoin.powerBasis hα).basis
    (IntermediateField.AdjoinSimple.gen ℚ α) hb hM hpos hθ
    (algebraMap (IntermediateField.adjoin ℚ ({α} : Set ℝ)) ℝ) F hF hirr'
    ((minpoly ℚ α).aroots ℂ) hRn hRc hlift ε hε
  rw [hψ, hdim] at h
  exact h

/-- **Problem 1 (Corollary 1 of the note), from the two quoted inputs of Theorem 1.** -/
theorem problem1_sym_main (hSys : SystemInput) (hMul : MultiplicityInput) (F : PowerSeries ℚ)
    (hF : IsEFunction F) (α : ℝ) (hα : IsIntegral ℚ α) (hα0 : α ≠ 0)
    (hirr : Irrational (valAt F α)) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℤ) (q : ℕ), 0 < q →
      C / (q : ℝ) ^ ((((minpoly ℚ α).natDegree * n1 F α : ℕ) : ℝ) + ε)
        ≤ |valAt F α - (p : ℝ) / (q : ℝ)| :=
  problem1_sym (main_goal hSys hMul) F hF α hα hα0 hirr ε hε

end EFun

end
