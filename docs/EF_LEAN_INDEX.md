# Index of the declarations of the E-function development

Generated from the sources: for each file `ClaudeLean/EF*.lean` (alphabetical order), its header comment
and the names of its declarations (namespace `EFun`).

## `EFAnal.lean` (517 lines, 19 declarations)

```
The numerical side of the end of the proof (no frames, no forms).
Every arithmetic step is a separate small lemma over real variables (num_*), so that no heavy
arithmetic tactic runs in a large context.  All of them are proved by `linarith` from explicitly
multiplied hypotheses.
For the constants of the package of linear forms and δ ∈ (0, 1/2] with (1 + n - δ)·e ≤ r:
there are Q and M1 such that for every M ≥ M1 there is K satisfying the three conditions of the
package, and for every T with T + e·K ≤ M·r + e·c2 + c1 the two bounds of the package are
    ≤ (M^M)^(1+δ)        and        ≤ (M^M)^(-(n - 2δ)) .
```

`rpow_assemble2`, `rpow_assemble`, `bound_first`, `cast_pow_mul`, `div_rho`, `real_le_of_mul`, `real_lt_of_mul`, `num_er`, `delta_ineq`, `num_Q`, `num_exps`, `num_cond2`, `num_cond3`, `num_T`, `num_nu`, `num_K`, `num_size`, `num_small`, `numerics`

## `EFAux.lean` (93 lines, 1 declarations)

```
The auxiliary construction, in a frame with coordinates as in formula (5.1).
There are series E_{i,j} (i ≤ r, j ≤ e), constants c2, C1 and a radius ρ such that for every integer
family π (p_i = ∑_ν π_{i,ν} z^ν/ν!) for which the series ψ_j = ∑_i p_i E_{i,j} vanish to order K at 0:
  (b) Y(P) has order ≥ K - c2 at 0 for all Y in F,           P = ∑ p_i C_i;
  (c) |Y(P)(z)| ≤ C_Y · M·B · C1^K / K!  for |z - 1| ≤ ρ      (B a bound for the |π|).
(Siegel's lemma `siegel_eg` then provides π.)
```

`exists_aux`

## `EFBasis.lean` (78 lines, 1 declarations)

```
A basis of N modulo T over ℚ[z], for submodules T ≤ N with N finitely generated and T saturated
in N (the quotient N/T is finite and torsion-free over a principal ideal domain, hence free).
```

`exists_basis_mod`

## `EFBig.lean` (91 lines, 6 declarations)

```
(1) The operator z^i0 𝒟 preserves the degree in t (for degrees ≥ 1).
(2) Tuples P = (P_0 ; P_1, …, P_n) of polynomials in t over ℚ[z], the operator Δ₀ on them
    (componentwise), the pairings P ↦ P_κ(z ; ρ φ(z)), and finite combinations of pairings.
```

`cder_isHomogeneous`, `bigD_isHomogeneous`, `Tup`, `bigDvec`, `isPairing_comp`, `IsPairing.finsum`

## `EFBound.lean` (137 lines, 8 declarations)

```
Bounds near z = 1.
  Frame.bound_of_reduction : from the identity of the rank step, on a closed ball |z - 1| ≤ ρ,
      |Y(∑ p_i C_i)(z)| ≤ C_Y · ∑_j |∑_i p_i(z) E_{i,j}(z)|       (Y in F; C_Y independent of p);
  Frame.pair_bound : |R(∑ p_i C_i)(z)| ≤ C_R · ∑_i |p_i(z)| for any pairing R;
  Frame.iteratedDeriv_le : Cauchy's inequalities at z = 1 for a pairing.
```

`expSum_nonneg`, `norm_sum_mul_le`, `continuousOn_sum_fin`, `differentiableOn_pair`, `continuousOn_pair`, `bound_of_reduction`, `pair_bound`, `iteratedDeriv_le`

## `EFBridge.lean` (132 lines, 3 declarations)

```
From the input (A1) (the differential system) to the data of the construction:
  * linear independence of 1, g_1(1), …, g_n(1) over ℚ with rational (not only integer) coefficients;
  * the structure `SData` (the data `CData` together with the E-functions f_l and their properties);
  * `exists_sdata`: for n ≥ 1 the input (A1) gives such data with 1, θ_1, …, θ_n independent over ℚ,
    θ_i = g_i(1), and c ≠ 0.
```

`valuesIndependent_rat`, `SData`, `exists_sdata`

## `EFChain.lean` (175 lines, 12 declarations)

```
The chain rule for a polynomial in several variables along a curve, and the flow of a
polynomial vector field: if γ'_x(w) = c⁻¹ f_x(γ(w)) for all x then
  (d/dw) G(γ(w)) = c⁻¹ (∑_x f_x ∂G/∂x)(γ(w)).
This is formula (3.4) of the note, in general form.
```

`ChainAt`, `chainAt_C`, `chainAt_add`, `chainAt_mul_X`, `hasDerivAt_eval_curve`, `flowD`, `eval_flowD`, `hasDerivAt_eval_flow`, `flowD_add`, `flowD_mul`, `flowD_X`, `flowD_C`

## `EFConc.lean` (128 lines, 9 declarations)

```
The concrete frame: tuples of polynomials in t over ℚ[z], the operator Δ₀, the pairings
P ↦ P_κ(z; ρφ(z)), the monomial generators, the orbit module T (cut out by the pairings at the
rational point c), and the space F of the pairings Y_λ which vanish on T.
```

`CData`, `cC`, `Yρ`, `Tset`, `frame`, `frame_W`, `mem_frame_T`, `frame_enough`, `frame_d1`

## `EFConc2.lean` (239 lines, 15 declarations)

```
The concrete frame satisfies the hypotheses of the frame theorem:
  (Nil)  the values of the pairings are polynomials in z and the entries of φ;
  Ok     hF: by the definition of F;  hFT: Lemma 4.2(b) of the note, from `kills_of_rational`
         (the values at 1 of the pairings at the rational point c are rational; 1, θ_1, …, θ_n
         are linearly independent over ℚ; Y_c ∈ F);  hne: a power of a variable is not in T.
```

`NilP`, `nilP_C`, `nilP_add`, `nilP_mul_X`, `nilP_all`, `polyPair_rat`, `θ`, `θ_zero`, `θ_succ`, `Indep`, `frame_nil`, `Yρ_mem`, `Yc_mem_F`, `frame_ok`, `frame_system`

## `EFCoord.lean` (260 lines, 8 declarations)

```
Formula (5.1).  For the data with the E-functions f:
  for Y in the span of the Y_ρ and z in the disc,
      Y(0,…,G,…,0)(z)  [G in the component i ≥ 1]  =  ∑_l f_l(z) · Y(t^(i)_l G, 0, …, 0)(z);
  with C0_b a basis of N0 modulo T:  for P in W there are series e_b in the class EG with
      Y(P)(z) = ∑_b e_b(z) · Y(C0_b)(z)      for all Y in F, z in the disc.
```

`cc_add`, `AbsConv.add`, `efun_add`, `sum_rearrange`, `phi_f`, `starSubZ`, `Ysp_le_starZ`, `exists_coords`

## `EFDed.lean` (583 lines, 23 declarations)

```
From the measure of linear independence (Theorem 1) to irrationality measures.
No matrices and no number fields here.
 Part 1 (linear algebra over ℤ, by hand).  For real numbers γ_1..γ_m there are indices s_1..s_n
    with 1, γ_{s_1}, .., γ_{s_n} linearly independent over ℚ (IndepR) and every γ_k a rational
    combination of them (RepR)                                                  : exists_rep
 Part 2.  The measure without the hypothesis of independence: if the γ_k are values at 1 of
    E-functions then  |a_0 + ∑ a_k γ_k| ≥ κ H^(-n-ε)  for all integer vectors a for which the
    form does not vanish                                                        : measure_dep
 Part 3.  A real irrational root λ of a monic polynomial of degree d whose coefficients are
    values at 1 of E-functions satisfies |λ - p/q| ≥ C q^(-d(n+1)-ε), n ≤ d     : root_measure
```

`fcons`, `fcons_zero`, `fcons_succ`, `IndepR`, `RepR`, `indepR_zero`, `repR_one`, `repR_head`, `repR_tail`, `rep_of_not_indep`, `exists_rep`, `common_rep`, `height_le`, `abs_le_height`, `rpow_anti`, `form_lower`, `measure_dep`, `scale_pow`, `form_eq_eval`, `poly_bounded`, `exists_gap`, `final_arith`, `root_measure`

## `EFDefs.lean` (124 lines, 14 declarations)

```
E-functions with rational coefficients (strict sense), their values at 1,
and the target statement of the E-function project (Theorem 1 of the note on Problem 1).
Nothing deep is proved here: definitions, the convergence of the series at 1, one example.
```

`ecoeff`, `pderiv`, `coeff_pderiv`, `Holonomic`, `IsEFunction`, `val1`, `summable_coeff`, `ValuesIndependent`, `height`, `Measure`, `expSeries`, `ecoeff_expSeries`, `pderiv_expSeries`, `isEFunction_expSeries`

## `EFDeg.lean` (128 lines, 14 declarations)

```
Single-degree spaces.  For a degree j: the exponents of degree j (a finite type, at most (j+1)^(nk)
of them), the monomial generators sQ, the orbit set (homogeneous G of degree j with G(z; cφ(z)) ≡ 0),
the space AsS of the vectors of values at z = 1 on the monomials of the pairings G ↦ ∑ c_b G(z; ρ_b φ(z))
which vanish on the orbit set, and H(j) = dim AsS.   1 ≤ H(j) ≤ (j+1)^(nk); hence, for every ε > 0,
(1 − ε) H(D) ≤ H(D − 1) for some D ≥ 2.
```

`MonIdx`, `monCode`, `monCode_injective`, `monIdx_finite`, `monIdx_fintype`, `card_monIdx_le`, `sBasic`, `sQ`, `orbSet`, `AsS`, `Hdeg`, `Hdeg_le`, `one_le_Hdeg`, `exists_good_degree`

## `EFDer.lean` (37 lines, 1 declarations)

```
Derivatives at z = 1 of R(P), P = ∑ p_i C_i, for a pairing R vanishing on T:
  (d/dz)^k [R(P)] (1) = ∑_i (iter_k p)_i (1) · R(C_i)(1),
with iter the recursion of the multiplicity estimate for the system on N*/T.
```

`deriv_form`

## `EFDim.lean` (101 lines, 6 declarations)

```
The integer n of `measure_dep` / `root_measure` as a dimension.
  IndepR v : 1, v_1, …, v_n are linearly independent over ℚ (integer coefficients);
  linIndep_of_indepR  : then the complex numbers 1, v_1, …, v_n are ℚ-linearly independent
                        (in the sense of Mathlib);
  finrank_span_of_rep : if every w_k is, up to a nonzero integer factor, an integer combination of
                        1, v_1, …, v_n, and 1, v_1, …, v_n lie in the ℚ-span of the w_k, then this
                        span has dimension n + 1.
```

`consC`, `consC_zero`, `consC_succ`, `rat_smul_eq`, `linIndep_of_indepR`, `finrank_span_of_rep`

## `EFDimA.lean` (207 lines, 14 declarations)

```
A lower bound for dim A(T) in the concrete frame:   H(D) + n H(D − 1) ≤ dim A(T).
  res κ : ℂ^s → ℂ^{s_j}  restricts a vector of values on the monomial generators of W to the
  generators with the monomial in the component κ.  A pairing Rs on single polynomials which
  vanishes on the orbit set lifts to the pairing P ↦ Rs(P_κ) on tuples, which vanishes on T and
  whose values are supported on the component κ.  The bound follows by a chain of subspaces
  (kill the component 0, then the components 1, …, n one by one) and rank–nullity.
```

`tdeg_zero`, `tdeg_succ`, `inIdx`, `monQ_inIdx`, `res`, `compL`, `AT`, `comp_mem`, `lift_mem`, `chainSub`, `mem_chainSub`, `chain_step`, `chain_sum`, `finrank_AT_ge`

## `EFDimF.lean` (314 lines, 14 declarations)

```
An upper bound for dim F̄ in the concrete frame:   dim F̄ ≤ H(D).
  * restricting a pairing on tuples to the tuples (0, …, G, …, 0) gives a pairing on single
    polynomials; so the restriction res κ maps A(T) into AsS;
  * for Y in the span of the Y_ρ:  Y(tsingle i.succ G)(1) = ∑_l ξ_l Y(tsingle 0 (t^(i)_l G))(1);
    so the restriction to the component 0 is injective on F̄.
```

`polyPair_zero`, `polyPair_X_mul_one`, `exists_of_mem_map_evalGen`, `tsL`, `FB`, `frame_hF`, `ts_mem`, `tsingle_mem_T`, `res_mem`, `Yρ_tsingle_zero`, `Yρ_tsingle_succ`, `starSub`, `Ysp_le_star`, `finrank_Fbar_le`

## `EFDisc.lean` (124 lines, 11 declarations)

```
Basic facts about the disc |z - 1| < 1, and the algebra of the Nilsson class:
sums, products (orders add), and functions z^K h(z) with h analytic at 0.
```

`one_mem_Disc`, `isOpen_Disc`, `isPreconnected_Disc`, `re_pos_of_mem_Disc`, `ne_zero_of_mem_Disc`, `mem_slitPlane_of_mem_Disc`, `eq_of_hasDerivAt_zero`, `NilssonGE.add`, `NilssonGE.mul`, `nilssonGE_pow_mul`, `nilssonGE_of_analyticAt`

## `EFEG.lean` (299 lines, 23 declarations)

```
The class EG of power series g = ∑ a_N z^N / N! with rational coefficients such that
  |a_N| ≤ C^(N+1)   and   a_0, …, a_N have a common denominator ≤ C^(N+1).
(An E-function in the strict sense is in EG; no differential equation is required here.)
EG is closed under sums, rational multiples and multiplication by polynomials.
```

`EGrow`, `EDen`, `EG`, `IsEFunction.eg`, `succ_le_two_pow`, `le_pow_succ_rat`, `ecoeff_add`, `ecoeff_zero_series`, `ecoeff_smul`, `ecoeff_X_mul_zero`, `ecoeff_X_mul_succ`, `ecoeff_one`, `EG.zero`, `EG.one`, `EG.add`, `EG.smul`, `EG.X_mul`, `EG.sum`, `EGmulP`, `coe_C_mul`, `egMulP_all`, `EG.poly_mul`, `EG.poly`

## `EFERing.lean` (212 lines, 19 declarations)

```
E-functions (strict sense, rational coefficients) form a ring, and the value at 1 is a ring
homomorphism on it.
  ecoeff_mul : a_N(g1 g2) = ∑_{i+j=N} binom(N, j) a_i(g1) a_j(g2);
  EG.mul     : the class EG (growth and denominators) is closed under products;
  efSubring  : the subring of the E-functions in ℚ[[z]]  (holonomy: file EFHol);
  ev1        : g ↦ g(1), a ring homomorphism  efSubring → ℝ.
```

`mem_antidiag`, `ecoeff_mul`, `nat_bound`, `EG.mul`, `isEFunction_of`, `IsEFunction.mul`, `IsEFunction.add`, `isEFunction_poly`, `IsEFunction.neg`, `isEFunction_one`, `isEFunction_zero`, `efSubring`, `mem_efSubring`, `val1_mul`, `val1_add`, `val1_one`, `val1_zero`, `ev1`, `ev1_apply`

## `EFEnd0.lean` (48 lines, 1 declarations)

```
The final choice of the parameter, for integer forms: the statement `ExpAlpha.measure_endgame`
(verified for the ring of integers of a number field) read for the field ℚ.
```

`endgame_int`

## `EFEntire.lean` (184 lines, 21 declarations)

```
An E-function as an entire function: efun g z = ∑ [z^N]g · z^N.
Convergence for every z, the derivative (= the function of the derived series), the value at 1.
```

`cc`, `efun`, `dterm`, `ubound`, `norm_ratCast_complex`, `abs_coeff_le`, `norm_cc_le`, `norm_term_le`, `summable_efun_terms`, `summable_ubound`, `norm_dterm_le`, `summable_dterm`, `hasDerivAt_efun_aux`, `cc_pderiv`, `dterm_succ`, `dterm_zero`, `tsum_dterm`, `hasDerivAt_efun`, `differentiable_efun`, `analyticAt_efun`, `efun_one`

## `EFFin.lean` (82 lines, 9 declarations)

```
Finiteness: a submodule of polynomials (or tuples) of bounded degree in t is finitely generated
over ℚ[z].  The module W of tuples (P_0 of degree D ; P_1, …, P_n of degree D − 1) and its
stability under Δ₀.
```

`fg_of_le_range`, `homog_le_restrict`, `fg_of_le_homogeneous`, `tdeg`, `one_le_tdeg`, `Wmod`, `mem_Wmod`, `bigDvec_mem_Wmod`, `fg_of_le_Wmod`

## `EFFlow.lean` (114 lines, 9 declarations)

```
The variables z, t^(i)_l, the vector field of the operator z^i0 · 𝒟 of the note, the curve
w ↦ (w ; ρ φ(w)), and formula (3.4):  (d/dw) G(w ; ρ φ(w)) = w^(-i0) (𝒟₀ G)(w ; ρ φ(w)).
```

`Var`, `zpoly`, `eval_zpoly`, `sysField`, `sysD`, `curve`, `sysMatrix_entry`, `hasDerivAt_curve`, `hasDerivAt_eval_curve_sys`

## `EFForms.lean` (302 lines, 6 declarations)

```
The linear forms, in a frame.
For the auxiliary polynomial P = ∑ p_i C_i (p_i from Siegel's lemma) the numbers
    b_k(κ) = D · (d/dz)^k [β_κ(P)] (1) ,   k < T ,  κ ≤ n ,     D = (M-1)! · dB^T · dβ ,
are integers; they lie in, and span, the space generated by the vectors (β_κ(C_i)(1))_κ (zero
estimate); |b_k(κ)| and |∑_κ θ_κ b_k(κ)| = D·|(d/dz)^k [Y_c(P)] (1)| are bounded by Cauchy's inequalities.
```

`vQ`, `deriv_form_vQ`, `vQ_int`, `vQ_inj`, `norm_le_two_of_ball`, `forms_package`

## `EFForms0.lean` (109 lines, 4 declarations)

```
Preparations for the linear forms.
  intPoly_polS : (M-1)! · p_i ∈ ℤ[X] for p_i = ∑_{ν<M} π_{i,ν} X^ν/ν!;
  norm_eval_polS_le : |p_i(z)| ≤ B · ∑ R^n/n!  for |z| ≤ R, |π| ≤ B;
  inj_of_rank : a T × r matrix of rank ≥ r has trivial kernel.
```

`intPoly_polS`, `eval₂_polS`, `norm_eval_polS_le`, `inj_of_rank`

## `EFFormsA.lean` (161 lines, 11 declarations)

```
Helpers for the linear forms (no frames here).
  polS_coeff, polS_natDegree_le, polS_ne_zero : the polynomials p_i = ∑ π_{i,ν} X^ν/ν!;
  exists_int_forms : integer forms b_k(κ) = D1·dβ·∑_i v_{k,i} M_{κ,i};
  forms_mem_span : they lie in, and span, the space generated by the columns of M;
  inj_rat_of_rank : rank ≥ r over ℂ ⇒ trivial rational kernel;
  cast_form, forms_theta, cauchy_mono : small computations.
```

`polS_coeff`, `polS_coeff_fin`, `polS_natDegree_le`, `polS_ne_zero`, `exists_int_forms`, `forms_key`, `forms_mem_span`, `inj_rat_of_rank`, `cast_form`, `forms_theta`, `cauchy_mono`

## `EFFrame.lean` (165 lines, 18 declarations)

```
The finite-dimensional frame for the slopes.
  Rsp basic N : the pairings (in the span of the basic ones) which vanish at z = 1 on N;
  Asp basic Q N : its image in ℂ^s under evaluation at z = 1 on generators Q_1..Q_s;
  annSub : the elements of W on which a given set of pairings vanishes on the disc
           (a submodule, stable under δ, saturated).
```

`vanishAt1_anti`, `Rsp`, `mem_Rsp`, `Rsp_anti`, `Asp`, `Asp_anti`, `evalGen_mem_Asp`, `mem_Rsp_of_evalGen_mem`, `Rsp_eq_of_Asp_eq`, `Asp_eq_of_finrank_le`, `finrank_Asp_le`, `annSub`, `mem_annSub`, `annSub_le`, `annSub_stable`, `annSub_saturated`, `annSub_anti`, `mem_Rsp_annSub`

## `EFFrame2.lean` (183 lines, 26 declarations)

```
The abstract frame: a module M with an operator, basic pairings, generators Q of a stable module
W, the module T cut out by a set of pairings, and a space F of pairings.
Admissible modules, the numbers r(N) and e(N), and the choice of N* (maximal slope, minimal r).
```

`Frame`, `W`, `T`, `T_le_W`, `W_fg`, `fg_of_le_W`, `T_stable`, `isPairing`, `vanish_of_mem_Rsp`, `Nof`, `Nof_le_W`, `Nof_stable`, `T_le_Nof`, `IsAdm`, `IsAdm.le_W`, `IsAdm.T_le`, `IsAdm.stable`, `rN`, `Fbar`, `eN`, `finrank_le_s`, `rN_le`, `eN_le`, `Ok`, `one_le_eN`, `exists_Nstar`

## `EFFrame3.lean` (180 lines, 14 declarations)

```
The system on N/T for an admissible module N of the frame:
  a basis C_1..C_r of N modulo T, the matrix B of δ in it, the solutions (R(C_i))_i given by the
  pairings R vanishing on T; and, under the hypotheses (D1) "every initial value comes from a
  pairing" and (Nil) "pairings give Nilsson functions":  0 is at worst a regular singularity,
  every solution comes from a pairing, and a criterion for ϱ = 0.
```

`finrank_eq_map_add`, `sum_smul_apply2`, `Quo`, `exists_quo`, `Nil`, `sol`, `solvesOn`, `remainder_sol`, `kills_of_zero_remainder`, `D1`, `exists_fundamental`, `regularAtZero`, `exists_pairing`, `rho_eq_zero`

## `EFFrame4.lean` (249 lines, 22 declarations)

```
The system on Ns/T, continued: dimensions.
  * the values at 1 on the C_i are linear functions L of the values at 1 on the generators Q_a;
  * under (D1):  dim A(T) = r + dim A(Ns),  hence  r(Ns) = r;
  * for P = ∑ p_i C_i: the set QP of the pairings (vanishing on T) which kill P on the disc, and
    the module N'(P) = NP cut out by them; NP is admissible (p ≠ 0), NP ≤ Ns, ℛ(NP) = QP;
  * the space of the solutions with zero remainder is L(A(NP)), and   ϱ + r(NP) = r.
```

`exists_LC`, `mem_Rsp_Ns`, `LC_ker`, `LC_zero`, `finrank_AT`, `rN_eq`, `QP`, `mem_QP`, `QP_sub`, `NP`, `mem_NP`, `NP_le_W`, `NP_stable`, `T_le_NP`, `P_mem_Ns`, `P_mem_NP`, `NP_adm`, `NP_le`, `Rsp_NP_iff`, `zeroRem_eq`, `finrank_ANP`, `rho_add_rN`

## `EFFrame5.lean` (346 lines, 14 declarations)

```
The frame, continued: the hypotheses (D1), (Nil) and Lemma 4.2(b) reduced to simple conditions.
  * `Frame.Enough`: every vector of values at 1 on the generators comes from a pairing; it follows
    from a separation property of the basic pairings (`enough_of_sep`).
  * `Quo.d1_of_enough`: (D1) for every admissible module, from `Enough`.  (The values at 1 of the
    coordinates of the C_i are independent modulo the fibre of T: saturation and division by z − 1.)
  * `Frame.nil_of_basic`: (Nil) from the basic pairings.
  * `kills_of_rational`: the abstract form of Lemma 4.2(b) of the note.
  * `Frame.exists_system`: the module N*, the system on N*/T and the zero estimate, together.
```

`eval₂_one_eq`, `IsPairing.val_one`, `fibSub`, `mem_fibSub`, `nilSub`, `kills_of_rational`, `IsAdm.saturated`, `nil_of_basic`, `Enough`, `enough_of_sep`, `fib_indep`, `d1_of_enough`, `ZeroEst`, `exists_system`

## `EFGrowth.lean` (80 lines, 1 declarations)

```
A function ℕ → ℕ with values ≥ 1 and polynomially bounded cannot grow by a fixed factor > 1 at
every step: for every ε > 0 there is D ≥ 2 with (1 − ε) f(D) ≤ f(D − 1).   (No monotonicity is used.)
```

`exists_slow_growth`

## `EFHol.lean` (475 lines, 34 declarations)

```
Holonomic power series (series satisfying a nonzero linear differential equation with polynomial
coefficients) form a ring.  No fields are used: the tool is
  holonomic_of_span : if g lies in the ℚ[z]-span of finitely many series v_a, and D · v_a' lies in
                      this span for all a (D a nonzero polynomial), then g is holonomic
(among s+1 elements of a module generated by s elements there is a nontrivial linear relation),
with its converse `Holonomic.exists_span`.  Sums and products follow by taking the union, resp. the
products, of two such families.
```

`pderiv_add`, `pderiv_zero`, `pderiv_sum`, `theta`, `coeff_theta`, `X_mul_pderiv`, `theta_mul`, `pderiv_mul`, `pderiv_coe`, `pderiv_one`, `coe_poly_ne_zero`, `InSpan`, `InSpan.zero`, `InSpan.add`, `InSpan.pmul`, `InSpan.neg`, `InSpan.sub`, `InSpan.finsum`, `inSpan_single`, `inSpan_self`, `inSpan_mul`, `inSpan_inl`, `inSpan_inr`, `exists_dep`, `inSpan_step`, `inSpan_pow`, `holonomic_of_span`, `derFam`, `span_of_top`, `Holonomic.exists_span`, `Holonomic.add`, `Holonomic.mul`, `holonomic_poly`, `Holonomic.poly_mul`

## `EFInputs.lean` (111 lines, 13 declarations)

```
The two classical inputs of the proof, as propositions (NOT axioms), and the goal.
  SystemInput        = Lemma 2.1 of the note (André; Beukers / Fischler–Rivoal Prop. 2;
                       Cauchy and Frobenius for linear differential systems).
  MultiplicityInput  = Theorem A (Fischler–Rivoal, arXiv:1811.08758, Section 5), in the case used.
Nothing is proved here.
```

`sysMatrix`, `SolvesOn`, `RegularAtZero`, `remainder`, `zeroRemainderSpace`, `rho`, `iterStep`, `iter`, `rankAt`, `MultiplicityInput`, `cmap`, `SystemInput`, `MainGoal`

## `EFIter.lean` (135 lines, 9 declarations)

```
Higher derivatives of a remainder P · Y for a solution Y of Y' = A Y  (A = z^(-i0) A0):
  (P · Y)^(k) (z) = z^(-k i0) (iter_k P · Y)(z)   on the disc,
where iter is the recursion of the input (A2).  In particular at z = 1:
  (P · Y)^(k) (1) = ∑_i (iter_k P)_i(1) · Y_i(1).
```

`iterStep_eq`, `remainder_iterStep`, `remK_alg`, `remK`, `remK_zero`, `remK_one`, `hasDerivAt_remK`, `iteratedDeriv_remainder`, `iteratedDeriv_remainder_one`

## `EFIterQ.lean` (217 lines, 19 declarations)

```
The recursion `iter` over ℚ, and its integrality.
  iterQ : the same recursion on vectors of polynomials with rational coefficients;
          iter (cmat A0) i0 (cvec P) k = cvec (iterQ A0 i0 P k);
  intPoly : the subring ℤ[X] of ℚ[X];
  if d·P_i ∈ ℤ[X] and dB·(A0)_{l,i} ∈ ℤ[X] then d·dB^k·(iterQ k)_i ∈ ℤ[X];
  common denominators of finitely many polynomials / rational numbers.
```

`iterStepQ`, `iterQ`, `iterStep_cvec`, `iter_cvec`, `eval_one_iter`, `intPoly`, `mem_intPoly`, `intPoly_X`, `intPoly_C_int`, `intPoly_C_nat`, `intPoly_derivative`, `intPoly_eval_one`, `intPoly_iterStepQ`, `intPoly_iterQ`, `iterQ_eval_one_int`, `HasDen`, `hasDen_all`, `exists_common_den`, `exists_common_den_rat`

## `EFKer.lean` (91 lines, 6 declarations)

```
The kernel of a pairing: the elements a with R a ≡ 0 on the disc.
It is a submodule, stable under δ, and saturated (p • a in the kernel, p ≠ 0  ⇒  a in the kernel).
```

`IsPairing.kernel_stable`, `IsPairing.saturated`, `pairKer`, `mem_pairKer`, `pairKer_stable`, `pairKer_saturated`

## `EFLin.lean` (114 lines, 6 declarations)

```
Linear algebra on K^s with the dot product (K a field): linear forms are dot products, separation of a
vector from a subspace, the orthogonal of a set, double orthogonality, and existence of "dual" vectors.
```

`lin_repr`, `exists_dot_sep`, `perpSub`, `mem_perpSub`, `mem_of_perp_perp`, `dual_surj`

## `EFMain.lean` (337 lines, 8 declarations)

```
The end of the proof.
  Frame.Quo.vanish_of_C : a pairing vanishing on T and at 1 on the C_i vanishes on N* (on the disc);
  SData.forms : the package of linear forms for the frame of the construction (no frames in the statement);
  measure_of_forms : dichotomy (the forms span ℚ^(n+1)) and the final choice of the parameter;
  measure_pos, measure_zero, main_goal : `MainGoal`.
```

`SmallForms.mono`, `vanish_of_C`, `forms`, `measure_of_forms`, `abs_intCast_eq`, `measure_pos`, `measure_zero`, `main_goal`

## `EFMatA.lean` (191 lines, 15 declarations)

```
The matrix of power series U[G] = "G(zC)", where C is the rational matrix of multiplication by an
element θ of a finite extension K of ℚ, in a basis b of K over ℚ:
    U[G]_{ij} = ∑_N G_N (C^N)_{ij} z^N        (G in ℚ[[z]]).
Algebra only:  U[p·G] = M(p)·U[G] with M(p) = "p(zC)" (a matrix of polynomials);
               (U[G])' = C·U[G'];   U is additive;
               for D ≠ 0 and θ ≠ 0 there are a polynomial Dt ≠ 0 and a matrix A of polynomials with
               A·M(D) = Dt·1   (adjugate; det M(D) ≠ 0 by evaluation at a rational point).
```

`Lpow`, `Lpow_add`, `UG`, `coeff_UG`, `MP`, `MP_apply`, `coeff_MP`, `UG_pmul`, `pderiv_UG`, `UG_sum`, `MP_eval`, `exists_eval_ne`, `det_leftMul_ne`, `det_MP_ne`, `exists_adj`

## `EFMatB.lean` (264 lines, 14 declarations)

```
The entries of the matrix U[F] = F(zC) are E-functions when F is an E-function (C = the rational
matrix of multiplication by θ ≠ 0 in a basis of a finite extension K of ℚ).
  holonomic_UG   : holonomy.  If F lies in the ℚ[z]-span of v_1..v_s and D v_a' lies in this span,
                   then the entries of U[F] lie in the span of the entries of the U[v_a], and
                   Dt (U[v_a]_{kj})' lies in this span, where A M(D) = Dt 1 (file EFMatA);
  EG_UG          : growth and denominators (the entries of C^N are bounded by c^N and have the
                   denominator δ^N);
  isEFunction_UG : the conclusion.
```

`WU`, `inSpan_UG`, `adj_UG`, `holonomic_UG`, `Lpow_zero`, `Lpow_succ`, `exists_Lpow_bound`, `int_mem`, `nat_mem`, `exists_of_mem`, `exists_Lpow_den`, `ecoeff_UG`, `EG_UG`, `isEFunction_UG`

## `EFMatC.lean` (185 lines, 21 declarations)

```
The value F(α) is an eigenvalue of the real matrix U[F](1), and the characteristic polynomial of
this matrix has coefficients which are values at 1 of E-functions.
  K a field, finite over ℚ, with a basis b; θ ∈ K; ψ : K → ℝ a ring homomorphism, α = ψ(θ).
  valAt F x     : the value ∑ F_N x^N of a power series at a real point;
  eigen         : ∑_i U[F](1)_{ij} ψ(b_i) = F(α) ψ(b_j)        (termwise: θ^N b_j = ∑_i (C^N)_{ij} b_i);
  UE, gk, chi   : U[F] as a matrix over the ring of E-functions, the coefficients g_k of its
                  characteristic polynomial (E-functions), and the real polynomial
                  chi = ∑ g_k(1) X^k  = the characteristic polynomial of U[F](1);
  chi_root      : chi(F(α)) = 0.
```

`Lpow_basis`, `psi_smul`, `psi_basis_ne`, `pow_eigen`, `valAt`, `valAt_one`, `hasSum_eigen`, `hasSum_valAt`, `eigen`, `UE`, `gk`, `isEFunction_gk`, `U1`, `U1_apply`, `chi`, `chi_coeff`, `chi_eq`, `chi_monic`, `chi_natDegree`, `scalar_sub_apply`, `chi_root`

## `EFMatD.lean` (151 lines, 11 declarations)

```
The characteristic polynomial of U[F](1) over ℂ:  chi = ∏_j (X - F(α_j)).
  K a field, finite over ℚ, with a basis b; θ ∈ K; ψ : K → ℂ a ring homomorphism.
  eigenC        : ∑_i U[F](1)_{ik} ψ(b_i) = F(ψ θ) ψ(b_k)      (the complex form of `eigen`);
  charpoly_U1C  : if ψ_j (j ∈ ι) are ring homomorphisms K → ℂ and the matrix V = (ψ_j(b_i)) is
                  invertible, then V U = diag(F(ψ_j θ)) V, hence the characteristic polynomial of
                  U[F](1) is ∏_j (X - F(ψ_j θ));
  chi_map_prod  : the same for a power basis b_i = θ^i and homomorphisms with distinct ψ_j(θ)
                  (V is then a Vandermonde matrix).
```

`efun_ofReal`, `psi_smulC`, `pow_eigenC`, `eigenC`, `U1C`, `U1C_apply`, `U1C_eq`, `chi_map_eq_charpoly`, `charpoly_U1C`, `det_embed_ne`, `chi_map_prod`

## `EFMatFun.lean` (175 lines, 12 declarations)

```
Matrices of functions.
  * the function of a series with coefficient growth is entire;
  * three subrings of functions ℂ → ℂ: entire; differentiable on the disc; continuous at 1;
  * the determinant and the adjugate of a matrix with entries in a subring have entries in it;
  * the determinant and the adjugate of a matrix of functions, evaluated at a point.
```

`differentiable_efun_of_grow`, `entireSub`, `mem_entireSub`, `discSub`, `mem_discSub`, `entire_le_disc`, `cont1Sub`, `mem_cont1Sub`, `det_mem_subring`, `adjugate_mem_subring`, `det_fun_apply`, `adjugate_fun_apply`

## `EFMono.lean` (246 lines, 19 declarations)

```
The monomial generators of W = Pol_D ⊕ (Pol_{D−1})^n.
  TupIdx n k D : the pairs (κ, d), d an exponent of degree tdeg D κ (a finite type);
  monQ (κ, d)  : the tuple with the monomial t^d in the component κ;
  span_monQ    : they generate W over ℚ[z];
  fib1, polyPair_one_eq : the value at z = 1 of the pairing G ↦ G(z; ρφ(z)) is G(1; ρ);
  mono_sep     : a complex combination of the monQ which is killed at z = 1 by all the basic
                 pairings is zero (a polynomial vanishing at all points is zero).
```

`le_deg`, `tdeg_le`, `TupIdx`, `tupCode`, `tupCode_injective`, `tupIdx_finite`, `tupIdx_fintype`, `tsingle`, `tsingle_same`, `tsingle_ne`, `monQ`, `monQ_mem`, `sum_tsingle`, `mem_span_monQ`, `span_monQ_fin`, `fib1`, `polyPair_one_eq`, `fib1_monQ`, `mono_sep`

## `EFMonoVal.lean` (193 lines, 17 declarations)

```
Polynomials in values of E-functions, part 1: monomials.
The E-functions form a ring (file EFERing) and Theorem 2 (`measure_dep`, file EFDed) needs no
hypothesis of independence; so Theorem 2 applies to any finite family of monomials in E-functions.
  mono_measure       : for E-functions g_1..g_m and exponent vectors e_1..e_M, with
                       μ_k = ∏_i g_i(1)^(e_k i):  |a_0 + ∑ a_k μ_k| ≥ κ H^(-n-ε)  whenever the form
                       does not vanish; here 1, μ_{s_1}, .., μ_{s_n} are linearly independent over ℚ
                       and every μ_k is a rational combination of them;
  finrank_span_real  : the integer n as a dimension: if 1, v_1, .., v_n are independent (IndepR),
                       every element of a set W of real numbers is a rational combination of them
                       (RepR) and they lie in the ℚ-span of W, then this span has dimension n + 1;
  bound_transfer     : from the height of the vector of coefficients to any bound H ≥ 1 for the
                       coefficients.
```

`toE`, `monoS`, `ev1_monoS`, `monoF`, `isEFunction_monoF`, `monoV`, `val1_monoF`, `measure_dep_val`, `mono_measure`, `repR_of_eq`, `consR`, `consR_zero`, `consR_succ`, `rat_smul_eqR`, `linIndepR_of_indepR`, `finrank_span_real`, `bound_transfer`

## `EFN0.lean` (302 lines, 19 declarations)

```
The module N0 of the tuples (G, P_1, …, P_n) of W whose components P_i (i ≥ 1) lie in the orbit
module: it is admissible, and N0 = {(G, 0, …, 0)} + T.
Lifting to F: for a pairing R vanishing at 1 on T there is Y in F with the same values on the tuples
(G, 0, …, 0).   Consequences: a family in F dual to a basis of N0 modulo T, and the separation
property (an element of F which vanishes at 1 on this basis vanishes on W).
```

`polyPair_mul`, `polyPair_X`, `tsingle_mem_Wmod`, `homog_zero`, `homog_X_mul`, `pair_split`, `β`, `β_mem_Rsp`, `Ysp_le_pairSpan`, `N0`, `mem_N0`, `tsingle0_mem_N0`, `N0_adm`, `N0_split`, `val_N0`, `X_mul_orb`, `F_lift`, `F_dual`, `F_sep`

## `EFNilsson.lean` (39 lines, 5 declarations)

```
The disc |z - 1| < 1 and the Nilsson class at 0 for functions on it.
Definitions only.
```

`Disc`, `NilssonTerm`, `NilssonTerm.eval`, `NilssonGE`, `NilssonGE.mono`

## `EFOrd.lean` (168 lines, 10 declarations)

```
Orders at 0 and non-vanishing near 1.
  NilssonGE.congr_near : the Nilsson class only depends on the function near 0 in the disc;
  nilsson_common : a common order for finitely many Nilsson functions;
  exists_order_zero : for an entire function d with d(1) ≠ 0, 1/d has order ≥ -a at 0 (a ∈ ℕ),
                      and d ≠ 0 in the disc near 0;
  shiftS, efun_shift, nilssonGE_efun_of_coeff_zero : a series with coefficient growth whose first K
                      coefficients vanish defines a function of order ≥ K at 0;
  exists_ball_ne_zero : d ≠ 0 on a closed ball |z - 1| ≤ ρ, 0 < ρ < 1.
```

`NilssonGE.congr_near`, `nilsson_common`, `mem_Disc_of_norm_sub_le`, `exists_order_zero`, `shiftS`, `cc_shiftS`, `egrow_shiftS`, `efun_shift`, `nilssonGE_efun_of_coeff_zero`, `exists_ball_ne_zero`

## `EFOrdB.lean` (80 lines, 1 declarations)

```
The order at 0 of Y(P), from the identity of the rank step:
if δ·Y(∑ p_i C_i) = ∑_j ψ_j · ∑_s α_{j,s} Y(C_{I0 s}) with δ entire, δ(1) ≠ 0, α entire, and the
ψ_j = ∑_i p_i E_{i,j} have order ≥ κ at 0, then Y(∑ p_i C_i) has order ≥ κ - c2 for all Y in F,
with c2 independent of Y and of the p_i.
```

`order_of_reduction`

## `EFPair.lean` (134 lines, 8 declarations)

```
Pairings: functions R : M → (ℂ → ℂ) on a module M over ℚ[z] with an operator δ, which are
additive, ℚ[z]-linear (p acts on functions by multiplication by p(z)), and satisfy
  (R a)' = z^(-i0) R (δ a)   on the disc.
Examples: a ↦ a · Y for a solution Y of a system; G ↦ G(z ; ρ φ(z)) for polynomials in t.
The fibre lemma and the system induced on a subquotient are proved in this generality.
```

`IsPairing`, `IsPairing.zero`, `IsPairing.sum`, `IsPairing.sum_smul`, `IsPairing.eq_zero_of_fibre`, `IsPairing.solvesOn_quotient`, `IsPairing.remainder_eq`, `isPairing_remainder`

## `EFPoly.lean` (305 lines, 20 declarations)

```
Polynomials in the variables t^(i)_l with coefficients in polynomials in z:
  cder  = derivative of the coefficients (∂/∂z),
  bigD  = the operator z^i0 · 𝒟 of the note,
  evalAt w v = evaluation at z = w, t = v,
the chain rule along a curve, and formula (3.4) of the note for the curve w ↦ (w ; ρ φ(w)).
```

`cder`, `coeff_cder`, `cder_add`, `cder_C`, `cder_mul_X`, `bigD`, `evalAt`, `evalAt_C`, `evalAt_X`, `ChainAt2`, `chainAt2_C`, `chainAt2_add`, `sum_pderiv_mul_X`, `chainAt2_mul_X`, `hasDerivAt_evalAt_curve`, `evalAt_bigD`, `curve2`, `hasDerivAt_curve2`, `flow_algebra`, `hasDerivAt_evalAt_bigD`

## `EFPolyDeg.lean` (127 lines, 13 declarations)

```
Polynomials in values of E-functions, part 3: polynomials of bounded total degree.
  g_1, …, g_m ∈ ℚ[[z]] E-functions, θ = (g_1(1), …, g_m(1)), d ≥ 0.
  dimMono g d  : the dimension D over ℚ of the space spanned by the numbers θ^t, |t| ≤ d;
  poly_measure : |P(θ)| ≥ κ H^(-(D-1)-ε) for every P ∈ ℤ[x_1, …, x_m] of total degree ≤ d with
                 P(θ) ≠ 0 and coefficients at most H ≥ 1 in absolute value.
```

`boxFs`, `mem_boxFs`, `degFs`, `zero_notMem_degFs`, `coord_le_of_sum_le`, `mem_degFs`, `supp_of_totalDegree`, `monoSet`, `monoSet_eq`, `dimMono`, `poly_measure`, `dimMono_le`, `poly_measure_main`

## `EFPolyPair.lean` (124 lines, 14 declarations)

```
Polynomials in t with coefficients in ℚ[z], read with complex coefficients, and the pairing
  G ↦ (z ↦ G(z ; ρ φ(z)))
for the operator z^i0 𝒟 (formula (3.4) of the note in the form of a pairing).
```

`cpoly`, `cpoly_C`, `cpoly_X`, `coeff_cpoly`, `cder_cpoly`, `PdC`, `pdC_C`, `pdC_add`, `pdC_mul_X`, `pderiv_cpoly`, `bigD_cpoly`, `polyPair`, `isPairing_polyPair`, `polyPair_one`

## `EFPolyVal.lean` (159 lines, 12 declarations)

```
Polynomials in values of E-functions, part 2: polynomials with prescribed monomials.
  g_1, …, g_m ∈ ℚ[[z]] E-functions, θ = (g_1(1), …, g_m(1)), S a finite set of monomials x^t,
  t ≠ 0.  For polynomials P ∈ ℤ[x_1, …, x_m] all of whose monomials are 1 or in S:
  aeval_eq_form      : P(θ) = (constant term) + ∑_{t ∈ S} (coefficient of x^t) · θ^t;
  dim_monoSetS       : the space spanned by 1 and the θ^t, t ∈ S, has dimension n + 1, n ≤ |S|;
  poly_measure_supp  : |P(θ)| ≥ κ H^(-n-ε) whenever P(θ) ≠ 0 and all coefficients of P are at
                       most H ≥ 1 in absolute value; here n + 1 is the dimension over ℚ of the
                       space spanned by the numbers 1 and θ^t, t ∈ S, and n ≤ |S|.
```

`expS`, `coefV`, `termP`, `mono_zero`, `termP_zero`, `aeval_eq_sum`, `aeval_eq_form`, `monoSetS`, `finrank_monoSetS`, `dim_monoSetS`, `poly_measure_supp`, `poly_measure_supp_main`

## `EFPowVal.lean` (172 lines, 13 declarations)

```
Polynomials in one value of an E-function (a measure of transcendence).
  g ∈ ℚ[[z]] an E-function, θ = g(1), d ≥ 0.
  dimPow g d   : the dimension D over ℚ of the space spanned by 1, θ, …, θ^d;
  pow_measure  : |P(θ)| ≥ κ H^(-(D-1)-ε) for every P ∈ ℤ[x] of degree ≤ d with P(θ) ≠ 0 and
                 coefficients at most H ≥ 1 in absolute value;
  dimPow_of_linIndep : D = d + 1 if 1, θ, …, θ^d are linearly independent over ℚ; the exponent is
                 then d + ε.
```

`powF`, `isEFunction_powF`, `val1_powF`, `powSet`, `dimPow`, `aeval_eq_formP`, `finrank_powSet`, `dimPow_le`, `dimPow_of_linIndep`, `pow_measure_fine`, `pow_measure`, `pow_measure_indep`, `pow_measure_main`

## `EFProb1.lean` (133 lines, 5 declarations)

```
Problem 1 (Corollary 1 of the note): the irrationality measure of F(α), F an E-function with
rational coefficients, α a real algebraic number.
  irr_measure_abs : the statement for a field K finite over ℚ with a basis b, θ ∈ K, θ ≠ 0, and
                    a ring homomorphism ψ : K → ℝ, α = ψ(θ)  (files EFMatB, EFMatC, EFDed);
  problem1_fine   : K = ℚ(α) with the basis 1, α, …, α^(d-1):  |F(α) - p/q| ≥ C q^(-d(n+1)-ε)
                    with some n ≤ d;
  problem1        : the exponent d(d+1);
  problem1_main   : the same, from the two quoted inputs of Theorem 1.
```

`irr_measure_abs`, `rpow_div_mono`, `problem1_fine`, `problem1`, `problem1_main`

## `EFRank.lean` (326 lines, 20 declarations)

```
The rank step (Lemma 5.1 of the note), in an abstract form.
  Ψ (r × θ, entire functions), Λ (θ × θ, Λ(1) = 1), G1 (r × e), A (e × θ, constants) with
      Λ(z) Ψ_i(z) = ᵗA G1_i(z)   on the disc,   rank A = e,   rank G1(1) = e.
  Then there are columns B0 and rows I0 (e of each) with δ := det Ψ_{I0,B0} nonzero at 1, and
      δ(z) y(z) = Ψ_{·,B0}(z) · adj(Ψ_{I0,B0}(z)) · y_{I0}(z)      on the disc
  for every vector y(z) = G1(z) a (a constant) of functions differentiable on the disc.
```

`exists_minor`, `adj_solve`, `exists_g`, `cramer_span`, `LamF`, `hMat`, `hMatF`, `lam_one`, `hMat_one`, `hMat_eq`, `continuousAt_det_hMat`, `M0F`, `FLfun`, `FRfun`, `FLfun_apply`, `FRfun_apply`, `M0F_entire`, `FLfun_mem`, `FRfun_mem`, `rank_reduce`

## `EFReduce.lean` (230 lines, 4 declarations)

```
The rank step in the frame.
For an admissible module Ns with a basis C_1..C_r modulo T and e = e(Ns):
there are series E_{i,j} (i ≤ r, j ≤ e) with coefficient growth, indices I0, an entire function δ
with δ(1) ≠ 0, and entire functions α_{j,s}, such that for every Y in F and all polynomials p_i,
    δ · Y(∑ p_i C_i) = ∑_j (∑_i p_i E_{i,j}) · ∑_s α_{j,s} Y(C_{I0 s})      on the disc.
So only the e functions ∑_i p_i E_{i,j} have to vanish to a high order at 0.
```

`FRfun_apply'`, `reduce_assemble`, `exists_reduction`, `exists_reduction`

## `EFRemainder.lean` (75 lines, 4 declarations)

```
The derivative of a remainder P · Y for a solution Y of Y' = A Y:
  (P · Y)' = z^(-i0) (Δ₀ P) · Y,   Δ₀ P = z^i0 P' + ᵗA0 P   (a vector of polynomials).
```

`stepD`, `eval_stepD`, `hasDerivAt_remainder`, `remainder_one`

## `EFSeries.lean` (260 lines, 24 declarations)

```
Power series with rational coefficients as functions: sums, products, polynomials.
The vector of E-functions f as a solution of its differential system on the disc,
and the identity φ(z) f(z) = f(1).
```

`AbsConv`, `AbsConv.hasSum`, `absConv_of_isEFunction`, `absConv_pderiv`, `cc_sum`, `AbsConv.sum`, `efun_sum`, `cc_mul`, `term_mul`, `AbsConv.mul`, `efun_mul`, `cc_poly`, `poly_term_zero`, `absConv_poly`, `efun_poly`, `coe_X_pow`, `efun_system`, `fvec`, `fvec_one`, `mulVec_eq`, `sysMatrix_apply_rat`, `sysMatrix_mulVec_fvec`, `solvesOn_fvec`, `phi_mulVec_fvec`

## `EFSiegelB.lean` (208 lines, 7 declarations)

```
The functions ψ_j of the Siegel construction: convergence, the value as ∑ p_i(z) E_{i,j}(z), and
the bound   |ψ_j(z)| ≤ r M B C · (2 C R)^K / K! · T(2 C R)   for |z| ≤ R,
when ψ_j = O(z^K) and |π| ≤ B   (T(x) = ∑ x^n / n!).
```

`expSum`, `absConv_of_grow`, `absConv_psiS`, `efun_psiS`, `ecoeff_psiS_le`, `efun_tail_le`, `psiS_bound`

## `EFSiegelE.lean` (342 lines, 15 declarations)

```
Siegel's lemma for a matrix of series of the class EG.
  E_{i,j} (i < r, j < u) in EG;  unknown integers π_{i,ν} (i < r, ν < M);
  p_i = ∑_ν π_{i,ν} z^ν / ν!,   ψ_j = ∑_i p_i E_{i,j}.
If  u K Q + u M ≤ r M Q  then there is π ≠ 0 with |π_{i,ν}| ≤ C0^(M Q) and ψ_j = O(z^K) for all j.
```

`prod_le_prod_nat`, `eg_uniform`, `coe_finsum`, `ecoeff_sum`, `coe_term_mul`, `ecoeff_term`, `polS`, `psiS`, `ecoeff_psiS`, `siegelMat`, `mulVec_siegelMat`, `siegelMat_abs_le`, `siegel_exponent`, `siegel_base`, `siegel_eg`

## `EFSiegelInt.lean` (36 lines, 1 declarations)

```
Siegel's lemma over ℤ (from Mathlib), in the form used here: a bound for the entries of the
matrix gives a bound for the coordinates of the solution.
```

`siegel_int`

## `EFSlope.lean` (80 lines, 1 declarations)

```
A selection lemma: among objects with a "numerator" r and a "denominator" e ≥ 1 (both bounded),
there is one of maximal slope r/e and, among those of maximal slope, of minimal r.
```

`exists_max_slope_min`

## `EFSlopeB.lean` (164 lines, 10 declarations)

```
The slope bound.   W itself is admissible, with r(W) = dim A(T) and e(W) = dim F̄; so the maximal
slope is at least dim A(T) / dim F̄.  In the concrete frame, dim A(T) ≥ H(D) + n H(D − 1) and
dim F̄ ≤ H(D); with a degree D such that (1 − ε) H(D) ≤ H(D − 1) this gives
    r(N*) ≥ (1 + n (1 − ε)) e(N*).
```

`Wtop`, `mem_Wtop`, `Wtop_adm`, `Asp_Wtop`, `rN_Wtop`, `eN_Wtop`, `slope_top`, `slope_arith_nat`, `slope_bound`, `system_slope`

## `EFSpan.lean` (135 lines, 12 declarations)

```
The space of pairings spanned by a family of basic pairings; the pairings vanishing at z = 1
on a set; evaluation at z = 1 on a family of generators.
```

`isPairing_zero`, `IsPairing.add_pair`, `IsPairing.const_mul_pair`, `pairingSub`, `pairSpan`, `isPairing_of_mem_span`, `vanishAt1`, `mem_vanishAt1`, `mem_vanishAt1_iff`, `evalGen`, `evalGen_apply`, `mem_vanishAt1_of_evalGen`

## `EFSym.lean` (319 lines, 13 declarations)

```
Problem 1 in the form of Corollary 1 of the note: the exponent d · n₁(F, α), where n₁(F, α) is the
dimension over ℚ of the span of the elementary symmetric functions e_0, …, e_d of the numbers
F(α_1), …, F(α_d), the α_j being the conjugates of α (the complex roots of its minimal polynomial).
  chi_map_roots   : chi = ∏_{r ∈ R} (X - F(r)) for a multiset R of d distinct complex numbers
                    which are images of θ under ring homomorphisms K → ℂ;
  chi_coeff_esymm : the coefficients of chi are ± the elementary symmetric functions of the F(r);
  irr_measure_sym : the measure with the exponent d · dim Span{e_k(F(r))};
  conjVals, n1    : the definitions for K = ℚ(α);
  problem1_sym    : |F(α) - p/q| ≥ C q^(-d n₁(F,α) - ε);   n1_le : n₁(F, α) ≤ d + 1.
```

`card_aroots_C`, `nodup_aroots_C`, `rep_to_complex`, `chi_map_roots`, `chi_coeff_esymm`, `esymm_eq_coeff`, `irr_measure_sym`, `conjVals`, `n1`, `n1_le`, `valAt_mem_conjVals`, `problem1_sym`, `problem1_sym_main`

## `EFSys.lean` (208 lines, 15 declarations)

```
General facts about a system Y' = A Y in coordinates (A = z^(-i0) A0, A0 a matrix of polynomials):
  * a fundamental matrix gives all the solutions, and their Nilsson property at 0;
  * the fibre lemma: for a submodule N of polynomial vectors, stable under Δ₀, a solution whose
    remainders vanish at z = 1 for all P in N has identically zero remainders for all P in N.
```

`NilssonGE.congr`, `nilssonGE_zero`, `NilssonGE.finset_sum`, `NilssonGE.mul_const`, `solvesOn_mulVec_const`, `eq_mulVec_of_fundamental`, `regularAtZero_of_fundamental`, `cvec`, `cmat`, `sysMatrix_cmat_apply`, `stepD_cvec`, `remainder_cvec`, `eval₂_sum_smul`, `remainder_cvec_sum_smul`, `remainder_eq_zero_of_fibre`

## `EFTransc.lean` (66 lines, 3 declarations)

```
Transcendental values of E-functions: a measure of transcendence with the exponent d + ε.
  linIndep_pow_of_transcendental : if θ is transcendental then 1, θ, …, θ^d are linearly
                                   independent over ℚ;
  pow_measure_transc : if θ = g(1) is transcendental (g an E-function with rational coefficients)
                       then |P(θ)| ≥ κ H^(-d-ε) for every P ∈ ℤ[x] of degree ≤ d with P(θ) ≠ 0 and
                       coefficients at most H ≥ 1 in absolute value.
```

`linIndep_pow_of_transcendental`, `pow_measure_transc`, `pow_measure_transc_main`

## `EFTransfer.lean` (316 lines, 19 declarations)

```
Arithmetic of small integer forms (no frames here).
  transfer_full : integer vectors b_k spanning ℚ^l, |b_k| ≤ H, |∑ b_{k,ι} ϑ_ι| ≤ ε
                  ⇒ |ϑ_ι0| ≤ l! · ε · H^(l-1)       (Cramer, and |det| ≥ 1 for a nonzero integer);
  transfer_sub  : if the b_k span (over ℚ) the same space as given rational vectors m_i ≠ 0, and
                  this space is not everything, and the ϑ_ι are ℚ-linearly independent, then
                  c ≤ ε · H^(d-2) with c > 0 depending only on ϑ and the m_i
                  (elimination of one coordinate at a time).
```

`selI`, `selC`, `cramer_col`, `transfer_full`, `exists_succAbove_of_ne`, `insZ`, `insZ_same`, `insZ_succAbove`, `sum_insZ`, `elimϑ`, `elim_identity`, `SmallForms`, `IndepQ`, `IndepQ.ne_zero`, `transfer_full'`, `elim_indep`, `elim_ne_zero`, `elim_small`, `transfer_sub`

## `EFUnique.lean` (182 lines, 16 declarations)

```
Uniqueness for the linear system Y' = A Y on the disc |z - 1| < 1:
a solution with Y(1) = 0 vanishes; two solutions with the same value at 1 coincide.
(Gronwall's inequality along the segment from 1 to z.)
```

`seg`, `seg_zero`, `seg_one`, `continuous_seg`, `hasDerivAt_seg`, `seg_mem_Disc`, `sysMatrix_apply`, `norm_entry_le`, `exists_bound_seg`, `mulVec_apply_sum`, `norm_mulVec_le`, `lipschitz_aux`, `hasDerivAt_along_seg`, `solvesOn_eq_zero`, `SolvesOn.sub`, `solvesOn_ext`

## `EFYfam.lean` (197 lines, 6 declarations)

```
A family of F which is a basis modulo the pairings vanishing on Ns.
  exists_indep_mod2: vectors of U independent modulo A which generate U modulo A;
  right_inverse_of_indep: a small lemma of linear algebra;
  Frame.exists_Yfam: e(Ns) elements Y_j of F, independent modulo the pairings vanishing at 1 on Ns,
    and such that every Y in F is a combination of the Y_j on Ns (on the disc).
```

`exists_indep_mod2`, `sum_swap3`, `sum_delta`, `sum_delta_right`, `right_inverse_of_indep`, `exists_Yfam`

## `EFZero.lean` (246 lines, 4 declarations)

```
The zero estimate in the abstract frame, from the multiplicity estimate (Theorem A).
  Ns: an admissible module of maximal slope r/e and, among those, of minimal r;  S: the system on
  Ns/T (rank r);  P = ∑ p_i C_i with deg p_i ≤ N, p ≠ 0;  all the pairings of F vanish to order ≥ κ
  at 0 on P.  If κ is large,
       (N+1)(r s − 1) + (c1+1) e s ≤ e s κ        (e = e(Ns), s = number of generators),
  then for every integer τ with (N+1) r − τ ≤ e κ, 0 ≤ τ ≤ N − c1, and every α ≠ 0:
       r ≤ rank of the first τ + c1 − 1 derivatives of P at α.
  Proof: Theorem A is applied twice to the system on Ns/T and the e(N') solutions coming from F
  with independent remainders, N' = N'(P):  first with τ = −c1 − 1 (an upper bound for κ, which with
  the choice of Ns gives r(N') = r, that is ϱ = 0, and e(N') = e), then with the given τ.
```

`exists_indep_mod`, `slope_arith`, `exists_indep_remainders`, `zero_estimate`
