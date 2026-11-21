# Values of E-functions: the formalization (namespace `EFun`)

75 files `ClaudeLean/EF*.lean`, 14 200 lines, Lean 4.34.1, Mathlib `v4.34.1`.
The proofs follow the accompanying paper statement by statement; the numbering below is that of the
paper.

## The statements

Throughout, g, g_i, F ∈ ℚ[[z]] are E-functions (`IsEFunction`: holonomic, with the usual conditions on
the size and on the common denominators of the numbers N!·g_N), `val1 g` = g(1), and
H = max(1, max |h_i|) (`height`).

**Theorem 1** (`main_goal : SystemInput → MultiplicityInput → ∀ n, Measure n`).
If 1, g_1(1), …, g_n(1) are linearly independent over ℚ, then for every ε > 0 there is c > 0 with
|h_0 + h_1 g_1(1) + … + h_n g_n(1)| ≥ c·H^(−n−ε) for all non-zero integer vectors h.

**Theorem 2** (`measure_dep`). For arbitrary E-functions g_1, …, g_m, let n + 1 be the dimension over ℚ
of the span of 1, g_1(1), …, g_m(1). Then |h_0 + Σ h_k g_k(1)| ≥ c·H^(−n−ε) for all integer vectors h
for which the left-hand side is not 0. (In Lean the integer n is described by a maximal independent
subfamily: `IndepR`, `RepR`.)

**Proposition 3** (`root_measure`). Let λ be an irrational real root of a monic polynomial of degree d
whose coefficients are values at 1 of E-functions. Then |λ − p/q| ≥ C·q^(−d(n+1)−ε) with n ≤ d as in
Theorem 2 for the coefficients.

**Corollary 4 = Problem 1** (`problem1_sym_main`; `problem1_main` with the exponent d(d+1)).
Let α ≠ 0 be a real algebraic number of degree d with conjugates α_1, …, α_d, and F(α) irrational. Then
|F(α) − p/q| ≥ C·q^(−d·n1 − ε), where n1 = `n1 F α` ≤ d + 1 (`n1_le`) is the dimension over ℚ of the
span of the elementary symmetric functions e_k(F(α_1), …, F(α_d)), 0 ≤ k ≤ d (`conjVals`).
No hypothesis on the singularities of the differential equation of F is made.

**Corollary 6** (`poly_measure_main`). Let θ_i = g_i(1), 1 ≤ i ≤ m, d ≥ 0, and let D = `dimMono g d` be
the dimension over ℚ of the span of the monomials of total degree ≤ d in θ_1, …, θ_m (`monoSet`). Then
|P(θ)| ≥ κ·H^(−(D−1)−ε) for all P ∈ ℤ[x_1, …, x_m] of total degree ≤ d with P(θ) ≠ 0 whose coefficients
are at most H ≥ 1 in absolute value. Also 1 ≤ D ≤ (number of the monomials) (`dimMono_le`).
The version for polynomials with prescribed monomials is `poly_measure_supp_main`.

**Corollary 7** (`pow_measure_main`, `pow_measure_transc_main`). For θ = g(1) and P ∈ ℤ[x] of degree ≤ d
with P(θ) ≠ 0: |P(θ)| ≥ κ·H^(−(D−1)−ε), D = `dimPow g d` = dim span(1, θ, …, θ^d), 1 ≤ D ≤ d + 1
(`dimPow_le`); D = d + 1 if 1, θ, …, θ^d are linearly independent (`dimPow_of_linIndep`,
`pow_measure_indep`). If θ is transcendental, |P(θ)| ≥ κ·H^(−d−ε) for every d.

Corollary 5 of the paper (coefficients in a number field) and the remarks are not formalized.

## The two quoted results

`SystemInput` and `MultiplicityInput` (file `EFInputs.lean`) are propositions which appear as
hypotheses of `main_goal` and of all the `…_main` theorems; they are not axioms, and the theorems
without the suffix `_main` take the conclusion `∀ n, Measure n` of Theorem 1 as their hypothesis.

* `SystemInput` — for E-functions g_i with 1, g_i(1) linearly independent over ℚ: a differential system
  z^(i0)·f′ = S0·f with a matrix S0 of polynomials with rational coefficients, a solution
  (f_0 = 1, f_1, …, f_m) consisting of E-functions which are linearly independent over ℂ(z), rational
  numbers c with g_i(1) = Σ_l c_(i,l) f_l(1), and a matrix function φ on the disc |z − 1| < 1 with
  φ(1) = 1 and φ′ = −φ·(z^(−i0) S0), whose entries are in the Nilsson class at 0 (`NilssonGE`).
* `MultiplicityInput` — the multiplicity estimate, in the form used, for a system z^(i0)·Y′ = A0·Y with
  polynomial coefficients for which all solutions on the disc are in the Nilsson class at 0
  (`RegularAtZero`): a lower bound for the rank of the matrix of the derivatives at a point α ≠ 0 of a
  vector of polynomials of degree ≤ N whose remainders have a large total order at 0.

A reader who wants to rely on the formalization has to check that these two statements are correct
statements of the literature, and that `Measure`, `IsEFunction`, `val1`, `ValuesIndependent`, `height`
(and, for the corollaries, `valAt`, `conjVals`, `n1`, `dimMono`, `monoSet`, `dimPow`, `powSet`) say what
is intended. All of them are printed by `tools/Audit.lean`; the paper reproduces them and writes the two
inputs out in ordinary mathematical language (its Appendix A).

## The files

| part | files, lines | files `ClaudeLean/EF*.lean` (in order of dependence) |
|---|---|---|
| statements | 3, 274 | `EFDefs`, `EFNilsson`, `EFInputs` |
| analysis on the disc, systems | 10, 1728 | `EFDisc`, `EFUnique`, `EFRemainder`, `EFEntire`, `EFSeries`, `EFSys`, `EFIter`, `EFIterQ`, `EFMatFun`, `EFOrd` |
| pairings and frames; the abstract zero estimate; the parts of the construction stated for frames | 22, 3673 | `EFPair`, `EFKer`, `EFSpan`, `EFFrame`, `EFSlope`, `EFFrame2`, `EFBasis`, `EFFrame3`, `EFFrame4`, `EFZero`, `EFLin`, `EFFrame5`, `EFYfam`, `EFRank`, `EFReduce`, `EFOrdB`, `EFBound`, `EFAux`, `EFDer`, `EFForms0`, `EFFormsA`, `EFForms` |
| the construction | 15, 2802 | `EFPoly`, `EFPolyPair`, `EFBig`, `EFFin`, `EFMono`, `EFConc`, `EFConc2`, `EFGrowth`, `EFDeg`, `EFDimA`, `EFDimF`, `EFSlopeB`, `EFN0`, `EFBridge`, `EFCoord` |
| Siegel's lemma | 4, 885 | `EFEG`, `EFSiegelInt`, `EFSiegelE`, `EFSiegelB` |
| arithmetic and the end of the proof of Theorem 1 | 4, 1218 | `EFTransfer`, `EFEnd0`, `EFAnal`, `EFMain` |
| verified, not used by `main_goal` | 2, 289 | `EFChain`, `EFFlow` |
| values at algebraic points (Theorem 2, Proposition 3, Corollary 4) | 10, 2614 | `EFHol`, `EFERing` (the ring of E-functions); `EFMatA`, `EFMatB`, `EFMatC`, `EFMatD` (the matrix F(zC)); `EFDed`, `EFDim`; `EFProb1`, `EFSym` |
| polynomials in the values (Corollaries 6, 7) | 5, 717 | `EFMonoVal`; `EFPolyVal`, `EFPolyDeg`; `EFPowVal`, `EFTransc` |

The development imports from the first formalization (namespace `ExpAlpha`) the final choice of the
parameter (`Endgame`, with its dependencies) and some elementary analysis (`Analysis2`, `DetArg`).

## Verification record

`docs/build-reports/efun_b39_report.txt` is the report of the last build on the author's server
(20 November 2026): all the 75 files written anew, no `sorry` and no `axiom` declaration, the whole
library and the four top modules (`EFSym`, `EFFlow`, `EFPolyDeg`, `EFTransc`) built, and for each of the
final theorems

    depends on axioms: [propext, Classical.choice, Quot.sound]

`docs/build-reports/build_and_audit_report_bfaa632.txt` is the report of `tools/build_and_audit.sh` on a
fresh clone of this repository at commit `bfaa632` (21 November 2026): the checksums of the 135 source
files agree with `SHA256SUMS`, the whole library is built (9055 jobs, no error), and the 23 audited
theorems of both parts depend only on the three axioms above.
