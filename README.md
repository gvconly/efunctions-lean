# Values of E-functions and e^α: Lean 4 formalizations

This repository contains two Lean 4 / Mathlib formalizations, in one library (`ClaudeLean`):

1. **Rational approximations to e^α, α algebraic** (namespace `ExpAlpha`, 55 files): the bound
   μ(e^α) ≤ d · n(α) ≤ d(d+1) for the irrationality exponent of e^α.
2. **A sharp measure of linear independence for values of E-functions with rational coefficients**
   (namespace `EFun`, 75 files `ClaudeLean/EF*.lean`): the measure with exponent n + ε, and its
   consequences for irrationality exponents of values at algebraic points and for polynomials in the
   values.

The first commit of this repository contains the formalization of part 1 exactly as it was completed
on 12 November 2026 (commit `5cfb39a`, git tree `fba56ceae340ef1534e382b8133a6ac3c7e6c290`); the 55 files of
part 1 have not been changed since (the root file `ClaudeLean.lean` now also imports part 2).

All final statements depend only on the axioms `propext`, `Classical.choice`, `Quot.sound`.
There is no `sorry`, `admit`, `axiom` or `native_decide` in the sources.

## 1. Rational approximations to e^α (namespace `ExpAlpha`)

A formalization of the bound

    μ(e^α) ≤ d · n(α) ≤ d(d+1)

for the irrationality exponent of e^α, where α ≠ 0 is a real algebraic number of degree d
(G. V. Chudnovsky, *Contributions to the Theory of Transcendental Numbers*, AMS 1984, Ch. 3),
following the complete proof given in the accompanying paper
"Rational approximations to e^α, α algebraic: the norm-form method revisited".

| Lean name | Statement |
|---|---|
| `measure_theorem` (`Measure.lean`) | Dirichlet-sharp measure of linear independence for values θ_i = Σ_β c_{iβ} e^β of exponential sums that are invariant under all embeddings of the number field |
| `theoremA` (`ThmA5b.lean`) | for real algebraic α ≠ 0 and ε > 0 there is c > 0 with c / q^(d·nA α + ε) ≤ \|e^α − p/q\| for all integers p, q ≥ 1 |
| `theoremA_cor` | the same with exponent d(d+1) + ε |
| `theoremA_trace_zero` (`ThmB1.lean`) | exponent d² + ε if the coefficient of x^(d−1) of the minimal polynomial is 0 |
| `theoremA_even` (`ThmB3.lean`) | exponent d(d/2+1) + ε if the minimal polynomial p satisfies p(−x) = p(x) |
| `nA_eq_of_trace_ne_zero` (`ThmB2.lean`) | nA α = d + 1 if the trace is not 0 |
| `nA_eq_finrank_Ekfun` (`ThmB4.lean`) | nA α = dim_ℂ span of the functions z ↦ e_k(e^{α_1 z}, …, e^{α_d z}), 0 ≤ k ≤ d |

Here `nA α` is the rank over ℚ of the vectors c_k (k = 0..d), where c_k(β) is the number of
k-element sub-multisets of the conjugates of α with sum β.

## 2. Values of E-functions (namespace `EFun`)

E-functions are taken in the strict sense, with rational coefficients (`EFun.IsEFunction`);
`val1 g` is the value g(1).

**Two results of the literature are quoted, as explicit hypotheses.** They are the propositions
`EFun.SystemInput` (the differential system attached to given E-functions and its fundamental matrix
on a disc; André, Beukers, Fischler–Rivoal) and `EFun.MultiplicityInput` (a case of the multiplicity
estimate of Fischler and Rivoal). They are *not* Lean axioms: every
theorem below which needs them has them as hypotheses, and their exact statements are printed by
`tools/Audit.lean`. Everything else is proved.

| Lean name | Statement |
|---|---|
| `main_goal` (`EFMain.lean`) | `SystemInput → MultiplicityInput → ∀ n, Measure n`: for E-functions g_1, …, g_n with 1, g_1(1), …, g_n(1) linearly independent over ℚ, and ε > 0, there is c > 0 with \|h_0 + h_1 g_1(1) + … + h_n g_n(1)\| ≥ c·H^(−n−ε) for all non-zero integer vectors h, H = max(1, max \|h_i\|) |
| `measure_dep` (`EFDed.lean`) | the same without the hypothesis of independence, for all h for which the form is not 0; n + 1 is the dimension over ℚ of the span of 1 and the values |
| `root_measure` (`EFDed.lean`) | an irrational real root λ of a monic polynomial of degree d whose coefficients are values at 1 of E-functions: \|λ − p/q\| ≥ C·q^(−d(n+1)−ε), n ≤ d |
| `problem1_sym_main` (`EFSym.lean`) | F an E-function, α ≠ 0 real algebraic of degree d, F(α) irrational: \|F(α) − p/q\| ≥ C·q^(−d·n1 F α − ε), where `n1 F α` ≤ d + 1 is the dimension over ℚ of the span of the elementary symmetric functions of F(α_1), …, F(α_d), α_j the conjugates of α |
| `problem1_main` (`EFProb1.lean`) | the same with the exponent d(d+1) + ε |
| `poly_measure_main` (`EFPolyDeg.lean`) | θ_i = g_i(1), P ∈ ℤ[x_1, …, x_m] of total degree ≤ d with P(θ) ≠ 0 and coefficients at most H ≥ 1 in absolute value: \|P(θ)\| ≥ κ·H^(−(D−1)−ε), D = `dimMono g d` the dimension over ℚ of the span of the monomials of degree ≤ d in the θ_i |
| `pow_measure_main` (`EFPowVal.lean`) | θ = g(1), P ∈ ℤ[x] of degree ≤ d with P(θ) ≠ 0: \|P(θ)\| ≥ κ·H^(−(D−1)−ε), D = `dimPow g d` the dimension of the span of 1, θ, …, θ^d |
| `pow_measure_transc_main` (`EFTransc.lean`) | if g(1) is transcendental: \|P(g(1))\| ≥ κ·H^(−d−ε) for all d |

More details, the list of the files and the correspondence with the paper: `docs/E_FUNCTIONS.md`;
all declarations: `docs/EF_LEAN_INDEX.md`.

## Building

    lake exe cache get      # on machines with many cores: `ulimit -n 65536` first
    lake build

The Lean and Mathlib versions are pinned in `lean-toolchain` and `lake-manifest.json`
(Lean 4.34.1, Mathlib `v4.34.1`).

## Checking

    bash tools/build_and_audit.sh

verifies the checksums of the sources (`SHA256SUMS`), scans them for `sorry` and `axiom`, builds the
library, and prints the axioms and the exact statements of the final theorems
(`tools/Audit.lean`) into `build_and_audit_report.txt`. The report of this script on a fresh clone
(commit `bfaa632`) and the report of the last build during the development are in `docs/build-reports/`.

To check one theorem by hand:

    echo 'import ClaudeLean
    #print axioms EFun.main_goal' > Check.lean && lake env lean Check.lean

## Credits

Mathematics: G. V. Chudnovsky (1984 and the accompanying papers). The Lean sources were written by
Claude (Anthropic) and compiled and checked on the author's server.

## Licence

Copyright 2026 G. V. Chudnovsky. The contents of this repository are licensed under the
Apache License, Version 2.0; the full text is in `LICENSE`.
