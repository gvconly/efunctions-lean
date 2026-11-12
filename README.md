# Rational approximations to e^α, α algebraic: a Lean 4 formalization

This repository contains a Lean 4 / Mathlib formalization of the bound

    μ(e^α) ≤ d · n(α) ≤ d(d+1)

for the irrationality exponent of e^α, where α ≠ 0 is a real algebraic number of degree d
(G. V. Chudnovsky, *Contributions to the Theory of Transcendental Numbers*, AMS 1984, Ch. 3),
following the complete proof given in the accompanying paper
"Rational approximations to e^α, α algebraic: the norm-form method revisited".

## Main statements (namespace `ExpAlpha`)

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

All statements depend only on the axioms `propext`, `Classical.choice`, `Quot.sound`.
There is no `sorry`, `admit`, `axiom` or `native_decide` in the sources.

## Building

    lake exe cache get      # on machines with many cores: `ulimit -n 65536` first
    lake build

The Lean and Mathlib versions are pinned in `lean-toolchain` and `lake-manifest.json`.

## Checking the axioms

    echo 'import ClaudeLean
    #print axioms ExpAlpha.theoremA' > Check.lean && lake env lean Check.lean

## Credits

Mathematics: G. V. Chudnovsky (1984 and the accompanying paper). The Lean sources were written by
Claude (Anthropic) and compiled and checked on the author's server.
