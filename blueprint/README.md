# Blueprint
Paper: L. Bos, N. Levenberg, J. Ortega-Cerdà, *Optimal polynomial prediction measures and extremal polynomial growth*, Constr. Approx. 54 (2021), 431–453. The printed PDF is the source. Namespace `OptPred`.

The space `ℂ_n[z]` enters only as a finite-dimensional space `V` of continuous functions `E → 𝕜`: `polyFun 𝕜 n` (one variable), `mvPolyFun 𝕜 d n` (`d` variables). `supNorm K p` = `‖p‖_K`; `sqInt μ p` = `∫|p|²dμ`; `growth V K z₀` = maximal growth (2); `christoffel V μ z₀` = `K_n^μ(z₀,z₀)` by (9); `probOn K` = `𝓜(K)`. These sizes are in `ℝ≥0∞`, so `1/0 = ∞` as in the paper and no hypothesis "K is determining" is needed.

| Doc | Lean file | Content | Depends on |
|---|---|---|---|
| M01 | `Defs`, `Basic` | (1), (2), (9), existence of extremal and prediction polynomials, Gram matrix | Mathlib |
| M02 | `Kernel`, `Regression` | p. 433–435: kernel, Gram matrix, uniqueness; (3)–(6) | M01 |
| M03 | `Minimax` | Proposition 2.1 | M01 |
| M04 | `Equivalence`, `SeveralVariables` | Theorem 2.2, Remark 2.3, Lemma 1.2, Examples 1.1, 2.4, counterexample | M02, M03 |
| M05 | `Disc` | Proposition 2.5 (corrected), non-uniqueness on the disc | M02–M04 |
| M06 | `Nodes` | Section 3: measures on `n + 1` points, the weights, Lemmas 3.1, 3.3 | M04 |
| M06 | `Interval` | Section 3: support, Remarks 3.2, 3.4, uniqueness | `Nodes` |
| M07 | `QPoly`, `Imaginary` | Section 4: Lemmas 4.1–4.7, Propositions 4.5, 4.8, 4.9 | M06 |
| M08 | `Classical` | (11), Hoel–Levine, Erdős | M06 |

**Statements that differ from the paper**
* Theorem 2.2, second criterion: false as printed (counterexample in M04); corrected.
* Proposition 2.5: false as printed for `z₀ ∉ ℝ`, `n ≥ 1`; true with the Poisson kernel of `1/conj z₀`. Both facts are stated.
* More general than the paper: Lemmas 4.3, 4.4, Proposition 4.5 and Corollary 4.6 for all real `a`; Proposition 4.9 also for `a ≤ 0`; Lemmas 3.1, 3.3 for any distinct real points. Remark 3.4 has `≤ 1` in place of `= 1` (the same).
* Section 3 needs `n ≥ 1`. (12) is for `j ≥ 0`. The formula for `G(z)⁻¹` needs `n ≥ 1`.

**Literature.** Nothing is assumed. The minimax theorem is Sion's theorem of Mathlib. The results of Hoel–Levine and Erdős, quoted in the introduction and not used, are proved too.
**Not formalized:** the Kiefer–Wolfowitz equivalence of D- and G-optimal designs (p. 436) and the use of the minimax theorem by Berndtsson (p. 437), both only quoted; the remark on numerical experiments (p. 452) and Yuditskii's general solution (note added in proof).
