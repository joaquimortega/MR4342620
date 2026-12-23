# Formalization of Bos, Levenberg and Ortega-Cerdà, *Optimal polynomial prediction measures and extremal polynomial growth* (2021)

A Lean 4 / Mathlib formalization of

> L. Bos, N. Levenberg, J. Ortega-Cerdà, *Optimal polynomial prediction measures and extremal polynomial growth*, Constr. Approx. **54** (2021), 431–453. [doi:10.1007/s00365-020-09522-1](https://doi.org/10.1007/s00365-020-09522-1). MR4342620.

Page numbers are those of the journal. The formalization was directed by one of the authors.

For a compact set `K` and a point `z₀` outside `K`, the paper compares two problems: to find the probability measure on `K` that minimizes the variance of the least squares predictor at `z₀` by polynomials of degree at most `n`, and to find the polynomial bounded by `1` on `K` with maximal growth at `z₀`. They are equivalent. For `K = [-1, 1]` and a purely imaginary point `z₀ = ai` the solution is explicit.

## What is proved

All the numbered results of the paper, with complete proofs: no `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`, and **no hypothesis taken from the literature**. Two statements are false as printed, one half of Theorem 2.2 and Proposition 2.5 for non-real `z₀`; they are proved in a corrected form.

| Paper | Lean (namespace `OptPred`) | File |
|---|---|---|
| (1), (2), (9), Gram matrix, dimension of the space | `growth_eq_iSup_div`, `christoffel_eq_iSup_div`, `isDefinite_iff_det_gram`, `finrank_mvPolyFun` | `Basic.lean` |
| (3)–(6): the variance of the least squares predictor | `sum_sq_sub_leastSquares_le`, `variance_leastSquares_eq_christoffel` | `Regression.lean` |
| pp. 433–435: kernel and prediction polynomial of a definite measure | `IsOrthonormalBasis.christoffel_eq`, `IsOrthonormalBasis.isPredictionPoly_iff`, `IsOrthonormalBasis.bergmanKernel_eq_gram` | `Kernel.lean` |
| Example 1.1, Lemma 1.2 | `isPredictionPoly_exampleMeasure_iff`, `not_isDefinite_exampleMeasure`, `IsOptimalMeasure.isDefinite` | `Equivalence.lean` |
| Proposition 2.1: minimal variance = (maximal growth)² | `iInf_christoffel_eq_growth_sq`, `exists_isOptimalMeasure`, `minimal_variance_eq` | `Minimax.lean`, `SeveralVariables.lean` |
| Theorem 2.2, first criterion | `isOptimalMeasure_iff_exists`, `isOptimalMeasure_mvPolyFun_iff` | `Equivalence.lean`, `SeveralVariables.lean` |
| Theorem 2.2, second criterion, corrected; the printed form is false | `IsOptimalMeasure.of_isExtremalPoly`, `isOptimalMeasure_iff_exists_isExtremalPoly`, `exists_isPredictionPoly_isExtremalPoly_not_isOptimalMeasure` | `Equivalence.lean` |
| Remark 2.3, Example 2.4 | `IsOptimalMeasure.enorm_eq_of_mem_support`, `exists_mvPolynomial_eval_eq_zero`, `isOptimalMeasure_exampleMeasure` | `Equivalence.lean`, `SeveralVariables.lean` |
| Proposition 2.5, corrected; the printed form is true only for real `z₀` | `isOptimalMeasure_poissonMeasure`, `isOptimalMeasure_poissonMeasure_neg_arg_iff`, `exists_isOptimalMeasure_finite` | `Disc.lean` |
| Section 3: the support has `n + 1` points; uniqueness | `ncard_interior_le`, `exists_isNodes`, `existsUnique_isOptimalMeasure`, `existsUnique_isExtremalPoly` | `Interval.lean` |
| Lemma 3.1, Remark 3.2, Lemma 3.3, Remark 3.4 | `isOptimalMeasure_range_iff`, `growth_le_lebesgueFun`, `isPredictionPoly_nodeMeasure_iff`, `isOptimalMeasure_nodeMeasure_iff` | `Nodes.lean`, `Interval.lean` |
| Section 4.1, 4.2, Lemma 4.1 | `signPoly_one`, `signPoly_two`, `norm_sq_signPoly_two`, `isOptimalMeasure_two` | `QPoly.lean` |
| Lemmas 4.3, 4.4, Proposition 4.5, Corollary 4.6, Lemma 4.7 | `QPoly_eq`, `RPoly_eq`, `norm_sq_QPoly_sub`, `norm_QPoly_le_one`, `norm_QPoly_eq_one_iff`, `exists_zeros_RPoly` | `QPoly.lean` |
| Proposition 4.8: the extremal polynomial and the optimal measure for `z₀ = ai` | `IsRNodes.QPoly_eq`, `IsRNodes.isOptimalMeasure_iff`, `isExtremalPoly_QPoly_iff` | `Imaginary.lean` |
| Proposition 4.9: the maximal growth at `ai` | `isGreatest_norm_eval_mul_I`, `sub_norm_eval_T_mul_I` | `Imaginary.lean` |
| Quoted in the introduction: Hoel–Levine, (11), Erdős | `isOptimalMeasure_ofReal_iff`, `christoffel_ofReal`, `isGreatest_norm_aeval_real` | `Classical.lean` |

**The two corrections.**
- *Theorem 2.2* says that a measure is optimal if and only if it has a prediction polynomial of extremal growth. This condition is necessary, but not sufficient: for `K = [-1, 1]`, `n = 1`, `z₀ = 2` take `5/8 δ_{1/2} + 3/8 δ_{-1/2}`. The first criterion of the theorem, `‖P‖_K = ‖P‖_{L²(μ)}`, is right.
- *Proposition 2.5* takes the Poisson kernel of `1/z₀`. It must be the one of `1/conj z₀`; the printed measure is optimal only if `z₀` is real.

No other result of the paper depends on them. All the corrections are in [`NOTEBOOK.md`](NOTEBOOK.md), and in the corrected paper [`fixed/optimal_prediction_measures_fixed.pdf`](fixed/optimal_prediction_measures_fixed.pdf).

**Not proved:** what the paper only quotes, that is the equivalence of Kiefer and Wolfowitz (p. 436), the use of the minimax theorem by Berndtsson (p. 437), the solution of Yuditskii of the general problem (note added in proof), and the comment on numerical experiments (p. 452).

## Statements

- The polynomials of degree at most `n` are a space of functions: `polyFun 𝕜 n` in one variable, `mvPolyFun 𝕜 d n` in `d` variables. The general results are proved for any space `V` of continuous functions, of finite dimension.
- `growth V K z₀` is the maximal growth (2), `christoffel V μ z₀` is `K_n^μ(z₀, z₀)` defined by (9), `probOn K` is the set of the probability measures on `K`. The values are in `[0, ∞]` with `1/0 = ∞`, as in the paper, so it is not necessary to assume that `K` is determining.
- `IsExtremalPoly` and `IsPredictionPoly` have the normalization `p(z₀) = 1`. In Section 3 the paper divides by the sup norm; `bergmanKernel_div_sqrt_eq` is Lemma 3.3 with that normalization.
- `ell x i` are the Lagrange polynomials, `optWeight x z₀` the weights (14), `lebesgueFun x z₀` is `Λ(z₀)`, `signPoly x z₀` the polynomial of Lemma 3.3.
- Statements that differ from the paper: the list in [`blueprint/README.md`](blueprint/README.md).

## Repository

| Path | Content |
|---|---|
| `OptimalPrediction/` | the formalization |
| `OptimalPredictionChallenge.lean`, `OptimalPredictionSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | design and one detailed proof document per part |
| `reviews/` | independent reviews of the blueprint and of the statements |
| `NOTEBOOK.md` | mistakes, clarifications and simplifications found in the paper |
| `fixed/` | the corrected paper (the TeX and the red-marked version are kept locally) |

## Checks

- `lake build OptimalPrediction`: no errors, no warnings (Mathlib standard linter set).
- Axioms: `propext`, `Classical.choice`, `Quot.sound`.
- `lake comparator` accepts the 55 main theorems of [`comparator/config.json`](comparator/config.json) against `OptimalPredictionChallenge.lean`, which depends only on Mathlib. The log is [`comparator/last_run.log`](comparator/last_run.log), the instructions are in [`comparator/README.md`](comparator/README.md).
- `blueprint/QUALITY_PASS.md` has the details, and a list of general lemmas that could go to a library.

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893`, AnalysisToolkit `v0.3.0` (a private library of the same author; Mathlib and Tau Ceti come through it). The two commands work only with access to that library.

```sh
lake exe cache get
lake build OptimalPrediction
```
