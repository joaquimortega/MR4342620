# Quality pass (Tau Ceti filters)

Final pass (2026-12-23) on the finished formalization, with the criteria Q1–Q6 of `GUIDE_quality.md`, in four parts by independent agents (branches q1 to q4), and a last search for library duplicates.

## Mechanical checks on the final tree
* `scripts/lbuild OptimalPrediction OptimalPredictionChallenge OptimalPredictionSolution`: success; the only warnings are the 55 intended `sorry`s of `OptimalPredictionChallenge.lean`.
* `#lint in OptimalPrediction` (14 linters): no error.
* Axioms of all the constants of the project modules (615): `propext`, `Classical.choice`, `Quot.sound` only.
* `scripts/check_constants.sh`: the constants of `OptimalPredictionChallenge.lean` are equal to those of the project. `lake comparator`: see `comparator/last_run.log`.
* No `sorry`, `axiom`, `native_decide`, `set_option` or `nolint` in `OptimalPrediction/`. 13 files, about 5300 lines.
* `scripts/check_statements.py` was used at every merge. The reviewed statements did not change, except four from which unused hypotheses were removed: `isPredictionPoly_iff_of_christoffel_eq_top` (topology, compactness, finite dimension), and `IsRNodes.eval_QPoly`, `IsRNodes.QPoly_eq`, `IsRNodes.isOptimalMeasure_iff` (`1 ≤ n`, which follows from `IsRNodes a x`).

## Q1–Q6
* **Q1, library duplicates: changed.** Tau Ceti: the Poisson kernel, the compact convex hull, the dimension of the polynomials of bounded degree. Mathlib: `S_sq_add_S_sq` for the Pell identity, the derivative of the nodal polynomial, sums over `Fin`. The search was by name and keyword. Tau Ceti has a theory of least squares for linear maps (`LeastSquares.Basic`), not compiled in the shared store; `sum_sq_sub_leastSquares_le` is the matrix formula of the paper, with a short direct proof.
* **Q2, project duplicates: changed.** General facts on `supNorm` and `probOn` are once in `Basic`, those on Lagrange polynomials and measures on nodes once in `Nodes`.
* **Q3, hypotheses and imports: changed.** Kept: `T2Space E` in `Minimax`, `Equivalence` and `variance_leastSquares_eq_christoffel`; `MeasurableSingletonClass E` would be enough, but the topological hypothesis is the usual one.
* **Q4, proofs: changed.** No proof has more than 90 lines. Before, two had (160 and 105).
* **Q5, names and docstrings: changed.** Every declaration has a docstring, private ones included.
* **Q6, blueprint: changed.** All the documents end with "Implementation notes". The plans above them are the original ones and may name helpers that were not used.

## Candidates for the library
General lemmas that could go to a common library; (p) marks private ones. That they are missing from Mathlib and Tau Ceti was only checked by name.

| Name | File | Statement |
|---|---|---|
| `exists_min` (p) | Basic | a linear map from a space of finite dimension to a normed space attains its minimal norm on `{φ = 1}` |
| `exists_gram_eq_of_mem_convexHull` | Minimax | points of the convex hull of the Gram matrices of point masses are Gram matrices of discrete measures |
| `gram_mem_convexHull` | Minimax | the Gram matrix of a probability measure on a compact set is in that convex hull |
| `probOn_mono` | Basic | a probability measure on `K` is one on every larger set |
| `variance_leastSquares` | Regression | variance of the least squares estimate with uncorrelated errors |
| `sum_sq_sub_leastSquares_le` | Regression | `(AᵗA)⁻¹Aᵗy` minimizes the sum of the squares of the residuals |
| `toeplitz_mul_toeplitzInv` | Disc | inverse of the Toeplitz matrix `z^{j-i}`, `conj z^{i-j}` (Kac–Murdock–Szegő) |
| `exists_monomialBasis` | Basic | the monomials as a basis of the polynomial functions of degree at most `n` |
| `sq_X_sub_C_dvd_of_isLocalMin` (p) | Interval | a complex polynomial, real on `ℝ`, has a double zero at a real zero that is a local minimum |
| `natDegree_leadingCoeff_one_sub_mul_map_conj` (p) | Interval | degree and leading coefficient of `1 - p p̄` |
| `lt_card_of_isDefinite` (p) | Interval | a measure that is definite for degree `n` has more than `n` points in its support |
| `chebyshev_pell` | QPoly | `T_n² - (X² - 1) U_{n-1}² = 1` in every commutative ring |
| `eval_T_mul_I` | QPoly | closed form of `T_n(ai)` |
| `eval_U_mul_I` | QPoly | closed form of `U_n(ai)` |
| `eval_derivative_C_mul_prod` (p) | Imaginary | derivative of `c ∏ (X - v_j)` at a root |
| `isGreatest_norm_aeval_real` | Classical | Erdős: real polynomials bounded by `1` on `[-1,1]`, for `\|z\| ≥ 1` |
