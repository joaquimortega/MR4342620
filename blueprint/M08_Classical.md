# M08 — Results quoted in the introduction (`Classical.lean`)
Paper: pp. 435–436, quoted from [5] and [3] and not used later. Depends on M06. `x_i = -cos(iπ/n)`, `0 ≤ i ≤ n`; Mathlib: `Polynomial.Chebyshev.node n i = cos(iπ/n)`.

1. Bridge: `chebNodes n i = Chebyshev.node n (n - i)` (`cos(π-α) = -cos α`); then `Chebyshev.strictAntiOn_node`, `eval_T_real_node`, `abs_eval_T_real_le_one`, `complex_ofReal_eval_T`, `natDegree_T`, `aeval_T`. `isNodes_chebNodes`: `cos` is strictly decreasing on `[0, π]`.
2. For a real `t` with `|t| > 1` the signs of `ℓ_i(t) = ∏_{j≠i}(t-x_j)/(x_i-x_j)` alternate: `(-1)^{n-i}` for `t > 1`, `(-1)^i` for `t < -1`. And `T_n(x_i) = (-1)^{n-i}`. So `signPoly x t = ± T_n` (both have degree `≤ n`, and they agree at the nodes).
3. Hoel–Levine: `|T_n| ≤ 1` on `[-1,1]`, so Remark 3.4 (`isOptimalMeasure_nodeMeasure_iff`) says that `nodeMeasure x (14)` is optimal, and it is the only one (`existsUnique_isOptimalMeasure`). (11): (16) and `Λ(t) = |signPoly(t)| = |T_n(t)|` (`signPoly(z₀) = ∑|ℓ_i(z₀)|`). `isExtremalPoly_T_iff`: the extremal polynomial is `signPoly/Λ(t)`, by `isPredictionPoly_nodeMeasure_iff`, Theorem 2.2 and `existsUnique_isExtremalPoly`; it is `1` at `t`, so it is `T_n/T_n(t)`. `n = 0` separately: both sides say `p = 1`.
4. **Erdős.** Let `p` be real, `|p| ≤ 1` on `[-1,1]`, `|z₀| ≥ 1`. `n = 0` is trivial (`|p| ≤ 1` constant). `p = ∑p(x_i)ℓ_i` and `|p(z₀)|² = ∑_{i,j}p(x_i)p(x_j)Re(ℓ_i(z₀)conj ℓ_j(z₀)) ≤ ∑_{i,j}|Re(ℓ_i(z₀) conj ℓ_j(z₀))|`.
   *Sign.* `(-1)^{i+j}Re(ℓ_i(z₀)conj ℓ_j(z₀)) ≥ 0`. With `ω(z) = ∏(z-x_k)`: `ℓ_i(z₀) = ω(z₀)/((z₀-x_i)ω'(x_i))` with `sgn ω'(x_i) = (-1)^{n-i}`, so (`z₀` not a node) the sign is that of `Re(conj(z₀-x_i)(z₀-x_j)) = |z₀|² - (x_i+x_j)Re z₀ + x_ix_j ≥ |z₀|² - |x_i+x_j||z₀| + x_ix_j`. If `x_i+x_j ≥ 0` it is at least `(|z₀|-x_i)(|z₀|-x_j) ≥ 0`, otherwise at least `(|z₀|+x_i)(|z₀|+x_j) ≥ 0`. If `z₀` is a node, `z₀ = ±1` and `|p(z₀)| ≤ 1 = |T_n(z₀)|`.
   So the last sum is `∑(-1)^{i+j}Re(ℓ_iconj ℓ_j) = |∑(-1)^{n-i}ℓ_i(z₀)|² = |T_n(z₀)|²`. Attained by `p = T_n` (real).

Do not import `TauCeti.LinearAlgebra.Lagrange`: it is not compiled in the shared store. For the signs use `Lagrange.eval_basis_not_at_node` and the products, or `Chebyshev.zero_lt_prod_node_sub_node`.

## Implementation notes
* The alternation of the signs in step 2 is not computed separately: it is the sign lemma of step 4 (`sign_re_ell_nonneg`, `|z| ≥ 1`) applied to the real point `t` with `j = n`.
