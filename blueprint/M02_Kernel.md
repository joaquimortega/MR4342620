# M02 — The kernel of a definite measure (`Kernel.lean`, `Regression.lean`)
Paper: pp. 432–435. Depends on M01. Write `⟨f, g⟩ = ∫ conj f · g dμ` for `f, g ∈ V`: finite, sesquilinear, `⟨f, f⟩ = sqInt μ f`.

1. **Orthonormal basis.** For a definite `μ`, `⟨·,·⟩` is an inner product on `V`. Take a basis `b` of `V` indexed by `Fin N`. **Use the tested proof `onb` of `scratch/rvA_2.lean`:** build `InnerProductSpace.Core` on `V` and use `stdOrthonormalBasis`.
2. **Expansion.** Let `q` be an orthonormal basis (it is linearly independent because its Gram matrix is `1`). Each `p ∈ V` is `∑ c_k q_k`, `c_k = ⟨q_k, p⟩`, and `sqInt μ p = ∑ |c_k|²`, `p(z₀) = ∑ c_k q_k(z₀)`.
3. `christoffel_eq`. Put `S = ∑ |q_k(z₀)|² = K(z₀, z₀)`. Cauchy–Schwarz: `|p(z₀)|² ≤ S · sqInt μ p`. So for `p(z₀) = 1`, `1/sqInt μ p ≤ S`. If `S ≠ 0`, equality for `P(z) = K(z₀, z)/S = ∑ conj(q_k(z₀)) q_k(z)/S`: `P(z₀) = 1`, `sqInt μ P = S/S² = 1/S`. If `S = 0` all `p ∈ V` vanish at `z₀` and both sides are `0`.
4. `IsPredictionPoly.integral_conj_mul_eq_zero` (no definiteness): for all `c`, `p + ch` is admissible, so `0 ≤ 2Re(c⟨p,h⟩) + |c|²⟨h,h⟩`; take `c = -t conj⟨p,h⟩`, `t > 0` small. `isPredictionPoly_iff`. `S ≠ 0` by `h1`. `P` is a minimizer by 3. If `p` is another one, `⟨K(z₀,·), h⟩ = h(z₀)` (reproducing property, from 2), so with `h = p - P`, `h(z₀) = 0`: `sqInt p = sqInt P + 2 Re⟨P, h⟩ + sqInt h = sqInt P + sqInt h`. So `sqInt h = 0`, all its coefficients are `0`, and `h = 0`. `existsUnique_isPredictionPoly`: 1 and this.
6. `bergmanKernel_eq_gram`. Write `q_k = ∑_i C_{ik} b_i`, `C` a matrix with rows indexed by `κ` and columns by `ι`; both families are bases of `V`, so `C` has a two-sided inverse (`Matrix.mul_eq_one_comm_of_card_eq`, equal cardinals). `1 = gram q = Cᴴ G C`. Hence `G⁻¹ = C Cᴴ`: `C (Cᴴ G) = 1` too, and `(C Cᴴ) G = 1`. Then `b(z)ᵗ C Cᴴ conj(b(w)) = ∑_k (∑_j C_{jk} b_j(z)) conj(∑_i C_{ik} b_i(w)) = ∑_k q_k(z) conj(q_k(w))`. For `𝕜 = ℝ` this is the formula `pᵗ G⁻¹ p = K(z,z)` of p. 433.
7. `christoffel_eq_gram`: 1, 3 and 6.

**Regression.**
8. `variance_leastSquares`. `(AᵗA)⁻¹Aᵗ(Aθ + ε) = θ + (AᵗA)⁻¹Aᵗε`. So the random variable is `v·θ + ∑_j c_j ε_j` with `c = A (AᵗA)⁻¹ v` (`AᵗA` is symmetric). `Var = ∑_{i,j} c_i c_j cov(ε_i, ε_j) = σ² c·c` (`variance_const_add`/`variance_add_const`, `variance_sum'` or `covariance_sum_sum`), and `c·c = vᵗ(AᵗA)⁻¹ AᵗA (AᵗA)⁻¹ v = vᵗ(AᵗA)⁻¹v`.
8b. `sum_sq_sub_leastSquares_le`: `r = y - Aθ̂` satisfies `Aᵗr = 0`, so `|y - Aθ|² = |r|² + |A(θ̂-θ)|²`.
9. `gram_pointsMeasure`: integral with respect to a finite sum of point masses (`integral_smul_measure`, `integral_finsetSum_measure`, `integral_dirac`). For `m = 0` both sides are `0`.
10. `variance_leastSquares_eq_christoffel`. `K = range x` is finite, so compact, and `μ_X ∈ probOn K` if `m ≠ 0`. (If `m = 0` the measure is `0`; it is definite, so `V = ⊥`, `ι` is empty, and both sides are `0`.) `AᵗA = m G`, `det G ≠ 0` by M01.9, so `(AᵗA)⁻¹ = m⁻¹G⁻¹`; use 8 and 7 (`conj` is the identity on `ℝ`), `ENNReal.ofReal_mul`.

## Implementation notes
* The proofs follow the plan. The orthonormal basis comes from `InnerProductSpace.Core` and `stdOrthonormalBasis`; no factorization of the Gram matrix is used.
* `IsOrthonormalBasis.isPredictionPoly_iff` and `IsPredictionPoly.integral_conj_mul_eq_zero` are proved independently of each other.
