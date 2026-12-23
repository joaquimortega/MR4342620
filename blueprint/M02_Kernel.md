# M02 — The kernel of a definite measure (`Kernel.lean`, `Regression.lean`)
Paper: pp. 432–435. Depends on M01. Write `⟨f, g⟩ = ∫ conj f · g dμ` for `f, g ∈ V`: finite, sesquilinear, `⟨f, f⟩ = sqInt μ f`.

1. **Orthonormal basis.** For a definite `μ`, `⟨·,·⟩` is an inner product on `V`. Take a basis `b` of `V` indexed by `Fin N`. Either: build `InnerProductSpace.Core` on `V` and use `stdOrthonormalBasis`; or: `G = gram b μ` is positive definite, so `G = Bᴴ B` with `B` invertible (`Matrix.PosDef`/`posSemidef_iff_eq_conjTranspose_mul_self`), and `q_k = ∑_i (B⁻¹)_{ik} b_i` has `gram q = (B⁻¹)ᴴ G B⁻¹ = 1`; the span does not change because `B⁻¹` is invertible.
2. **Expansion.** Let `q` be an orthonormal basis (it is linearly independent because its Gram matrix is `1`). Each `p ∈ V` is `∑ c_k q_k`, `c_k = ⟨q_k, p⟩`, and `sqInt μ p = ∑ |c_k|²`, `p(z₀) = ∑ c_k q_k(z₀)`.
3. `christoffel_eq`. Put `S = ∑ |q_k(z₀)|² = K(z₀, z₀)`. Cauchy–Schwarz: `|p(z₀)|² ≤ S · sqInt μ p`. So for `p(z₀) = 1`, `1/sqInt μ p ≤ S`. If `S ≠ 0`, equality for `P(z) = K(z₀, z)/S = ∑ conj(q_k(z₀)) q_k(z)/S`: `P(z₀) = 1`, `sqInt μ P = S/S² = 1/S`. If `S = 0` all `p ∈ V` vanish at `z₀` and both sides are `0`.
4. `isPredictionPoly_iff`. `S ≠ 0` by `h1`. `P` is a minimizer by 3. If `p` is another one, `⟨K(z₀,·), h⟩ = h(z₀)` (reproducing property, from 2), so with `h = p - P`, `h(z₀) = 0`: `sqInt p = sqInt P + 2 Re⟨P, h⟩ + sqInt h = sqInt P + sqInt h`. So `sqInt h = 0`, all its coefficients are `0`, and `h = 0`. `existsUnique_isPredictionPoly`: 1 and this.
5. `IsPredictionPoly.sqInt_eq`: M01, `inv_inv`.
6. `bergmanKernel_eq_gram`. Write `q_k = ∑_i C_{ik} b_i`, `C` a matrix with rows indexed by `κ` and columns by `ι`; both families are bases of `V`, so `C` has a two-sided inverse. `1 = gram q = Cᴴ G C`. Hence `G⁻¹ = C Cᴴ`: `C (Cᴴ G) = 1` too, and `(C Cᴴ) G = 1`. Then `b(z)ᵗ C Cᴴ conj(b(w)) = ∑_k (∑_j C_{jk} b_j(z)) conj(∑_i C_{ik} b_i(w)) = ∑_k q_k(z) conj(q_k(w))`. For `𝕜 = ℝ` this is the formula `pᵗ G⁻¹ p = K(z,z)` of p. 433.
7. `christoffel_eq_gram`: 1, 3 and 6.

**Regression.**
8. `variance_leastSquares`. `(AᵗA)⁻¹Aᵗ(Aθ + ε) = θ + (AᵗA)⁻¹Aᵗε`. So the random variable is `v·θ + ∑_j c_j ε_j` with `c = A (AᵗA)⁻¹ v` (`AᵗA` is symmetric). `Var = ∑_{i,j} c_i c_j cov(ε_i, ε_j) = σ² c·c` (`variance_const_add`/`variance_add_const`, `variance_sum'` or `covariance_sum_sum`), and `c·c = vᵗ(AᵗA)⁻¹ AᵗA (AᵗA)⁻¹ v = vᵗ(AᵗA)⁻¹v`.
9. `gram_empiricalMeasure`: integral with respect to a finite sum of point masses (`integral_smul_measure`, `integral_finset_sum_measure`, `integral_dirac`). For `m = 0` both sides are `0`.
10. `variance_leastSquares_eq_christoffel`. `K = range x` is finite, so compact, and `μ_X ∈ probOn K` since `m ≠ 0`. `AᵗA = m G`, `det G ≠ 0` by M01.9, so `(AᵗA)⁻¹ = m⁻¹G⁻¹`; use 8 and 7 (`conj` is the identity on `ℝ`), `ENNReal.ofReal_mul`.
