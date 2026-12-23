# Notebook
Mistakes, clarifications and simplifications found while formalizing L. Bos, N. Levenberg, J. Ortega-Cerdà, *Optimal polynomial prediction measures and extremal polynomial growth*, Constr. Approx. 54 (2021), 431–453. Page and equation numbers are those of the journal. Two numbered statements are false as printed: the second criterion of Theorem 2.2 (A.1) and Proposition 2.5 for non-real `z₀` (A.2). Both have a simple correction, and nothing else in the paper depends on them. The results of Sections 3 and 4 are true as stated (for `n ≥ 1`).

## A. Mistakes
1. **Theorem 2.2, second criterion, p. 437, is false.** "… or, equivalently, if and only if there is an associated prediction polynomial that is also a polynomial of extremal growth." The condition is necessary, not sufficient. *Example:* `K=[-1,1]`, `n=1`, `z₀=2`, `μ=5/8 δ_{1/2}+3/8 δ_{-1/2}`, `P(z)=z/2`. Here `∫P·conj(z-2)dμ=0`, so `P` is the prediction polynomial of `μ`, and it has extremal growth; but `K^μ(2,2)=1/∫|P|²dμ=16`, and the minimum is `4`. (An even simpler example is `μ=δ_0`, where `∫|P|²dμ=0`; the measure above is definite, so the failure does not come from singular Gram matrices.) The proof in the paper proves the first criterion (`‖P‖_K=‖P‖_{L²(μ₀)}`), which is correct, and that an optimal measure has the property.
   *Correction.* Under the first criterion `P` has extremal growth; and if `μ₀` is optimal, every polynomial of extremal growth is a prediction polynomial of `μ₀` with `‖P‖_K=‖P‖_{L²(μ₀)}`. An equivalent form of the second criterion is: `P` is a prediction polynomial, it has extremal growth, and `|P|=‖P‖_K` `μ₀`-almost everywhere; the last condition alone implies the extremal growth.
2. **Proposition 2.5, p. 440, is false when `z₀` is not real** (`n≥1`). The measure must be the Poisson kernel of `1/conj z₀`, not of `1/z₀`: `e^{ik(θ-φ)}` in place of `e^{ik(θ+φ)}`. Since `z^n` has extremal growth, it must be orthogonal to `z^{n-1}(z-z₀)`, that is `1-z₀·conj(m_1)=0`, so `m_1=1/conj z₀`. For `z₀=2i`, `n=1` the printed measure has `K(z₀,z₀)=28/3` and the minimum is `4`. The slip is on p. 441: with the Gram matrix (7), `K(z₀,z₀)` is the quadratic form of `G⁻¹` at the *conjugate* of the vector `(1,z₀,…,z₀ⁿ)`.
   *Correction.* Write `conj z₀` for `z₀` in (12), in the Gram matrix and in the last formula. The computation with `G(z)` and `P(z)` does not change. We prove that the printed measure is optimal if and only if `z₀` is real.
3. **(12), p. 440**: `m_j=z₀^{-j}` "for any `j`" is true only for `j≥0`; for `j<0` the modulus is `|z₀|^{-|j|}`. In the formula before (12), `|z₀|^{-k}` must be `|z₀|^{-|k|}`. (`j≥0` is enough.)
4. **Example 2.4, p. 439**: `∫|P|²dμ₀=1/8+3/8=1/4` is a wrong sum. It is `1/4·1/4+3/4·1/4=1/16+3/16=1/4`. The conclusion is right.
5. **p. 452**: "the extremal polynomial and optimal prediction measure, unlike the real case, depend on the exterior point `z₀`". In the real case the optimal measure depends on `z₀` too, through the weights (14): for `n=1` they are `(1/4,3/4)` if `z₀=2` and `(1/3,2/3)` if `z₀=3`. Only its *support* and the polynomial `T_n` do not depend on `z₀`. For `z₀=ai` the support depends on `a` if `n≥3` (we prove it), and it does not if `n=1,2` (p. 444).

## B. Clarifications and misprints
1. Abstract: `K⊂ℂ` must be `K⊂ℂ^d`.
2. p. 432: in `ε_j∼N(0,σ)` the parameter `σ` is the standard deviation, since `cov(ε)=σ²I`. This is notation, not a mistake; we write `N(0,σ²)`.
3. p. 435, before Lemma 1.2: "optimal prediction *polynomials* are always definite": measures.
4. Lemma 1.2: it is used that a measure with singular Gram matrix has at most `n` points in its support. Reason: some `p≢0` in `ℂ_n[z]` has `∫|p|²dμ=0`. Note that `p(z₀)=0` is possible, so one needs the second polynomial of the proof. At the end, `K^ν(z₀,·)` has degree *at most* `n`.
5. Proposition 2.1: the minimax theorem needs compactness of `𝓜(K)` (weak-* topology) and continuity of `f`; the paper only mentions quasiconvexity. With `1/0=∞`, neither Proposition 2.1 nor Theorem 2.2 needs that `K` is determining: the minima over `p` are attained in any case, because `‖·‖_K` is a seminorm on a space of finite dimension.
6. Remark 2.3: the degree is *at most* `2n`, and the remark is empty when `|P|` is constant (for instance if `z₀` is in the polynomial hull of `K`).
7. p. 440: `{1,z,…,zⁿ}` is a basis of `ℂ_n[z]`, not of `ℂ_1[z]`. The formula for `G(z)⁻¹` needs `n≥1`.
8. Section 3 needs `n≥1`: for `n=0` every measure is optimal.
9. p. 441: the reason why `|P|≡1` on `[-1,1]` is impossible is not given. If `|P|` is constant on the interval, `P(z)·conj P(conj z)` is constant, so `P` is; but a constant does not have extremal growth for `n≥1`, because `z₀` can be separated from `[-1,1]` by a disc.
10. Lemma 3.1: measures with some weight `0` must be considered too; their variance is `∞` because `ℓ_i(z₀)≠0`. There is equality in the Cauchy–Schwarz inequality only for the weights (14).
11. The uniqueness of the optimal measure for the interval is announced on p. 441, but not proved. *Proof:* an extremal polynomial `P` is a prediction polynomial for every optimal measure (Theorem 2.2), so the support of every optimal measure is the set of the `n+1` points where `|P|` is maximal; the weights are unique by B.10. The extremal polynomial is unique too, since it is the prediction polynomial of a definite measure.
12. p. 444: `x=-1` must be `x_0=-1`.
13. p. 445: the symmetry `P^{ia}(z)=P^{-ia}(-z)` is stated for `n=2`; it is true for all `n`, and this is what is needed for `a<0`.
14. Lemmas 4.3 and 4.4 use `U_{-1}=0`; the definition `U_n=T'_{n+1}/(n+1)` does not cover this index.
15. p. 449: `z` in the first formula of the proof of Lemma 4.7 is `cos(kπ/n)`.
16. p. 436: "real polynomials and `|z₀|≤1` … unsolved": `|z₀|<1`, since `|z₀|=1` is in the result of Erdős just quoted.

## C. Simplifications and changes in the proofs
1. *Proposition 2.1.* The measures are replaced by their Gram matrices, which are the points of the convex hull of `{(conj b_i(x) b_j(x)) : x∈K}`, a compact set in a space of finite dimension. The minimax theorem is applied there. No weak-* topology is needed, and one obtains an optimal measure with finite support.
2. *Section 3, number of support points.* The step with `n` interior points and `|P|→∞` is not needed. If there are `m` interior points and `e≤2` end points in the support, then `2m+e≤2n` (zeros of `1-|P|²`) and `m+e≥n+1` (the measure is definite), so `m≤n-1` and `e=2`.
3. *Proposition 2.5.* The fact that `zⁿ` has extremal growth, quoted from [2], follows from the computation of `K^μ(z₀,z₀)` and Proposition 2.1.
   Without the Gram matrix: for `q(z)=zⁿ conj p(1/conj z)`, `|q|=|p|` on the circle, and `|p(z₀)|=|z₀|ⁿ|q(1/conj z₀)|≤|z₀|ⁿ(∫|q|²dμ)^{1/2}`, because the Poisson kernel of `1/conj z₀` represents the value of `q` at this point.
4. *The theorem of Erdős* (p. 436). A short proof for real `p` with `|p|≤1` on `[-1,1]` and `|z₀|≥1`: for the Lagrange polynomials of the points `cos(kπ/n)`, `(-1)^{i+j}Re(ℓ_i(z₀) conj ℓ_j(z₀))` has the sign of `|z₀|²-(x_i+x_j)Re z₀+x_ix_j≥0`. So `|p(z₀)|²≤∑|Re(ℓ_i(z₀) conj ℓ_j(z₀))|=|∑(-1)^iℓ_i(z₀)|²=|T_n(z₀)|²`.
