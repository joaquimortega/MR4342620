# Review 1, referee B: M05 (Disc), M06 (Interval), M08 (Classical)

**Verdicts.** M05: accept, minor changes. M06: accept, minor changes; finding 1 changes a statement, so do it before the statements are frozen. M08: accept, minor changes.
**No blocker, no major.** Every statement of the three files is true as written in Lean, as far as I could check by hand and by numerics.

## What was checked
* **Proposition 2.5 is false as printed for `z₀ ∉ ℝ`, `n ≥ 1`; the corrected version is true.** Page image 440–441: the density is `∑|z₀|^{-|k|}e^{ik(θ+φ)}`, with moments `z₀^{-j}`. By hand for `n = 1`: with `c = ∫z dμ`, `K = (1 - 2Re(c·conj z₀) + |z₀|²)/(1-|c|²)`. For `c = 1/conj z₀` this is `|z₀|²`; for `c = 1/z₀` it is larger unless `z₀² = |z₀|²`. In general the orthogonality argument of M05 works.
  Numerics, directly from (9) by least squares, so independent of any Gram matrix convention (the optimal value is `|z₀|^{2n}`):

  | `z₀` | `n` | optimal | corrected | printed |
  |---|---|---|---|---|
  | `2i` | 1 | 4 | 4 | 9.3333 |
  | `2i` | 3 | 64 | 64 | 176 |
  | `1.5e^{0.7i}` | 2 | 5.0625 | 5.0625 | 14.774 |
  | `1.2e^{3i}` | 1 | 1.44 | 1.44 | 1.7007 |
  | `-1.3` | 3 | 4.8268 | 4.8268 | 4.8268 |

  The location of the error is described correctly: `P*(z₀⁻¹)G⁻¹P(z₀⁻¹)` is `b(z₀)* G⁻¹ b(z₀)`, but with the convention (7) the kernel is `b(z₀)ᵗ G⁻¹ conj b(z₀)`.
* **Uniqueness in Section 3 is complete** with one extremal `P` fixed for both measures: both live on `T_P = {|P| = ‖P‖}`; `#T_P ≤ n+1`; definiteness gives at least `n+1` atoms; so both have the nodes `T_P`; then Lemma 3.1 with its equality case gives the weights. An optimal measure on `seg` is optimal on its nodes because `probOn (range x) ⊆ probOn seg`; add this sentence to M06.11. Numerics for `n = 3` and three complex `z₀`, 8 random starts each: the minimum of `Λ(z₀)` is always at the same nodes and there `max|signPoly| = 1`.
* Toeplitz inverse and quadratic form (`n = 1, 2, 3, 5`), corners for `n = 1`, `z = 0`, `n = 0`; closed form of the density; (12); the case `r = 0` (`0^0 = 1`, uniform measure); `arg = π` for negative `z₀` (`e^{iπ} = e^{-iπ}`): correct.
* `Complex.exp (k * (θ - φ) * I)` is elaborated in `ℂ` as intended, and `chebNodes` has the cast `Fin → ℕ → ℝ` (printed with coercion types).
* Hypotheses `hn` in M05 `…neg_arg_iff`, `exists_nodeMeasure`, `existsUnique_isNodes`, `existsUnique_isOptimalMeasure`: necessary. `hz₀ : z ≠ 0` in `dotProduct_toeplitz_inv`: necessary (`z = 0`, `n ≥ 1`: `1` and `0`).
* Hoel–Levine (`n = 1, 2, 3, 5`, `t = 1.3, -1.7`): `Λ(t) = |T_n(t)|`, `max|signPoly| = 1`. Erdős: 3000 random `|z₀| ≥ 1` for each `n = 1, 2, 3, 5`: the signs and `∑(-1)^{i+j}Re(ℓ_i conj ℓ_j) = |T_n(z₀)|²` hold.
* Black boxes: the statements of Basic, Kernel, Minimax, Equivalence are sufficient, with compatible hypotheses. Tested in Lean (with the `sorry` statements): Lemma 1.2 for `seg`; `|P| = ‖P‖` a.e.; `growth² ≤ christoffel`; uniqueness of the extremal polynomial. The proofs for findings 2 and 7 are in `scratch/rvB_2.lean`, which compiles.

## M06
1. **`existsUnique_isNodes`, minor, statement (do it before freezing).** The docstring says that the points for which the weights (14) give an optimal measure are unique (this is Remarks 3.2 and 3.4). The uniqueness clause of `∃!` only excludes other nodes that satisfy the *whole* conjunction. The stronger fact follows, but the reader has to prove it. Replace by
   ```lean
   ∃ x : Fin (n + 1) → ℝ, IsNodes x ∧
     (∀ μ, IsOptimalMeasure (polyFun ℂ n) seg z₀ μ ↔ μ = nodeMeasure x (optWeight x z₀)) ∧
     (∀ p, IsExtremalPoly (polyFun ℂ n) seg z₀ p ↔
       p = fun z ↦ (signPoly x z₀).eval z / lebesgueFun x z₀) ∧
     growth (polyFun ℂ n) seg z₀ = ENNReal.ofReal (lebesgueFun x z₀) ∧
     ∀ y : Fin (n + 1) → ℝ, StrictMono y → (∀ i, y i ∈ Icc (-1 : ℝ) 1) →
       IsOptimalMeasure (polyFun ℂ n) seg z₀ (nodeMeasure y (optWeight y z₀)) → y = x
   ```
   (name `exists_isNodes`; adapt M07.11 and M08.3). Proof of the last clause: the measures are equal, all weights are positive (`z₀` is not a node), so the ranges are equal; `StrictMono.range_inj_of_wellFoundedLT` (`StrictMono.range_inj` is deprecated).
2. **`existsUnique_isExtremalPoly`, minor.** `hn` is not needed. Proved in `scratch/rvB_2.lean` from Lemma 1.2, `of_isExtremalPoly` and `existsUnique_isPredictionPoly`. Delete `(hn : 1 ≤ n)`. This short proof is also better than going through the nodes.
3. **`christoffel_nodeMeasure_optWeight`, `isOptimalMeasure_range_iff`, `growth_le_lebesgueFun`, minor, optional.** The hypothesis that `z₀` is not a node (or not in `seg`) is not needed. If `z₀ = x_k`, the weights (14) are `δ_{ik}` and `Λ = 1`; for a measure on the nodes `christoffel = 1/w_k` (`≥`: `p = ℓ_k`; `≤`: `∫|p|² ≥ w_k`), with minimum `1` only for `w_k = 1`. Either drop it (one extra case) or leave it and say "not a node, as in the paper". It is necessary in Lemma 3.3 and in Remark 3.4 (nodes `0, 1/2`, `z₀ = 0`: optimal, but `|ℓ_0(-1)| = 3`); in Remark 3.4 `∀ i, z₀ ≠ x i` is enough.
4. **M06.4 and M06.11, minor, text.** "M04.5" gives `|P| = ‖P‖_K` a.e. only for *some* `P`. The argument needs it for *every* extremal `P` (the same `P` for two measures). Write: "by `IsOptimalMeasure.enorm_eq_of_mem_support` and `Measure.support_mem_ae`". And the public `exists_nodeMeasure` does not say that the nodes are `T_P`. Ask for a private lemma with `P` as an argument, from which `exists_nodeMeasure` and M06.11 follow:
   `(hP : IsExtremalPoly (polyFun ℂ n) seg z₀ P) → ∃ x, IsNodes x ∧ (∀ t ∈ Icc (-1:ℝ) 1, ‖P t‖ₑ = supNorm seg P ↔ t ∈ range x) ∧ ∀ μ, IsOptimalMeasure (polyFun ℂ n) seg z₀ μ → ∃ w, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ μ = nodeMeasure x w`.
5. **M06.3, minor, text.** A simpler formal route. Take `H = 1 - p * p.map (starRingEnd ℂ)` in `ℂ[X]`; `H.eval t = 1 - |p(t)|²` for real `t`, degree `2m`, leading coefficient `-|lc p|²`; no splitting into `A + iB`. Double zeros: `IsLocalMin.deriv_eq_zero`, `HasDerivAt.comp_ofReal`, `HasDerivAt.ofReal_comp`, `Polynomial.one_lt_rootMultiplicity_iff_isRoot`. If `k = m`: `Polynomial.eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le` gives `H = -|lc p|²∏(X-t_i)²`, so `H(1) < 0`, against `|p(1)| ≤ 1`. One point is enough.
6. **M06.2, minor, text.** Two arguments are offered. Keep only the explicit one: `Im z₀ = y ≠ 0`: `p(z) = 1 - iλz`, `|p(t)|² ≤ 1 + λ²`, `|p(z₀)|² = 1 + 2λy + λ²|z₀|²`; take `λ = εy` with `0 < ε` and `ε(1 - |z₀|²) < 2`. `Im z₀ = 0`: `p(z) = z`. Then `growth_eq_iSup_div`.
7. **M06.4 and M06.7, minor, missing helper.** "A probability measure on the points is `∑w_iδ_{x_i}`" is used twice without a proof. Add (proved in `scratch/rvB_2.lean`, 10 lines, with `Measure.restrict_iUnion`, `Measure.restrict_singleton`):
   ```lean
   theorem eq_nodeMeasure (hx : Function.Injective x) (hμ : μ ∈ probOn (range fun i ↦ (x i : ℂ))) :
       μ = nodeMeasure x fun i ↦ μ.real {(x i : ℂ)}
   ```
   Useful too, also for M07 and M08: `nodeMeasure x w ∈ probOn (range …)` for `0 ≤ w`, `∑ w = 1`; `optWeight` positive with sum `1`; `IsNodes.mem_Icc`; `z₀ ∉ seg → (∀ i, x i ∈ Icc (-1) 1) → ∀ i, z₀ ≠ x i`.
8. **`isOptimalMeasure_nodeMeasure_iff`, minor, docstring.** The paper has `max = 1`, Lean has `≤ 1`. Equivalent, since `|signPoly(x_i)| = 1`; say so.

## M05
9. **Import, minor.** M05.9 uses `IsOptimalMeasure.of_isExtremalPoly`, but `Disc.lean` imports only `Kernel` and `Minimax`. Put `public import OptimalPrediction.Equivalence` and correct "Depends on" in M05 and in the README table (M02–M04).
10. **M05.7, M06.10, minor.** `growth_sq_le_christoffel` is announced as public in M03.7 but it is not in `Minimax.lean`. Add
    ```lean
    theorem growth_sq_le_christoffel (hμ : μ ∈ probOn K) : growth V K z₀ ^ 2 ≤ christoffel V μ z₀
    ```
    (no topology needed) or refer to `iInf_christoffel_eq_growth_sq` and `iInf₂_le`, which is enough.
11. **M05.6, minor, missing helper.** `christoffel_eq_gram` and `isDefinite_iff_det_gram` need a `Module.Basis (Fin (n+1)) ℂ (polyFun ℂ n)` made of the monomials; no module has it. Add to `Basic`: `monomialBasis 𝕜 n` with `(monomialBasis 𝕜 n i : 𝕜 → 𝕜) = fun z ↦ z ^ (i : ℕ)` (`Polynomial.degreeLT.basis` and the injectivity of `p ↦ (z ↦ p(z))`, `Polynomial.funext`; or `Basis.mk`).
12. **M05.4, minor, text.** The exchange of sum and integral is not necessary. With `w = re^{iφ}`, `poissonDensity_eq` says that the density is `poissonKernel 0 w (circleMap 0 1 θ)`, and Mathlib has the Poisson integral formula: `DiffContOnCl.circleAverage_poissonKernel_smul` with `f = z^j` gives `w^j` in one line (tested). It gives (12) and the mass `1` (`j = 0`). If the series is kept, the name is `hasSum_integral_of_summable_integral_norm`; `hasSum_integral_of_summable_norm` does not exist.
13. **M05.8, minor, text.** Say how the parameters agree: `‖z₀‖⁻¹ e^{i arg z₀} = (conj z₀)⁻¹` (proved in `scratch/rvB_2.lean` with `Complex.norm_mul_exp_arg_mul_I`, `Complex.mul_conj'`).
14. **M05.10, minor, text.** For "no atoms" name the lemma: `Set.Countable.preimage_circleMap`: the preimage of a finite set is countable, so it is null.
15. **M05.9, minor, text.** The orthogonality of a prediction polynomial to the `h ∈ V` with `h(z₀) = 0` is a general fact, also inside M02.4. Make it one lemma in `Kernel`: `IsPredictionPoly V μ z₀ p → h ∈ V → h z₀ = 0 → ∫ z, conj (p z) * h z ∂μ = 0` (for `K` compact, `μ ∈ probOn K`, `V` continuous).

## M08
16. **`isExtremalPoly_T_iff`, minor.** `hn` is not needed: for `n = 0` both sides say `p = 1`. Delete it (treat `n = 0` separately, or use finding 2).
17. **M08.4, minor, text.** Do not import `TauCeti.LinearAlgebra.Lagrange` for the sign of `ω'(x_i)` (`neg_one_pow_mul_eval_derivative_nodal_pos_of_strictMono`): the file exists but it is not compiled in the shared store, so the import fails. Use `Lagrange.eval_basis_not_at_node` and the product, or Mathlib's `Polynomial.Chebyshev.zero_lt_prod_node_sub_node`.
18. **M08.1–2, minor, text.** Give the bridge `chebNodes n i = Chebyshev.node n (n - i)` (`cos(π - α) = -cos α`), then `Chebyshev.strictAntiOn_node`, `eval_T_real_node`, `abs_eval_T_real_le_one`, `complex_ofReal_eval_T`, `natDegree_T`, `aeval_T` (all exist). The last formula in the bound of the sign, `= (|z₀|-|x_i'|…)`, is unfinished; delete it, the two cases after it are complete and correct.

## Candidates for the notebook (page images 440–442)
* Proposition 2.5 and (12): the Poisson kernel of `1/conj z₀`, not of `1/z₀`.
* p. 440, first display of the proof: `|z₀|^{-k}` should be `|z₀|^{-|k|}`.
* (12) is stated "for any `j`", but it holds for `j ≥ 0`; for `j < 0` the moment is `conj(z₀)^{j}`.
* p. 440: "the basis `{1, z, …, zⁿ}` for `ℂ_1[z]`" should be `ℂ_n[z]`.
* p. 440: the formula for `G(z)⁻¹` needs `n ≥ 1`.
* p. 441: "It is not possible that `|P| ≡ 1`" needs that `P` is not constant, i.e. growth `> 1` and `n ≥ 1`; no reason is given.
* p. 441–442: uniqueness is announced, but the argument (common nodes from one extremal polynomial, equality in Cauchy–Schwarz) is not written.
