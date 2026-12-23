# Review 1, referee A: M01–M04
Files: `Defs`, `Basic`, `Kernel`, `Regression`, `Minimax`, `Equivalence`, `SeveralVariables`; pp. 431–439 of the PDF (formulas (7)–(10) checked on the page image).

| Module | Verdict |
|---|---|
| M01 `Defs`, `Basic` | accept, minor changes; the proof of step 5 should be replaced by a shorter one (tested) |
| M02 `Kernel`, `Regression` | accept, minor changes; one Mathlib name does not exist |
| M03 `Minimax` | statements correct; **the text needs changes before implementation** (2 majors) |
| M04 `Equivalence`, `SeveralVariables` | accept, minor changes; the counterexample is correct |

**No blocker. No false statement found.** Two majors, both in the text or imports of M03.

`scratch/rvA_2.lean` (compiles with `scripts/lbuild --file`) contains proofs of the critical steps, which can be copied: `exists_min`, `ext_poly`, `pred_poly` (M01.5), `onb` (M02.1), `minimax_step`, `re_gram_eq`, `hcv_dirac`, `gram_mem`, `key`, `exists_christoffel_eq` (M03). `cex_strong` is only a statement (`sorry`), to check that finding 18 (b) elaborates. The proofs use only these `sorry`s of `Basic`: `integrable_mul_of_continuous`, `sqInt_eq_ofReal`, `sqInt_le_supNorm_sq`, `growth_sq_eq`, `IsExtremalPoly.growth_eq`, `exists_isExtremalPoly` (the last is proved there as `ext_poly`), `mem_polyFun_iff` (only in the example with `δ_0`), and `exists_gram_eq_of_mem_convexHull` of `Minimax`, which I did not prove. The compactness of the convex hull is an axiom there, see finding 1.

## Majors
1. **M03.1, `IsCompact.convexHull`: major.** This lemma is not in Mathlib. Mathlib only has `Set.Finite.isCompact_convexHull` and `TotallyBounded.convexHull`. It is in Tau Ceti, module `TauCeti.Analysis.Convex.Caratheodory` (`IsCompact.convexHull`, finite dimension), and `Minimax.lean` does not import it. Also, the compiled file of this module is **not in the shared store** (`object file … Caratheodory.olean does not exist`), so the import fails now.
   *Fix.* The coordinator runs `scripts/build_tauceti_module TauCeti.Analysis.Convex.Caratheodory` once; add `import TauCeti.Analysis.Convex.Caratheodory` (not public) to `Minimax.lean` after `public import OptimalPrediction.Basic`; say it in M03.1. Its hypotheses hold for `Matrix ι ι 𝕜` over `ℝ` (instances found). I did not run the build, because it writes in the store. If it is not wanted, copy the 50-line proof, with credit.
2. **M03.5–7, use of Sion's theorem: major (text).** What the file `Topology/Sion.lean` has:
   * `Sion.exists_isSaddlePointOn` (values in `ℝ`), `exists_isSaddlePointOn'`, `exists_saddlePointOn'`, `DMCompletion.…` need **both** sets compact and nonempty. The set `{c | p_c(z₀) = 1}` is not compact, so the last sentence of step 7 ("one can also take the saddle point form") is wrong for these lemmas. Delete it.
   * `Sion.minimax'` needs only `X` nonempty, convex, compact and `Y` convex, but values in a **complete** dense linear order, so `EReal`. The hypotheses, in this order: `ne_X cX kX hfy hfy' cY hfx hfx'`, with `LowerSemicontinuousOn (f · y) X`, `QuasiconvexOn ℝ X (f · y)`, `UpperSemicontinuousOn (f x) Y`, `QuasiconcaveOn ℝ Y (f x)`. Step 5 is correct with it, but the coercions to `EReal`, the negation of `⨅`/`⨆`, and the semicontinuity of the infimum in step 7 are avoidable work.
   * **Shortest route (tested, `minimax_step`, about 30 lines, all in `ℝ`):** the public lemma `Sion.exists_lt_iInf_of_lt_iInf_of_finite`, which needs only a dense linear order:
     `ne_X kX hfy hfy' cY hfx hfx' cX (hs : s.Finite) (hsY : s ⊆ Y) (ht : ∀ x ∈ X, ∃ y ∈ s, t < f x y) : ∃ y0 ∈ Y, ∀ x ∈ X, t < f x y0`.

   *Proposed text for steps 5–7.* Let `X = {c | p_c(z₀) = 1}`, `F(G,c) = Re(c* G c)`, `m = ‖p₀‖_K²` with `p₀` extremal (M01.5), a real number. Claim: there is `G₀ ∈ Y` with `F(G₀,c) ≥ m` for all `c ∈ X`. If not, the open sets `{G | F(G,c) < m}`, `c ∈ X`, cover the compact `Y`; take a finite subcover, given by a finite `s ⊆ X`. The lemma with `f = -F`, the compact set `Y` as its `X`, the set `X` as its `Y`, and `t = -m` gives one `c ∈ X` with `F(G,c) < m` for all `G ∈ Y`. But if `x ∈ K` is a maximum point of `|p_c|`, then `F(Γ(x),c) = |p_c(x)|² = ‖p_c‖_K² ≥ m`. Contradiction. By 3, `G₀ = gram b ν`, so `sqInt ν p ≥ m` for all admissible `p`, and `christoffel V ν z₀ ≤ 1/m = growth²`. With `growth_sq_le_christoffel` there is equality. If no `p ∈ V` has `p(z₀) = 1`, both are `0` for `ν = δ_x`, `x ∈ K`.
   This proves `∃ ν ∈ probOn K, (∃ s : Finset E, ↑s ⊆ K ∧ ν (↑s)ᶜ = 0) ∧ christoffel V ν z₀ = growth V K z₀ ^ 2`; the three theorems of the file follow in a few lines. `gram_mem_convexHull` is not needed for them, only for M05.

## Minors, M01
3. **M01.5 (attained minimum).** The proof with the complement of `{N = 0}` and a new norm on `W'` is correct, but it leads to instance problems. *Shorter (tested):* let `T : W →ₗ[𝕜] F` with `F` normed and `φ w₀ = 1`; then there is `p`, `φ p = 1`, with `‖T p‖ ≤ ‖T q‖` whenever `φ q = 1`. Proof: `range T` is proper (`FiniteDimensional.proper 𝕜`), the image of `ker φ` in it is closed (`Submodule.isClosed_of_finiteDimensional`; the name `closed_of_…` is deprecated), and `IsClosed.exists_infDist_eq_dist` gives a nearest point `T k` to `T w₀`; `p = w₀ - k`. Apply it to the restriction `V → C(K, 𝕜)` (`ContinuousMap.eNorm_eq_iSup_eNorm`) and to `V → Lp 𝕜 2 μ` (`Lp.eNorm_toLp`, `eLpNorm_eq_lintegral_rpow_eNorm_toReal`, which now also asks for `AEStronglyMeasurable`). Both also work for `K = ∅`.
4. **M01.3.** `ENNReal.iSup_pow` needs `Nonempty ι`, which fails for the inner supremum over `p z₀ = 1`. Use `ENNReal.iSup_pow_of_ne_zero` or `ENNReal.iSup₂_pow_of_ne_zero`.
5. **M01.9, missing lemma.** The identity `re (star c ⬝ᵥ (gram b μ).mulVec c) = ∫ z, ‖∑ i, c i * b i z‖ ^ 2 ∂μ` is used in M01.9 and in M03. Put it as a public lemma in `Basic.lean` (`re_gram_eq` in my file).
6. **`isDefinite_iff_det_gram`:** `[FiniteDimensional 𝕜 V]` follows from the finite basis and will give the unused variable warning. State it before `variable [FiniteDimensional 𝕜 V]`. The same for `IsDefinite.christoffel_eq_gram` in `Kernel.lean` (remove the instance; in the proof use `Module.Finite.of_basis b`).
7. **M01.1:** the instance for `restrictTotalDegree` exists (`RingTheory/MvPolynomial/Basic.lean`, `[Finite σ]`), and so does the one for `degreeLT`.

## Minors, M02
8. **M02.1:** `posSemidef_iff_eq_conjTranspose_mul_self` does not exist in this Mathlib. Delete this alternative. The other one works (tested, `onb`, 30 lines): `InnerProductSpace.Core 𝕜 V`, then `c.toNormedAddCommGroup`, `InnerProductSpace.ofCore c.toCore`, `stdOrthonormalBasis 𝕜 V`, `orthonormal_iff_ite`; the span by `Submodule.map V.subtype`.
9. **M02.6:** give the name for a two-sided inverse of a matrix with different index types: `Matrix.mul_eq_one_comm_of_card_eq` (equality of the cardinals from the two bases).
10. **M02.9:** `integral_finset_sum_measure` is now `integral_finsetSum_measure`; it asks for integrability with respect to each point mass (`integrable_dirac`).
11. **`IsPredictionPoly.sqInt_eq`** has unused `[TopologicalSpace E] [BorelSpace E]`. Move it to `Basic.lean`, after `IsPredictionPoly.christoffel_eq`.
12. **`variance_leastSquares_eq_christoffel`:** `[MeasurableSingletonClass E]` follows from `T2Space` and `BorelSpace`; put it only in `gram_empiricalMeasure`. The hypothesis `hm : m ≠ 0` is not needed: for `m = 0` the measure is `0`, definite only if `V = ⊥`, and both sides are `0`. Remove it, or keep it for a simpler proof and say so.
13. **`empiricalMeasure`** has the same short name as `MeasureTheory.empiricalMeasure` of Mathlib; outside `namespace OptPred`, with both opened, it is ambiguous (I met this error). Rename it, e.g. `pointsMeasure`.

## Minors, M03
14. **`growth_sq_le_christoffel` is missing in `Minimax.lean`**, and M05 uses it. Add it to `Basic.lean`; no topology is needed:
    `theorem growth_sq_le_christoffel (V : Submodule 𝕜 (E → 𝕜)) (hμ : μ ∈ probOn K) (z₀ : E) : growth V K z₀ ^ 2 ≤ christoffel V μ z₀` (proof tested: `growth_sq_eq`, `iSup₂_mono`, `sqInt_le_supNorm_sq`).
15. **M03.2 (`gram_mem_convexHull`).** `Convex.integral_mem` needs a normed space, and `Matrix` has none; with a local norm the topologies do not match for the instance search (I tried). What works (`gram_mem`): prove it for `Γ : E → ι → ι → 𝕜` with `Integrable.of_eval` and `eval_integral`, then transport with `Matrix.ofLinearEquiv ℝ` and `LinearMap.image_convexHull`. `T2Space` is used only through `integral_dirac` (measurable points); no change.
16. **M03.4 (convexity in `c`).** Shortest: `{G | ConvexOn ℝ univ (F(G,·))}` is convex and contains every `Γ(x)`, because `F(Γ(x),c) = |L c|²` with `L` linear; then `convexHull_min` (`hcv_dirac`).
17. `T2Space` **is** needed in the main theorems. In an indiscrete space with `∅ ≠ K ≠ E`, `probOn K` is empty and the infimum is `∞`. No change.

## Minors, M04
18. **Counterexample.** Checked by hand and numerically: `P = z/2` is the prediction polynomial, `K^μ(2,2) = 16`, the minimum is `4`, `‖P‖_K = 1/2` is minimal. Two remarks. (a) There is a simpler one: `μ = δ_0`, `P = z/2`. Then `∫|P|²dμ = 0`, so `P` is a prediction polynomial by the convention after (10), it has extremal growth, and `K^μ(2,2) = ∞`. Mention it in the notebook. (b) The one in the file is better because its measure is definite, but the statement does not say it. Add `IsDefinite (polyFun ℂ 1) μ ∧` after `∃ μ ∈ probOn seg,`; then nobody can object that the failure comes from indefinite measures. Proof: `q` of degree `≤ 1` with `q(±1/2) = 0` is `0`.
19. **`isOptimalMeasure_iff_exists_isExtremalPoly`** is true, but `IsExtremalPoly` is then superfluous in `⇐` (a prediction polynomial with `|P| = ‖P‖_K` a.e. is extremal by `IsPredictionPoly.isExtremalPoly`). Keep the statement and say this in the docstring and in notebook A.1.
20. **Remark 2.3.** The docstring of `exists_mvPolynomial_eq_supNorm_sub` says that the polynomial vanishes on the support of every optimal measure; the theorem does not say it. Either write "with `enorm_eq_of_mem_support` it vanishes on …", or add in `SeveralVariables.lean`: for `K` compact there is `R` with `R.totalDegree ≤ 2 * n` that vanishes at `(Re z, Im z)` for every `μ` optimal and `z ∈ μ.support`.
21. **M04.6, proof.** "Take the real parts of the coefficients" is not a ring homomorphism, and a literal implementer will lose time. Instead: call `f` of type `k` if `f = A + iB` with real `A`, `B` of `totalDegree ≤ k`; the coordinates have type `1`, constants type `0`, type `k` is closed under sums and constant factors, and a product of types `k`, `l` has type `k + l`. So each monomial of `P`, and `P`, has type `n` (`MvPolynomial.eval_eq'`). Then `R = C c - A² - B²`.
22. **M04.7, second half.** Lagrange interpolation can be avoided. `ν` is in `probOn A`, `A = {a_0,…,a_n}` finite, so compact, and it is definite; by `IsDefinite.exists_isOrthonormalBasis` and `IsOrthonormalBasis.christoffel_eq` on `A`, `christoffel V ν z₀ = ENNReal.ofReal _ < ∞`. The case `n = 0` is included.
23. **`SeveralVariables`** has only the first criterion in `ℂ^d`. Add the corrected second one for `mvPolyFun ℂ d n`, since the README lists it as a correction of the paper (one line from `isOptimalMeasure_iff_exists_isExtremalPoly`).

## What was checked
* **Junk values and degenerate cases.** `V = ⊥`, or all `p(z₀) = 0`: `growth = christoffel = 0`, and all identities hold (`0/0 = 0` in `ℝ≥0∞`). `‖p‖_K = ∞` gives `0`; `‖p‖_K = 0` gives `∞` on both sides of `growth_eq_iSup_enorm`. `K = ∅`: `supNorm = 0`, no probability measures; `hne` is needed only in `iInf_christoffel_eq_growth_sq` and `exists_isOptimalMeasure`. Non-T2 `K` (perhaps not measurable): M01 and M02 are still true, since only `μ Kᶜ = 0` is used. `n = 0`, `d = 0`, empty `ι`, `m = 0`: true. `K` not compact in Lemma 1.2: true.
* **Parsing.** `minimal_variance_eq` and `iInf_christoffel_eq_growth_sq` read as `(⨅ …) = …`, not `⨅ …, (… = …)` (checked with `pp.parens`).
* **Convention.** `gram = ∫ conj(b_i) b_j` and `K(w,z) = ∑ conj(q_k(w)) q_k(z)` agree with (7) and p. 434; the formula of `bergmanKernel_eq_gram` is right, with `conj` on the vector at `w`.
* **Examples 1.1 and 2.4:** recomputed, `∫|p|² = 1/4 + 3|t|²`; correct.
* **Notebook** A.1, B.1–B.6, C.1: agree with the PDF; see 18 and 19 for two additions.
